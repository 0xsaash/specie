#![recursion_limit = "512"]
//! Signing-domain binding checked against the actual `block_tx24` AIR.
//! `air::fork_domain_model` models this fragment, but a model agreeing with itself is no evidence about
//! the circuit. These tests run `check_constraints` on the real trace and public inputs, and assert the
//! residual of the failing constraint, so each rejection is attributable to a named constraint.
//! What the fragment decides: the pair table is `production_pairs()` (one launch entry per network, all
//! at height 0, fork 0). One constraint ties the selected pair's network to the authenticated `PI_NETWORK`,
//! another ties the fork limbs to that pair's fork.
//! What it does not decide: which network a chain is. The three schedules are identical, so a prover
//! that
//! consistently claims another network satisfies every constraint; that identity comes from the fold's
//! base-step pin of `PI_NETWORK` to `network_of(genesis_id)`. There is no activation to cross, since no
//! entry has a successor, so the activation constraint is not emitted.
//! Run with `--release`.

use p3_field::AbstractField;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::signing_domain::{set_trace_signing_domain, set_trace_signing_domain_at, Network};
mod common;

/// Random 12-limb word.
fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

const DEPTH: usize = 14;
const EMISSION: u64 = 50;

/// Builds an honest block at `height` with `net`'s signing domain: AIR, trace and public inputs.
fn honest(net: Network, height: u64) -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>) {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xD0_0A_17 ^ height ^ (net.network_id() as u64) << 32);
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: EMISSION, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 99, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let prev = set_trace_signing_domain_at(net, height);
    let (trace, r_old, r_new) = block::build_trace(&c, DEPTH, EMISSION, &segs);
    let pis = block::public_inputs(&c, &r_old, &r_new, EMISSION, &segs);
    set_trace_signing_domain(prev);
    let air = BlockAir { c, depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height };
    (air, trace, pis)
}

/// Returns the rejection message of the first failing constraint, panicking if none fails.
fn rejection(air: &BlockAir, trace: &p3_matrix::dense::RowMajorMatrix<F>, pis: &Vec<F>) -> String {
    match common::constraint_outcome(air, trace, pis) {
        common::Outcome::ConstraintRejected(m) => m,
        other => panic!("expected a constraint rejection, got {}: {other:?}", other.tag()),
    }
}

/// True iff the message reports exactly this residual on this row.
fn rejected_with(msg: &str, residual: u32, row: usize) -> bool {
    msg.contains(&format!("nonzero value on row {row}")) && msg.contains(&format!("left: {residual}"))
}

/// Control: an honest block of every network passes the domain fragment.
#[test]
fn honest_domain_is_accepted() {
    for net in Network::ALL {
        let (air, trace, pis) = honest(net, 0);
        assert!(
            !common::constraint_rejects(&air, &trace, &pis),
            "an honest {net:?} block at its launch entry must satisfy the domain fragment"
        );
    }
}

/// A PI_NETWORK differing from the selected pair's network is rejected by the network-binding constraint.
#[test]
fn pi_network_forged_away_from_the_selected_pair_is_rejected() {
    let sel = Network::Testnet.network_id();
    for claimed in [Network::Regtest.network_id(), 0x1234] {
        let (air, trace, mut pis) = honest(Network::Testnet, 0);
        pis[block::PI_NETWORK] = F::new(claimed & 0xFFFF);
        pis[block::PI_NETWORK + 1] = F::new(claimed >> 16);
        let msg = rejection(&air, &trace, &pis);
        assert!(
            rejected_with(&msg, claimed - sel, 0),
            "a PI_NETWORK claiming {claimed} while the trace selects testnet's pair MUST be rejected by \
             with residual {} — got: {msg}", claimed - sel
        );
    }
}

/// Forged fork limbs with consistent range bits are rejected by the fork-binding constraint.
#[test]
fn fork_limbs_forged_away_from_the_selected_pair_are_rejected() {
    let (air, trace, pis) = honest(Network::Testnet, 0);
    let forged: u32 = 7;
    let mut t = trace;
    let rows = t.values.len() / block::WIDTH;
    for row in 0..rows {
        let b = row * block::WIDTH;
        let d = [forged & 0xFFFF, forged >> 16];
        for lane in 0..2 {
            t.values[b + block::FD_D_COL + lane] = F::new(d[lane]);
            for k in 0..16 {
                t.values[b + block::FD_DB_COL + 16 * lane + k] = F::from_bool((d[lane] >> k) & 1 == 1);
            }
        }
    }
    let msg = rejection(&air, &t, &pis);
    assert!(
        rejected_with(&msg, forged, 0),
        "fork limbs forged to {forged} (range bits rebuilt) MUST be rejected by with residual \
         {forged} — production carries fork 0, so the difference IS the forged value. Got: {msg}"
    );
}

/// Records that both networks are accepted: the AIR does not decide chain identity.
#[test]
fn both_networks_are_accepted_so_the_air_does_not_decide_the_chain() {
    let (air_t, trace_t, pis_t) = honest(Network::Testnet, 0);
    let (air_r, trace_r, pis_r) = honest(Network::Regtest, 0);
    assert!(!common::constraint_rejects(&air_t, &trace_t, &pis_t), "honest testnet block");
    assert!(!common::constraint_rejects(&air_r, &trace_r, &pis_r), "honest regtest block");
    assert_ne!(
        (pis_t[block::PI_NETWORK], pis_t[block::PI_NETWORK + 1]),
        (pis_r[block::PI_NETWORK], pis_r[block::PI_NETWORK + 1]),
        "the two blocks must at least CLAIM different networks, or this test compares a chain with itself"
    );
}

/// Forging one row's fork limbs is rejected on that row, so the fragment is ungated.
#[test]
fn a_single_row_with_different_fork_limbs_is_rejected() {
    let (air, trace, pis) = honest(Network::Testnet, 0);
    let mut t = trace;
    let rows = t.values.len() / block::WIDTH;
    assert!(rows > 1, "a one-row trace cannot witness a per-row claim");
    let b = (rows - 1) * block::WIDTH;
    let forged: u32 = 7;
    let d = [forged & 0xFFFF, forged >> 16];
    for lane in 0..2 {
        t.values[b + block::FD_D_COL + lane] = F::new(d[lane]);
        for k in 0..16 {
            t.values[b + block::FD_DB_COL + 16 * lane + k] = F::from_bool((d[lane] >> k) & 1 == 1);
        }
    }
    let msg = rejection(&air, &t, &pis);
    assert!(
        rejected_with(&msg, forged, rows - 1),
        "forging the LAST row's fork limbs must be rejected ON THAT ROW ({}) — which is the evidence \
         that the fragment is ungated rather than tied to row 0. Got: {msg}", rows - 1
    );
}

/// Diagnostic (`--ignored`): prints each negative's rejection message.
#[test]
#[ignore]
fn print_rejection_attribution() {
    let (air, trace, mut pis) = honest(Network::Testnet, 0);
    let other = Network::Regtest.network_id();
    pis[block::PI_NETWORK] = F::new(other & 0xFFFF);
    pis[block::PI_NETWORK + 1] = F::new(other >> 16);
    println!("PI_NETWORK forged => {:?}", common::constraint_outcome(&air, &trace, &pis));

    let (air, trace, pis) = honest(Network::Testnet, 0);
    let mut t = trace;
    let rows = t.values.len() / block::WIDTH;
    for row in 0..rows {
        let b = row * block::WIDTH;
        let d = [7u32 & 0xFFFF, 7u32 >> 16];
        for lane in 0..2 {
            t.values[b + block::FD_D_COL + lane] = F::new(d[lane]);
            for k in 0..16 {
                t.values[b + block::FD_DB_COL + 16 * lane + k] = F::from_bool((d[lane] >> k) & 1 == 1);
            }
        }
    }
    println!("fork limbs forged => {:?}", common::constraint_outcome(&air, &t, &pis));
}
