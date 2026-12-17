#![recursion_limit = "512"]
//! Tests the fork-activation arithmetic against the production constraint-emission code.
//! Production schedules have one launch entry per network, so the activation comparisons are
//! unreachable from the production table. These tests hand the production emitter a test-only table
//! (`block_tx24::forge_fork_pairs_for_test`, behind `test-fixtures`) and run it unchanged.
//! It keeps `FD_PAIRS` pairs (compile-time selector count): regtest 0->fork 0 (next 1000, so the activation
//! constraint is emitted), regtest 1000->fork 7, testnet 0->fork 0. That AIR has one more constraint than
//! production's, so it is not the production circuit.
//! Each verdict is attributed by the residual `check_constraints` reports, hand-computed from the
//! table; plain rejection is not evidence, since another constraint may reject a forgery.
//! Run with `--release` (`check_constraints` asserts on the negatives).

use p3_field::AbstractField;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use specie_prover::config::{make_config, V3Config};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::signing_domain::{set_trace_signing_domain, Network};
mod common;

const DEPTH: usize = 14;
const EMISSION: u64 = 50;
const ACTIVATION: u64 = 1000;
const PRE_FORK: u32 = 0;
const POST_FORK: u32 = 7;

fn table() -> Vec<(u32, u64, u32, Option<u64>)> {
    let rt = Network::Regtest.network_id();
    vec![
        (rt, 0, PRE_FORK, Some(ACTIVATION)),
        (rt, ACTIVATION, POST_FORK, None),
        (Network::Testnet.network_id(), 0, PRE_FORK, None),
    ]
}

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

fn honest(height: u64) -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>) {
    build(height, specie_prover::signing_domain::fork_id_at_in(
        specie_prover::signing_domain::TEST_SCHEDULE_WITH_ACTIVATION, height))
}

fn build(height: u64, digest_fork: u32) -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>) {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xF0_1A_C7 ^ height);
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: EMISSION, owner: nd12(&mut r),
              salt: specie_prover::hash::coinbase_salt_12(&c, height, 0) },
        Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 99, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let txfe = vec![(21_000u64 + 1_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![specie_prover::air::multi_wots_batch24::tx_message(&c, &seeds[0])];
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let n = Network::Regtest.network_id();
    let prev = set_trace_signing_domain(
        [n & 0xFFFF, n >> 16, digest_fork & 0xFFFF, digest_fork >> 16]);
    let min_rows = (segs.len() * (DEPTH + 2)).next_power_of_two();
    let active = vec![true; segs.len()];
    let (trace, r_old, r_new) =
        block::build_trace_expiry(&c, DEPTH, EMISSION, &segs, &msgs, min_rows, &active, &txfe, height);
    let mut pis = block::public_inputs_fee_msgs_active(
        &c, &r_old, &r_new, EMISSION, specie_prover::state_machine::BASE_FEE_GENESIS, &segs, &msgs, &active);
    pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32);
    pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
    set_trace_signing_domain(prev);
    let air = BlockAir { c, depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height };
    (air, trace, pis)
}

fn claim_row(t: &mut p3_matrix::dense::RowMajorMatrix<F>, row: usize, height: u64) {
    let tbl = table();
    let (_, h_sel, fork, next) = tbl[row];
    let e = height.saturating_sub(h_sel);
    let g = next.map(|nh| (nh.saturating_sub(1)).saturating_sub(height)).unwrap_or(0);
    let rows = t.values.len() / block::WIDTH;
    for r in 0..rows {
        let b = r * block::WIDTH;
        for i in 0..block::FD_PAIRS {
            t.values[b + block::FD_COL_LO + i] = F::from_bool(i == row);
        }
        put_bits(&mut t.values, b + block::FD_E_COL, b + block::FD_EB_COL, e, block::FD_SLACK_BITS);
        put_bits(&mut t.values, b + block::FD_G_COL, b + block::FD_GB_COL, g, block::FD_SLACK_BITS);
        for lane in 0..2 {
            let d = ((fork >> (16 * lane)) & 0xFFFF) as u64;
            t.values[b + block::FD_D_COL + lane] = F::new(d as u32);
            for k in 0..16 {
                t.values[b + block::FD_DB_COL + 16 * lane + k] = F::from_bool((d >> k) & 1 == 1);
            }
        }
    }
}

fn put_bits(v: &mut [F], val_col: usize, bit_col: usize, val: u64, nbits: usize) {
    assert!(val < (1u64 << nbits), "a forged slack must stay inside the fragment's declared range");
    v[val_col] = F::new(val as u32);
    for k in 0..nbits {
        v[bit_col + k] = F::from_bool((val >> k) & 1 == 1);
    }
}

fn rejection(air: &BlockAir, t: &p3_matrix::dense::RowMajorMatrix<F>, pis: &Vec<F>) -> String {
    match common::constraint_outcome(air, t, pis) {
        common::Outcome::ConstraintRejected(m) => m,
        other => panic!("expected a constraint rejection, got {}: {other:?}", other.tag()),
    }
}

#[test]
fn honest_blocks_on_both_sides_of_the_activation_are_accepted() {
    for h in [ACTIVATION - 500, ACTIVATION + 500] {
        let _g = block::forge_fork_pairs_for_test(table());
        let (air, trace, pis) = honest(h);
        assert!(
            !common::constraint_rejects(&air, &trace, &pis),
            "an honest regtest block at height {h} must satisfy the fork-domain fragment over a schedule \
             WITH an activation — this is the leg that shows is satisfiable at all"
        );
    }
}

#[test]
fn claiming_a_future_fork_before_its_activation_is_rejected() {
    let h = ACTIVATION - 500;
    let _g = block::forge_fork_pairs_for_test(table());
    let (air, trace, pis) = honest(h);
    let mut t = trace;
    claim_row(&mut t, 1, h);
    let msg = rejection(&air, &t, &pis);
    assert!(
        msg.contains("left: 2130705933"),
        "a block at {h} claiming the fork that activates at {ACTIVATION} must be rejected by with \
         residual p−500 = 2130705933 — got: {msg}"
    );
}

#[test]
fn keeping_the_retired_fork_after_an_activation_is_rejected() {
    let h = ACTIVATION + 500;
    let _g = block::forge_fork_pairs_for_test(table());
    let (air, trace, pis) = honest(h);
    let mut t = trace;
    claim_row(&mut t, 0, h);
    let msg = rejection(&air, &t, &pis);
    assert!(
        msg.contains("left: 2130705932"),
        "a block at {h} keeping the fork retired at {ACTIVATION} must be rejected with residual \
         p−501 = 2130705932 — got: {msg}"
    );
}

#[test]
fn the_two_sides_of_an_activation_carry_different_fork_limbs() {
    let _g = block::forge_fork_pairs_for_test(table());
    let (_, pre, _) = honest(ACTIVATION - 500);
    let (_, post, _) = honest(ACTIVATION + 500);
    let lo = |t: &p3_matrix::dense::RowMajorMatrix<F>| t.values[block::FD_D_COL];
    assert_ne!(
        lo(&pre),
        lo(&post),
        "pre- and post-activation blocks must carry different fork limbs, or the fork schedule would be \
         decorative across an activation"
    );
    assert_eq!(lo(&post), F::new(POST_FORK), "the post-activation block must carry the NEW fork");
    assert_eq!(lo(&pre), F::new(PRE_FORK), "the pre-activation block must carry the OLD fork");
}

#[test]
#[ignore]
fn print_prove_verify_matrix() {
    let (air, trace, pis) = honest(0);
    let rows = trace.values.len() / block::WIDTH;
    let db = rows.trailing_zeros() as usize;
    let cfg = make_config();
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).expect("setup");
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    println!("no-override, h=0, rows={rows}: {:?}", verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).err());

    {
        let _g = block::forge_fork_pairs_for_test(table());
        let (air, trace, pis) = honest(0);
        let rows = trace.values.len() / block::WIDTH;
        let db = rows.trailing_zeros() as usize;
        let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).expect("setup");
        let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
        println!("override, h=0, rows={rows}: {:?}", verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).err());
    }
    {
        let (air, trace, pis) = honest(1500);
        let rows = trace.values.len() / block::WIDTH;
        let db = rows.trailing_zeros() as usize;
        let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).expect("setup");
        let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
        println!("no-override, h=1500, rows={rows}: {:?}", verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).err());
    }
}


#[test]
fn a_pre_activation_signature_is_not_revalidated_after_the_activation() {
    let h = ACTIVATION + 500;
    let _g = block::forge_fork_pairs_for_test(table());
    let (air, stale, pis) = build(h, PRE_FORK);
    let msg = rejection(&air, &stale, &pis);
    assert!(
        msg.contains("nonzero value on row"),
        "a block at {h} whose digests were computed under the fork retired at {ACTIVATION} MUST be \
         rejected — got: {msg}"
    );
    let (air2, fresh, pis2) = build(h, POST_FORK);
    assert!(
        !common::constraint_rejects(&air2, &fresh, &pis2),
        "with the digest fork CORRECTED the same block must be accepted, or the rejection above was not \
         attributable to the stale signing domain"
    );
}

#[test]
fn without_an_override_the_production_table_is_used() {
    use specie_prover::air::fork_domain_model::production_pairs;
    let prod = production_pairs();
    assert!(prod.iter().all(|p| p.3.is_none()), "no production entry has a successor");
    assert_eq!(prod.len(), block::FD_PAIRS, "the column count IS production's pair count");
}

#[test]
#[ignore]
fn print_honest_outcome_by_height() {
    for h in [0u64, 1, 500, 999, 1000, 1500] {
        let _g = block::forge_fork_pairs_for_test(table());
        let (air, trace, pis) = honest(h);
        println!("h={h:5} honest => {:?}", common::constraint_outcome(&air, &trace, &pis).tag());
    }
    for (h, row) in [(ACTIVATION - 500, 1usize), (ACTIVATION + 500, 0)] {
        let _g = block::forge_fork_pairs_for_test(table());
        let (air, trace, pis) = honest(h);
        let mut t = trace;
        claim_row(&mut t, row, h);
        println!("h={h:5} claiming row {row} => {}", rejection(&air, &t, &pis).replace('\n', " | "));
    }
}
