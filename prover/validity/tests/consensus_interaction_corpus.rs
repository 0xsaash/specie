//! Consensus interaction corpus: a small, hand-chosen set of production-depth block cases.
//!
//! Random seeds in `consensus_differential.rs` run at depth 14 without derived emission and cannot
//! reach the mechanisms covered here. Each case uses production parameters: state depth 30 (where
//! the message weld is live), derived emission, the real height and coinbase salts, and per-tx fee
//! ceiling and expiry. Each pairs a valid control with invalid witnesses that must each be rejected
//! by one intended constraint. Cases: a non-genesis base-fee update with fee ceiling and expiry;
//! two coinbase outputs plus a release with occupancy binding; padding versus no padding and the
//! 128 to 129 total-input class boundary. Run with `--release`.
mod common;
use common::*;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg, PI_BLOCK_LOAD, PI_HEIGHT, PI_PAYLOAD_LEN};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::hash::{bridge_derived_salt_12, coinbase_salt_12};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{base_fee_next, payload_vbytes, realized_fee, sec_fee, vsize, AGG_LAG, BASE_FEE_GENESIS, EMISSION_INITIAL, FLOOR, MAX_INPUTS, MAX_PAYLOAD, RELEASE_VBYTES, TOP_SIG_CLASS};

const DEPTH: usize = 30;
fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

/// Builds a production-parameter block, optionally patches public inputs, and classifies it.
fn outcome(c: &Consts24, segs: &[Seg], txfe: &[(u64, u64)], base_fee: u64, parent: (u64, u64, u64), h: u64, prove: bool, patch: impl Fn(&mut Vec<F>) + std::panic::UnwindSafe) -> Outcome {
    let ops: Vec<Op> = segs.iter().enumerate().map(|(i, s)| if i >= 1 && s.op == Op::CoinbaseInsert { Op::OutputInsert } else { s.op }).collect();
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: true, height: h };
    let (mut segs, txfe, c2) = (segs.to_vec(), txfe.to_vec(), c.clone());
    stage(&air, move || {
        let mut segs = segs.to_vec();
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, h);
        let seeds = block::block_tx_dig_seeds(&c2, &segs, &txfe);
        let mut msgs: Vec<Word12> = Vec::new();
        let mut tx = 0usize;
        for (i, s) in segs.iter().enumerate() {
            if s.op == Op::InputDelete {
                if i > 0 && segs[i - 1].op != Op::InputDelete && !msgs.is_empty() { tx += 1; }
                msgs.push(tx_message(&c2, &seeds[tx]));
            }
        }
        let prev_bf = block::set_trace_base_fee(base_fee);
        let prev_par = block::set_trace_parent_triple(parent.0, parent.1, parent.2);
        let (trace, r_old, r_new) = block::build_trace_expiry(&c2, DEPTH, EMISSION_INITIAL, &segs, &msgs, 0, &[], &txfe, h);
        let mut pis = block::public_inputs_fee_msgs(&c2, &r_old, &r_new, EMISSION_INITIAL, base_fee, &segs, &msgs);
        block::set_trace_base_fee(prev_bf);
        block::set_trace_parent_triple(prev_par.0, prev_par.1, prev_par.2);
        pis[PI_HEIGHT] = F::new((h & 0xFFFF) as u32);
        pis[PI_HEIGHT + 1] = F::new(((h >> 16) & 0xFFFF) as u32);
        patch(&mut pis);
        (trace, pis)
    }, false, prove)
}
fn cb(c: &Consts24, r: &mut SmallRng, h: u64, idx: u64, amount: u64) -> Seg { Seg { op: Op::CoinbaseInsert, amount, owner: nd12(r), salt: coinbase_salt_12(c, h, idx) } }
fn del(r: &mut SmallRng, a: u64) -> Seg { Seg { op: Op::InputDelete, amount: a, owner: nd12(r), salt: nd12(r) } }
fn out(r: &mut SmallRng, a: u64) -> Seg { Seg { op: Op::OutputInsert, amount: a, owner: nd12(r), salt: nd12(r) } }
const GENESIS_PARENT: (u64, u64, u64) = (BASE_FEE_GENESIS, 0, 0);
const FULL_PARENT: (u64, u64, u64) = (BASE_FEE_GENESIS, MAX_PAYLOAD, TOP_SIG_CLASS);

#[test]
fn a_fee_update_x_ceiling_x_expiry() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xA43_0A);
    let h = 2u64;
    let fee = base_fee_next(FULL_PARENT.0, FULL_PARENT.1, FULL_PARENT.2);
    assert!(fee > BASE_FEE_GENESIS, "a full parent must RAISE the rule fee (got {fee}) — else this case is not a non-genesis update");
    let (rfee, rfee_gen) = (realized_fee(fee, vsize(1, 1, 1)), realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1)));
    assert!(rfee > rfee_gen, "the raised fee must change the realized fee ({rfee} vs {rfee_gen})");
    let a_in = 100_000u64;
    let sec = sec_fee(h, a_in);
    let blk = |r: &mut SmallRng, priced_at: u64| vec![cb(&c, r, h, 0, EMISSION_INITIAL), del(r, a_in), out(r, a_in - realized_fee(priced_at, vsize(1, 1, 1)))];
    assert_proves("A control (fee 3, ceiling EXACTLY realized + sec, expiry == h)", outcome(&c, &blk(&mut r, fee), &[(rfee + sec, h)], fee, FULL_PARENT, h, true, |_| {}));
    assert_proves("A interaction control (ceiling rfee−1 valid at the genesis fee)", outcome(&c, &blk(&mut r, BASE_FEE_GENESIS), &[(rfee + sec - 1, h)], BASE_FEE_GENESIS, GENESIS_PARENT, h, true, |_| {}));
    assert_constraint_rejected("ceiling one under realized + sec at the raised fee (FeeCeilingExceeded)", outcome(&c, &blk(&mut r, fee), &[(rfee + sec - 1, h)], fee, FULL_PARENT, h, false, |_| {}));
    assert_constraint_rejected("expiry h−1 at the raised fee (ExpiredTx)", outcome(&c, &blk(&mut r, fee), &[(rfee + sec, h - 1)], fee, FULL_PARENT, h, false, |_| {}));
    assert_constraint_rejected("header baseFee 2 after a full parent", outcome(&c, &blk(&mut r, BASE_FEE_GENESIS), &[(rfee_gen + sec, h)], BASE_FEE_GENESIS, FULL_PARENT, h, false, |_| {}));
    eprintln!("A: fee {BASE_FEE_GENESIS}→{fee} update × ceiling × expiry — 2 controls prove, 3 witnesses constraint-rejected");
}

#[test]
fn b_two_coinbase_outputs_release_occupancy() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xA43_0B);
    let h = AGG_LAG + 1;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a_in = 50_000u64;
    let split = 1_000_000u64;
    let nf = nd12(&mut r);
    let blk = |r: &mut SmallRng| vec![
        cb(&c, r, h, 0, EMISSION_INITIAL - split),
        cb(&c, r, h, 1, split),
        del(r, a_in), out(r, a_in - rfee),
        Seg::bridge_release(&c, nf, 25_000, h, nd12(r)),
    ];
    let txfe = [(rfee + 100, 1_000_000u64)];
    let mut segs = blk(&mut r);
    let (pl, ld) = block::block_occupancy(&segs, &[]);
    let pv = |ncb: u64, nrel: u64| payload_vbytes(ncb, [(1u8, 1usize, 1usize)], nrel);
    assert_eq!(pl, pv(2, 1), "occupancy counts BOTH coinbase outputs, the tx and the release");
    assert_eq!(ld, 1);
    let cb_delta = (pv(2, 1) - pv(1, 1)) as u32;
    let rel_delta = (pv(2, 1) - pv(2, 0)) as u32;
    assert_eq!(rel_delta as u64, RELEASE_VBYTES);
    assert_proves("B control (2 coinbase outputs + v1 tx + release)", outcome(&c, &segs, &txfe, BASE_FEE_GENESIS, GENESIS_PARENT, h, true, |_| {}));
    assert_constraint_rejected("payload_len without the 2nd coinbase output", outcome(&c, &segs, &txfe, BASE_FEE_GENESIS, GENESIS_PARENT, h, false, move |p| p[PI_PAYLOAD_LEN] -= F::new(cb_delta)));
    assert_constraint_rejected("payload_len without the release", outcome(&c, &segs, &txfe, BASE_FEE_GENESIS, GENESIS_PARENT, h, false, move |p| p[PI_PAYLOAD_LEN] -= F::new(rel_delta)));
    assert_constraint_rejected("block_load + 1", outcome(&c, &segs, &txfe, BASE_FEE_GENESIS, GENESIS_PARENT, h, false, |p| p[PI_BLOCK_LOAD] += F::new(1)));
    let mut free_salt = blk(&mut r);
    free_salt[1].salt = nd12(&mut r);
    assert_constraint_rejected("2nd coinbase output with a non-derived salt", outcome(&c, &free_salt, &txfe, BASE_FEE_GENESIS, GENESIS_PARENT, h, false, |_| {}));
    let mut over = blk(&mut r);
    over[1].amount += 1;
    assert_constraint_rejected("coinbase split sums to emission + 1", outcome(&c, &over, &txfe, BASE_FEE_GENESIS, GENESIS_PARENT, h, false, |_| {}));
    eprintln!("B: 2 coinbase outputs + release + occupancy — control proves, 5 witnesses constraint-rejected");
}

fn conserving_tx(r: &mut SmallRng, n_in: usize, n_out: usize) -> Vec<Seg> {
    let a = 2_000_000u64;
    let sin = a * n_in as u64;
    let budget = sin - realized_fee(BASE_FEE_GENESIS, vsize(1, n_in, n_out));
    let mut v: Vec<Seg> = (0..n_in).map(|_| del(r, a)).collect();
    let part = if n_out > 1 { FLOOR + 5_000 } else { budget };
    for k in 0..n_out { v.push(out(r, if k + 1 == n_out { budget - part * (n_out as u64 - 1) } else { part })); }
    v
}
fn txfe_for(segs: &[Seg]) -> Vec<(u64, u64)> {
    let n_tx = segs.windows(2).filter(|w| w[1].op == Op::InputDelete && w[0].op != Op::InputDelete).count();
    vec![(1_000_000u64, 1_000_000u64); n_tx]
}
#[test]
fn c_padding_and_class_boundary() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xA43_0C);
    let h = 3u64;
    let mut np = vec![cb(&c, &mut r, h, 0, EMISSION_INITIAL)];
    np.extend(conserving_tx(&mut r, 1, 1));
    np.extend(conserving_tx(&mut r, 1, 4));
    assert_eq!(np.len(), 8);
    assert!((np.len() * (DEPTH + 2)).is_power_of_two(), "no-padding shape");
    let fe = txfe_for(&np);
    assert_proves("C control (no padding, 256 rows)", outcome(&c, &np, &fe, BASE_FEE_GENESIS, GENESIS_PARENT, h, true, |_| {}));
    let mut np_bad = np.clone(); np_bad.last_mut().unwrap().amount += 1;
    assert_constraint_rejected("non-conserving last output on the padding-free boundary", outcome(&c, &np_bad, &fe, BASE_FEE_GENESIS, GENESIS_PARENT, h, false, |_| {}));
    let mut pd = np.clone();
    pd.extend(conserving_tx(&mut r, 1, 1));
    assert!(!(pd.len() * (DEPTH + 2)).is_power_of_two(), "padded shape");
    let fe2 = txfe_for(&pd);
    assert_proves("C control (padded, 320→512 rows)", outcome(&c, &pd, &fe2, BASE_FEE_GENESIS, GENESIS_PARENT, h, true, |_| {}));
    let mut pd_bad = pd.clone(); pd_bad.last_mut().unwrap().amount += 1;
    assert_constraint_rejected("non-conserving last output before the padding rows", outcome(&c, &pd_bad, &fe2, BASE_FEE_GENESIS, GENESIS_PARENT, h, false, |_| {}));
    let mut k128 = vec![cb(&c, &mut r, h, 0, EMISSION_INITIAL)];
    for _ in 0..4 { k128.extend(conserving_tx(&mut r, MAX_INPUTS, 1)); }
    let mut k129 = k128.clone();
    k129.extend(conserving_tx(&mut r, 1, 1));
    let (fe128, fe129) = (txfe_for(&k128), txfe_for(&k129));
    assert_eq!(block::block_occupancy(&k128, &[]).1, 128);
    assert_eq!(block::block_occupancy(&k129, &[]).1, 129);
    assert_proves("C control (128 inputs, class 128)", outcome(&c, &k128, &fe128, BASE_FEE_GENESIS, GENESIS_PARENT, h, true, |_| {}));
    assert_proves("C control (129 inputs, class 256)", outcome(&c, &k129, &fe129, BASE_FEE_GENESIS, GENESIS_PARENT, h, true, |_| {}));
    assert_constraint_rejected("129-input block claiming block_load 128", outcome(&c, &k129, &fe129, BASE_FEE_GENESIS, GENESIS_PARENT, h, false, |p| p[PI_BLOCK_LOAD] = F::new(128)));
    assert_constraint_rejected("128-input block claiming block_load 129", outcome(&c, &k128, &fe128, BASE_FEE_GENESIS, GENESIS_PARENT, h, false, |p| p[PI_BLOCK_LOAD] = F::new(129)));
    eprintln!("C: padding/no-padding + 128→129 class boundary — 4 controls prove, 4 witnesses constraint-rejected");
}
