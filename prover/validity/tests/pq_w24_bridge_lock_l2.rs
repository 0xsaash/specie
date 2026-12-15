//! Proves a bridge-lock transaction end to end through the production block AIR (`block_tx24`).
//! The lock transaction's digest (lock struct word, input and output commitments, mint commitment,
//! chain id and lock word) is rebuilt in the digest accumulator and welded to the signed message
//! via `MACC == TXMSG`. Negatives: a forged mint commitment, chain id or a_lock in the folded
//! digest is unprovable, as are fee-ceiling, expiry and segment-ordering violations.
//! Run with `--release`: the soundness negatives panic under debug constraint checking.

mod common;
use p3_matrix::Matrix as _;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{bridge_op_digest_of, standalone_cb_salt, BlockAir, BDACC_COL, Op, Seg, CPERM_COL, WIDTH};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, sec_fee, vsize, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

fn build_lock_block_cfg(fee_max: u64, expiry: u64, block_height: u64) -> (p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, BlockAir, usize, usize) {
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xB0_1C_C0);
    let a_in = 500_000u64;
    let a_lock = 25_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let mint = nd12(&mut r);
    let chain_id = nd12(&mut r);
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del = Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let chg = Seg { op: Op::OutputInsert, amount: a_in - rfee - a_lock, owner: nd12(&mut r), salt: nd12(&mut r) };
    let lock = Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: chain_id };
    let mut segs = vec![cb, del, chg, lock];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, block_height);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(fee_max, expiry)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0])];
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, block_height);
    assert_eq!(trace.width(), WIDTH);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: block_height };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    (trace, pis, air, segs.len(), depth)
}

fn build_lock_block() -> (p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, BlockAir, usize, usize) {
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    build_lock_block_cfg(rfee + 1_000, 1_000_000, 0)
}

fn outcome(air: &BlockAir, depth: usize, n_segs: usize, trace: p3_matrix::dense::RowMajorMatrix<F>, pis: &Vec<F>) -> common::Outcome {
    match common::constraint_outcome(air, &trace, pis) {
        common::Outcome::Proves => {}
        other => return other,
    }
    let cfg = make_config();
    let db = (n_segs * (depth + 2)).next_power_of_two().trailing_zeros() as usize;
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, air, db).unwrap();
        let proof = prove_with_preprocessed(&cfg, air, trace, pis, Some(&pd));
        verify_with_preprocessed(&cfg, air, &proof, pis, Some(&vk)).is_ok()
    }));
    match r {
        Ok(true) => common::Outcome::Proves,
        Ok(false) => common::Outcome::ProofRejected,
        Err(e) => common::Outcome::UnexpectedPanic(common::panic_msg(e)),
    }
}
fn proves(air: &BlockAir, depth: usize, n_segs: usize, trace: p3_matrix::dense::RowMajorMatrix<F>, pis: &Vec<F>) -> bool {
    match outcome(air, depth, n_segs, trace, pis) {
        common::Outcome::Proves => true,
        common::Outcome::ConstraintRejected(_) => false,
        other => panic!("harness fault, not a verdict: {} {:?}", other.tag(), other),
    }
}

#[test]
fn bridge_lock_block_proves_and_verifies() {
    let (trace, pis, air, n, depth) = build_lock_block();
    common::assert_proves("an honest bridge-lock block must PROVE + VERIFY", outcome(&air, depth, n, trace, &pis));
}

#[test]
fn forged_lock_fold_value_is_unprovable() {
    let h = 32usize;
    let (trace, pis, air, n, depth) = build_lock_block();
    common::assert_proves("control: honest lock block proves", outcome(&air, depth, n, trace, &pis));

    for (label, seg2_row) in [("mint", 2usize), ("chain_id", 3), ("a_lock", 4)] {
        let (mut trace, pis, air, n, depth) = build_lock_block();
        let row = 2 * h + seg2_row;
        trace.values[row * WIDTH + CPERM_COL] += F::new(1);
        common::assert_constraint_rejected("a forged {label} in the lock dig-fold must be UNPROVABLE (MACC==TXMSG)", outcome(&air, depth, n, trace, &pis));
    }
}

#[test]
fn lock_fee_ceiling_and_expiry_enforced() {
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let (trace, pis, air, n, depth) = build_lock_block();
    common::assert_proves("control: honest lock block proves", outcome(&air, depth, n, trace, &pis));

    let (trace, pis, air, n, depth) = build_lock_block_cfg(rfee - 1, 1_000_000, 0);
    common::assert_constraint_rejected("a bridge-lock tx with realized fee > signed fee_max must be UNPROVABLE (fee-ceiling weld)", outcome(&air, depth, n, trace, &pis));

    let (trace, pis, air, n, depth) = build_lock_block_cfg(rfee + 1_000, 5, 100);
    common::assert_constraint_rejected("an expired bridge-lock tx (expiry < height) must be UNPROVABLE (expiry weld)", outcome(&air, depth, n, trace, &pis));
}

#[test]
fn forged_lock_selectors_are_unprovable() {
    use specie_prover::air::block_tx24::{SLKTX_COL, SLF_COL};
    let h = 32usize;
    let (trace, pis, air, n, depth) = build_lock_block();
    common::assert_proves("control: honest lock block proves", outcome(&air, depth, n, trace, &pis));

    let (mut trace, pis, air, n, depth) = build_lock_block();
    trace.values[(h + 1) * WIDTH + SLKTX_COL] = F::new(0);
    common::assert_constraint_rejected("SLKTX=0 on the lock reset (disable the version-limb mux) must be UNPROVABLE", outcome(&air, depth, n, trace, &pis));

    let (mut trace, pis, air, n, depth) = build_lock_block();
    trace.values[(2 * h + 2) * WIDTH + SLF_COL] = F::new(0);
    common::assert_constraint_rejected("SLF=0 on a lock fold row (drop a fold) must be UNPROVABLE", outcome(&air, depth, n, trace, &pis));
}

#[test]
fn lock_underpaid_fee_is_unprovable() {
    use specie_prover::air::block_tx24::{Op, Seg, OSUM_COL};
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xB0_1C_C0);
    let a_in = 500_000u64;
    let a_lock = 25_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del = Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let chg = Seg { op: Op::OutputInsert, amount: a_in - a_lock, owner: nd12(&mut r), salt: nd12(&mut r) };
    let lock = Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: nd12(&mut r) };
    let mut segs = vec![cb, del, chg, lock];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0])];
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    let _ = OSUM_COL;
    common::assert_constraint_rejected("an under-paid bridge-lock tx (inflated change ⇒ realized fee < rfee) must be UNPROVABLE (FEED weld)", outcome(&air, depth, segs.len(), trace, &pis));
}

#[test]
fn bridge_op_digest_folds_only_bridge_ops() {
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xB0_1C_C0);
    let a_in = 500_000u64;
    let a_lock = 25_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del = Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let chg = Seg { op: Op::OutputInsert, amount: a_in - rfee - a_lock, owner: nd12(&mut r), salt: nd12(&mut r) };
    let lock = Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: nd12(&mut r) };
    let mut segs = vec![cb, del, chg, lock];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0])];
    let (trace, _r, _rn) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let total = trace.values.len() / WIDTH;
    let bd_final: Word12 = core::array::from_fn(|i| trace.values[(total - 1) * WIDTH + BDACC_COL + i]);
    assert_eq!(bd_final, bridge_op_digest_of(&c, &segs, &[]), "BDACC == native bridge_op_digest (op-3 leaf)");
    assert_ne!(bd_final, ZERO12, "a lock block has a non-empty bridge-op-digest");

    let rfee1 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a1 = 200_000u64;
    let mut v1_segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: a1, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a1 - rfee1, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut v1_segs, 0);
    let v1_txfe = vec![(rfee1 + 1_000, 1_000_000u64)];
    let v1_seeds = block::block_tx_dig_seeds(&c, &v1_segs, &v1_txfe);
    let v1_msgs = vec![tx_message(&c, &v1_seeds[0])];
    let (v1_trace, _, _) = block::build_trace_expiry(&c, depth, emission, &v1_segs, &v1_msgs, 0, &[], &v1_txfe, 0);
    let v1_total = v1_trace.values.len() / WIDTH;
    let v1_bd: Word12 = core::array::from_fn(|i| v1_trace.values[(v1_total - 1) * WIDTH + BDACC_COL + i]);
    assert_eq!(v1_bd, ZERO12, "a v1 block folds no bridge op ⇒ BDACC == ZERO12 (v1-neutral)");
    assert_eq!(bridge_op_digest_of(&c, &v1_segs, &[]), ZERO12, "native bridge_op_digest of a v1 block is ZERO12");
}

#[test]
fn lock_seg_appended_to_v1_signed_tx_is_unprovable() {
    use specie_prover::air::block_tx24::{forge_spurious_lock_end_for_test, PI_FEE, TXEND_COL, VSACC_COL};
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_1EAF_F0E);
    let a_in = 500_000u64;
    let a_lock = 25_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mint = nd12(&mut r);
    let chain_id = nd12(&mut r);
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del = Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let chg = Seg { op: Op::OutputInsert, amount: a_in - rfee - a_lock, owner: nd12(&mut r), salt: nd12(&mut r) };
    let lock = Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: chain_id };
    let mut segs = vec![cb, del, chg, lock];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0])];
    let (mut trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    assert_eq!(trace.width(), WIDTH);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let mut pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    let tx_end_row = 2 * h + (h - 1);
    let total = trace.values.len() / WIDTH;
    let (vs, fd) = forge_spurious_lock_end_for_test(&mut trace.values, tx_end_row, rfee, a_lock, BASE_FEE_GENESIS);
    for rr in (tx_end_row + 1)..total { let b = rr * WIDTH; trace.values[b + TXEND_COL] = trace.values[b + TXEND_COL] - F::new(1); trace.values[b + VSACC_COL] = trace.values[b + VSACC_COL] - F::new(vs as u32); }
    for i in 0..12 { pis[PI_FEE + 4 + i] = fd[i]; }
    {
        let (trace0, r_old0, r_new0) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
        let pis0 = block::public_inputs_msgs(&c, &r_old0, &r_new0, emission, &segs, &msgs);
        common::assert_constraint_rejected("harness control: the unforged v1+lock build must be unprovable (base-fee derivation)", outcome(&air, depth, segs.len(), trace0, &pis0));
    }
    common::assert_constraint_rejected_fmt!(outcome(&air, depth, segs.len(), trace, &pis),
        "a BridgeLock seg appended to a V1-signed tx (SLKTX=0, STXLOCKW=1, LKA=a_lock) must be UNPROVABLE — otherwise a miner locks a v1 sender's change without a v2 signature");
}

#[test]
#[ignore]
fn diff_v2_vs_v1_plus_stray_lock() {
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_D1FF_0001);
    let a_in = 500_000u64; let a_lock = 25_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let mint = nd12(&mut r); let chain_id = nd12(&mut r);
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del_o = nd12(&mut r); let del_s = nd12(&mut r); let chg_o = nd12(&mut r); let chg_s = nd12(&mut r);
    let mk = |op: Op| { let mut v = vec![cb.clone(), Seg { op, amount: a_in, owner: del_o, salt: del_s }, Seg { op: Op::OutputInsert, amount: a_in - rfee - a_lock, owner: chg_o, salt: chg_s }, Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: chain_id }];
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut v, 0); v };
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let sa = mk(Op::InputDeleteLock); let sb = mk(Op::InputDelete);
    let ma = vec![tx_message(&c, &block::block_tx_dig_seeds(&c, &sa, &txfe)[0])];
    let mb = vec![tx_message(&c, &block::block_tx_dig_seeds(&c, &sb, &txfe)[0])];
    let (ta, _, _) = block::build_trace_expiry(&c, depth, emission, &sa, &ma, 0, &[], &txfe, 0);
    let (tb, _, _) = block::build_trace_expiry(&c, depth, emission, &sb, &mb, 0, &[], &txfe, 0);
    let rows = ta.values.len() / WIDTH;
    let mut diff_cols: Vec<(usize, Vec<usize>)> = Vec::new();
    for col in 0..WIDTH { let rs: Vec<usize> = (0..rows).filter(|&rr| ta.values[rr * WIDTH + col] != tb.values[rr * WIDTH + col]).collect(); if !rs.is_empty() { diff_cols.push((col, rs)); } }
    let mut i = 0; while i < diff_cols.len() { let mut j = i; while j + 1 < diff_cols.len() && diff_cols[j + 1].0 == diff_cols[j].0 + 1 && diff_cols[j + 1].1 == diff_cols[i].1 { j += 1; } let rs = &diff_cols[i].1; eprintln!("cols {}..={} rows {:?}{}", diff_cols[i].0, diff_cols[j].0, &rs[..rs.len().min(8)], if rs.len() > 8 { format!("… ({} rows)", rs.len()) } else { String::new() }); i = j + 1; }
}

#[test]
fn lock_seg_with_v1_seed_and_v2_tx_end_is_unprovable() {
    use specie_prover::air::block_tx24::{PI_FEE, PI_PAYLOAD_LEN};
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_5A1D_0002);
    let a_in = 500_000u64; let a_lock = 25_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let mint = nd12(&mut r); let chain_id = nd12(&mut r);
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del_o = nd12(&mut r); let del_s = nd12(&mut r); let chg_o = nd12(&mut r); let chg_s = nd12(&mut r);
    let mk = |op: Op| { let mut v = vec![cb.clone(), Seg { op, amount: a_in, owner: del_o, salt: del_s }, Seg { op: Op::OutputInsert, amount: a_in - rfee - a_lock, owner: chg_o, salt: chg_s }, Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: chain_id }];
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut v, 0); v };
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let sa = mk(Op::InputDeleteLock);
    let sb = mk(Op::InputDelete);
    let ma = vec![tx_message(&c, &block::block_tx_dig_seeds(&c, &sa, &txfe)[0])];
    let mb = vec![tx_message(&c, &block::block_tx_dig_seeds(&c, &sb, &txfe)[0])];
    assert_ne!(ma[0], mb[0], "the v1 and v2 signed messages differ (the lock fields are in the v2 seed)");
    let (ta, ra_old, ra_new) = block::build_trace_expiry(&c, depth, emission, &sa, &ma, 0, &[], &txfe, 0);
    let (tb, rb_old, rb_new) = block::build_trace_expiry(&c, depth, emission, &sb, &mb, 0, &[], &txfe, 0);
    assert_eq!((ra_old, ra_new), (rb_old, rb_new), "same leaves ⇒ same roots");
    let ops_a: Vec<Op> = sa.iter().map(|s| s.op).collect();
    let air = BlockAir { c: c.clone(), depth, segs: sa.len(), ops: ops_a, economics: true, derive_emission: false, height: 0 };
    let pis_a = block::public_inputs_msgs(&c, &ra_old, &ra_new, emission, &sa, &ma);
    common::assert_proves("control: the honest v2 lock block proves", outcome(&air, depth, sa.len(), ta.clone(), &pis_a));
    let rows = ta.values.len() / WIDTH;
    let take_a = |col: usize, row: usize| -> bool {
        matches!(col, 1759 | 2658 | 2660..=2886 | 3458 | 3997..=4059 | 4377 | 4844..=4939 | 5025) || (col == 4378 && row >= 2 * h)
    };
    let mut tf = tb.clone();
    for row in 0..rows { for col in 0..WIDTH { if take_a(col, row) { tf.values[row * WIDTH + col] = ta.values[row * WIDTH + col]; } } }
    refold_lkd(&mut tf.values);
    let ops_b: Vec<Op> = sb.iter().map(|s| s.op).collect();
    let air_f = BlockAir { c: c.clone(), depth, segs: sb.len(), ops: ops_b, economics: true, derive_emission: false, height: 0 };
    let mut pis = block::public_inputs_msgs(&c, &rb_old, &rb_new, emission, &sb, &mb);
    for i in 0..12 { pis[PI_FEE + 4 + i] = pis_a[PI_FEE + 4 + i]; }
    pis[PI_PAYLOAD_LEN] = pis_a[PI_PAYLOAD_LEN];
    common::assert_constraint_rejected_fmt!(outcome(&air_f, depth, sb.len(), tf, &pis),
        "a lock tx whose delete run carries SLKTX=0 (v1 signed message) while its change output + lock seg carry SLKTX=1 must be UNPROVABLE — the version selector must be constant across the tx");
}

fn refold_lkd(v: &mut [F]) {
    use specie_prover::air::block_tx24::{CPERM_COL, LKD_COL, SLF_COL};
    use specie_prover::poseidon2_w24::{perm_block, PB2, W2, N2};
    let c = Consts24::frozen();
    let lkperm = LKD_COL + N2;
    let total = v.len() / WIDTH;
    let mut lkd = [F::new(0); N2];
    for row in 0..total {
        let b = row * WIDTH;
        v[b + LKD_COL..b + LKD_COL + N2].copy_from_slice(&lkd);
        let mut lin = [F::new(0); W2];
        lin[..N2].copy_from_slice(&lkd);
        for i in 0..N2 { lin[N2 + i] = v[b + CPERM_COL + i]; }
        let (lp, lout) = perm_block(&c, &lin);
        v[b + lkperm..b + lkperm + PB2].copy_from_slice(&lp);
        if v[b + SLF_COL] == F::new(1) { lkd = lout; }
    }
}

fn dig_family(col: usize) -> bool {
    matches!(col, 1520..=1758 | 2977..=3215 | 3431..=3443 | 3459..=3947 | 3948..=3959 | 4379)
}

#[test]
fn register_seg_with_v1_seed_and_v3_tx_end_is_unprovable() {
    use specie_prover::air::block_tx24::{PI_FEE, PI_PAYLOAD_LEN};
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_5A1D_0003);
    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let a_in = reg_fee + rfee + 500_000;
    let a_out = a_in - reg_fee - rfee;
    let chain_id = nd12(&mut r);
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_out, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeRegister, amount: 0, owner: chain_id, salt: ZERO12 },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let ma = vec![tx_message(&c, &block::block_tx_dig_seeds(&c, &segs, &txfe)[0])];
    let (ta, ra_old, ra_new) = block::build_trace_expiry(&c, depth, emission, &segs, &ma, 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops: ops.clone(), economics: true, derive_emission: false, height: 0 };
    let pis_a = block::public_inputs_msgs(&c, &ra_old, &ra_new, emission, &segs, &ma);
    common::assert_proves("control: the honest v3 register block proves", outcome(&air, depth, segs.len(), ta.clone(), &pis_a));
    let segs_v1 = segs[..3].to_vec();
    let mb = vec![tx_message(&c, &block::block_tx_dig_seeds(&c, &segs_v1, &txfe)[0])];
    assert_ne!(ma[0], mb[0]);
    block::set_escape_v1_register_for_test(true);
    let (tb, rb_old, rb_new) = block::build_trace_expiry(&c, depth, emission, &segs, &mb, 0, &[], &txfe, 0);
    block::set_escape_v1_register_for_test(false);
    assert_eq!((ra_old, ra_new), (rb_old, rb_new), "same leaves ⇒ same roots");
    let rows = ta.values.len() / WIDTH;
    let mut tf = tb.clone();
    for row in 0..rows { for col in 0..WIDTH {
        let take_a = !dig_family(col) && !(col == specie_prover::air::block_tx24::SRGTX_COL && row < 2 * h);
        if take_a { tf.values[row * WIDTH + col] = ta.values[row * WIDTH + col]; }
    } }
    refold_lkd(&mut tf.values);
    let mut pis = pis_a.clone();
    let prev_slots = block::set_trace_slots(Some(block::last_trace_slots()[..segs_v1.len()].to_vec()));
    let pis_v1 = block::public_inputs_msgs(&c, &rb_old, &rb_new, emission, &segs_v1, &mb);
    block::set_trace_slots(prev_slots);
    let _ = (PI_FEE, PI_PAYLOAD_LEN);
    for i in 0..12 { pis[6 * 12 + 6 + i] = pis_v1[6 * 12 + 6 + i]; }
    common::assert_constraint_rejected_fmt!(outcome(&air, depth, segs.len(), tf, &pis),
        "a register tx whose delete run carries SRGTX=0 (v1 signed message) while its change output + register seg carry SRGTX=1 must be UNPROVABLE — the version selector must be constant across the tx");
}

#[test]
fn lock_seg_via_matured_separator_after_v1_tx_is_unprovable() {
    use specie_prover::air::block_tx24::{forge_spurious_lock_end_for_test, PI_FEE, TXEND_COL, VSACC_COL};
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_A58_5E9);
    let a_in = 500_000u64; let a_lock = 25_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mint = nd12(&mut r); let chain_id = nd12(&mut r);
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_in - rfee - a_lock, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: chain_id },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let msgs = vec![tx_message(&c, &block::block_tx_dig_seeds(&c, &segs, &txfe)[0])];
    let (mut trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let mut pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    let tx_end_row = 2 * h + (h - 1);
    let total = trace.values.len() / WIDTH;
    let (vs, fd) = forge_spurious_lock_end_for_test(&mut trace.values, tx_end_row, rfee, a_lock, BASE_FEE_GENESIS);
    for rr in (tx_end_row + 1)..total { let b = rr * WIDTH; trace.values[b + TXEND_COL] = trace.values[b + TXEND_COL] - F::new(1); trace.values[b + VSACC_COL] = trace.values[b + VSACC_COL] - F::new(vs as u32); }
    for i in 0..12 { pis[PI_FEE + 4 + i] = fd[i]; }
    common::assert_constraint_rejected_fmt!(outcome(&air, depth, segs.len(), trace, &pis),
        "a BridgeLock seg reached through a matured-coinbase separator after a v1 tx-end forged as a lock end must be UNPROVABLE (lock predecessor pin)");
}

#[test]
fn lock_end_marker_transferred_to_v1_tx_is_unprovable() {
    use specie_prover::air::block_tx24::{forge_spurious_lock_end_for_test, repair_tx_end_fee_witness_for_test, FDLO_COL, IAMT_COL, OSUM_COL, PI_FEE, STXLOCKW_COL, TXEND_COL, VSACC_COL};
    use p3_field::PrimeField32;
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_A59_0001);
    let a_in = 500_000u64; let b_in = 700_000u64; let a_lock = 25_000u64;
    let rfee1 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let rfee2 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let mint = nd12(&mut r); let chain_id = nd12(&mut r);
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_in - rfee1 - a_lock, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::InputDeleteLock, amount: b_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: b_in - rfee2, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: chain_id },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee1 + 1_000, 1_000_000u64), (rfee2 + 1_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0]), tx_message(&c, &seeds[1])];
    {
        let mut hs = segs.clone();
        hs[2].amount = a_in - rfee1 - sec_fee(0, a_in);
        hs[4].amount = b_in - rfee2 - a_lock - sec_fee(0, b_in);
        let hseeds = block::block_tx_dig_seeds(&c, &hs, &txfe);
        let hmsgs = vec![tx_message(&c, &hseeds[0]), tx_message(&c, &hseeds[1])];
        let (ht, ho, hn) = block::build_trace_expiry(&c, depth, emission, &hs, &hmsgs, 0, &[], &txfe, 0);
        let hair = BlockAir { c: c.clone(), depth, segs: hs.len(), ops: ops.clone(), economics: true, derive_emission: false, height: 0 };
        let hpis = block::public_inputs_msgs(&c, &ho, &hn, emission, &hs, &hmsgs);
        common::assert_proves("control: the honest v1 + v2-lock two-tx block proves", outcome(&hair, depth, hs.len(), ht, &hpis));
    }
    let (mut trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let mut pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    let total = trace.values.len() / WIDTH;
    let (ra, rb) = (3 * h - 1, 5 * h - 1);
    let v = &mut trace.values;
    assert_eq!(v[rb * WIDTH + STXLOCKW_COL], F::new(1), "honest build: B's tx-end carries the lock marker");
    v[rb * WIDTH + STXLOCKW_COL] = F::new(0);
    assert!(repair_tx_end_fee_witness_for_test(v, rb, rfee2, BASE_FEE_GENESIS, vsize(2, 1, 1)));
    {
        let (il, ol) = (v[rb * WIDTH + IAMT_COL].as_canonical_u32() as i64, v[rb * WIDTH + OSUM_COL].as_canonical_u32() as i64);
        let q = (il - ol - (rfee2 & 0xFFFF) as i64).div_euclid(65536);
        let bits = ((q + 64) as u64) & 0xFFFF;
        for k in 0..16 { v[rb * WIDTH + FDLO_COL + k] = F::new(((bits >> k) & 1) as u32); }
    }
    let (vs, fd) = forge_spurious_lock_end_for_test(v, ra, rfee1, a_lock, BASE_FEE_GENESIS);
    for rr in (ra + 1)..total { let b = rr * WIDTH; v[b + TXEND_COL] = v[b + TXEND_COL] - F::new(1); v[b + VSACC_COL] = v[b + VSACC_COL] - F::new(vs as u32); }
    for i in 0..12 { pis[PI_FEE + 4 + i] = fd[i]; }
    common::assert_constraint_rejected_fmt!(outcome(&air, depth, segs.len(), trace, &pis),
        "the lock-end marker moved from the v2 tx to an unrelated v1 tx (LKD == LK2D still holds) must be UNPROVABLE — else A's change pays B's lock");
}

fn lock_forge(seed: u64, diff_mint: bool, diff_chain: bool, diff_amount: bool) -> bool { lock_forge_p(seed, diff_mint, diff_chain, diff_amount, false, false) }
fn lock_forge_p(seed: u64, diff_mint: bool, diff_chain: bool, diff_amount: bool, patch_lock_side: bool, patch_lword: bool) -> bool {
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(seed);
    let a_in = 500_000u64;
    let x_lock = 25_000u64;
    let y_lock = if diff_amount { 100_000u64 } else { x_lock };
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let (mint_x, chain_x) = (nd12(&mut r), nd12(&mut r));
    let mint_y = if diff_mint { nd12(&mut r) } else { mint_x };
    let chain_y = if diff_chain { nd12(&mut r) } else { chain_x };
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del = Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let chg_owner = nd12(&mut r); let chg_salt = nd12(&mut r);
    let mut segs_x = vec![cb.clone(), del.clone(), Seg { op: Op::OutputInsert, amount: a_in - rfee - x_lock, owner: chg_owner, salt: chg_salt }, Seg { op: Op::BridgeLock, amount: x_lock, owner: mint_x, salt: chain_x }];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs_x, 0);
    let mut segs_y = vec![cb, del, Seg { op: Op::OutputInsert, amount: a_in - rfee - y_lock, owner: chg_owner, salt: chg_salt }, Seg { op: Op::BridgeLock, amount: y_lock, owner: mint_y, salt: chain_y }];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs_y, 0);
    let ops: Vec<Op> = segs_y.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let msgs = vec![tx_message(&c, &block::block_tx_dig_seeds(&c, &segs_x, &txfe)[0])];
    let my = vec![tx_message(&c, &block::block_tx_dig_seeds(&c, &segs_y, &txfe)[0])];
    assert_ne!(msgs[0], my[0], "the signed message differs from what the Y segment would sign");
    block::set_forge_lock_fold_words_for_test(Some([mint_x, chain_x, specie_prover::digest_w24::lock_word(x_lock)]));
    let (mut trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs_y, &msgs, 0, &[], &txfe, 0);
    block::set_forge_lock_fold_words_for_test(None);
    if patch_lock_side {
        use specie_prover::air::block_tx24::{LWIN_COL, LWORD_COL, refold_lock_side_digest_for_test};
        let h = depth + 2;
        let lock_row0 = 3 * h;
        let v = &mut trace.values;
        let lw_x = specie_prover::digest_w24::lock_word(x_lock);
        for i in 0..12 {
            if diff_mint { v[lock_row0 * WIDTH + LWIN_COL + i] = mint_x[i]; }
            if diff_chain { v[(lock_row0 + 1) * WIDTH + LWIN_COL + i] = chain_x[i]; }
            if diff_amount {
                v[(lock_row0 + h - 2) * WIDTH + LWIN_COL + i] = lw_x[i];
                if patch_lword { for rr in lock_row0..(lock_row0 + h) { v[rr * WIDTH + LWORD_COL + i] = lw_x[i]; } }
            }
        }
        refold_lock_side_digest_for_test(v, depth, segs_y.len());
    }
    let air = BlockAir { c: c.clone(), depth, segs: segs_y.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs_y, &msgs);
    proves(&air, depth, segs_y.len(), trace, &pis)
}
#[test]
fn lock_side_cells_set_to_signed_mint_rejected_by_row0_pin() {
    common::assert_unprovable!(lock_forge_p(0x_A60_0021, true, false, false, true, false), "LWIN on the lock segment's commit-row-0 set to the SIGNED mint (segment mint differs) must be rejected by the row-0 pin");
}
#[test]
fn lock_side_cells_set_to_signed_chain_rejected_by_row1_pin() {
    common::assert_unprovable!(lock_forge_p(0x_A60_0022, false, true, false, true, false), "LWIN on commit-row-1 set to the SIGNED chain_id must be rejected by the row-1 pin");
}
#[test]
fn lock_side_win_set_to_signed_amount_rejected_by_row_h2_pin() {
    common::assert_unprovable!(lock_forge_p(0x_A60_0023, false, false, true, true, false), "LWIN(h−2) set to the SIGNED lock word (LWORD honest) must be rejected by the row h−2 pin");
}
#[test]
fn lock_side_word_set_to_signed_amount_rejected_by_lword_origin_pin() {
    common::assert_unprovable!(lock_forge_p(0x_A60_0024, false, false, true, true, true), "LWORD (+ LWIN(h−2)) set to the SIGNED lock word must be rejected by LWORD's commit-row-0 origin pin");
}
#[test]
fn lock_segment_differs_from_signed_lock_words_is_unprovable() {
    common::assert_unprovable!(lock_forge(0x_A60_0001, true, true, true), "a lock SEGMENT (amount / mint / chain) that differs from the words the signed message folded must be UNPROVABLE — else a producer redirects the sender's lock");
}
#[test]
fn lock_segment_mint_differs_from_signed_is_unprovable() {
    common::assert_unprovable!(lock_forge(0x_A60_0011, true, false, false), "a lock segment whose MINT differs from the signed mint must be UNPROVABLE (LWIN:= INO[N2..] on commit-row-0)");
}
#[test]
fn lock_segment_chain_differs_from_signed_is_unprovable() {
    common::assert_unprovable!(lock_forge(0x_A60_0012, false, true, false), "a lock segment whose CHAIN_ID differs from the signed chain_id must be UNPROVABLE (LWIN:= INO[N2..] on commit-row-1)");
}
#[test]
fn lock_segment_amount_differs_from_signed_is_unprovable() {
    common::assert_unprovable!(lock_forge(0x_A60_0013, false, false, true), "a lock segment whose AMOUNT differs from the signed lock word must be UNPROVABLE (LWORD carried to row h−2; the surplus's LKA tied at the boundary)");
}

#[test]
fn register_segment_differs_from_signed_chain_id_is_unprovable() {
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_A60_0002);
    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let a_in = reg_fee + rfee + 500_000;
    let (chain_x, chain_y) = (nd12(&mut r), nd12(&mut r));
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del = Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let out = Seg { op: Op::OutputInsert, amount: a_in - reg_fee - rfee, owner: nd12(&mut r), salt: nd12(&mut r) };
    let mut segs_x = vec![cb.clone(), del.clone(), out.clone(), Seg { op: Op::BridgeRegister, amount: 0, owner: chain_x, salt: ZERO12 }];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs_x, 0);
    let mut segs_y = vec![cb, del, out, Seg { op: Op::BridgeRegister, amount: 0, owner: chain_y, salt: ZERO12 }];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs_y, 0);
    let ops: Vec<Op> = segs_y.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let msgs = vec![tx_message(&c, &block::block_tx_dig_seeds(&c, &segs_x, &txfe)[0])];
    {
        let my = vec![tx_message(&c, &block::block_tx_dig_seeds(&c, &segs_y, &txfe)[0])];
        let (t, o, n) = block::build_trace_expiry(&c, depth, emission, &segs_y, &my, 0, &[], &txfe, 0);
        let air = BlockAir { c: c.clone(), depth, segs: segs_y.len(), ops: ops.clone(), economics: true, derive_emission: false, height: 0 };
        let p = block::public_inputs_msgs(&c, &o, &n, emission, &segs_y, &my);
        common::assert_proves("control: the honest register block proves", outcome(&air, depth, segs_y.len(), t, &p));
    }
    block::set_forge_lock_fold_words_for_test(Some([chain_x, ZERO12, ZERO12]));
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs_y, &msgs, 0, &[], &txfe, 0);
    block::set_forge_lock_fold_words_for_test(None);
    let air = BlockAir { c: c.clone(), depth, segs: segs_y.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs_y, &msgs);
    common::assert_constraint_rejected_fmt!(outcome(&air, depth, segs_y.len(), trace, &pis),
        "a register SEGMENT whose chain_id differs from the signed chain_id must be UNPROVABLE");
}

#[test]
fn zero_output_lock_all_is_refused_at_production_depth() {
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_0FF_10CC);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 0));
    let a_lock = specie_prover::state_machine::F_FEE + specie_prover::state_machine::FLOOR + 50_000;
    let a_in = a_lock + rfee;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 10_000, 1_000_000u64)];
    let msgs = vec![tx_message(&c, &block::block_tx_dig_seeds(&c, &segs, &txfe)[0])];
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    common::assert_rejected_at(
        "a 0-output lock-all v2 tx must be REFUSED at production depth, by the NOUTL pin",
        outcome(&air, depth, segs.len(), trace, &pis),
        (depth + 2) + (depth + 1),
        1,
    );
}

