//! Production-depth shape sweep for the block_tx24 AIR.
//! The tx_message lane, which links the signed message to the tx's reconstructed digest, is baked only
//! for tree height h >= 19, so depth-14 negatives say nothing about signature binding.
//! This sweep runs every tx shape the grammar admits at depth 30 (h = 32, production) and asserts:
//!   (a) liveness: the honest block proves;
//!   (b) signature liveness: flipping one limb of any tx's signed message makes the block unprovable.
//! The trace and public inputs are rebuilt with the flipped message, so the message digest and owner
//! welds stay consistent and the only rejector is the lane weld MACC == TXMSG for that tx.
//! Shapes the grammar rejects are asserted unprovable. Run with `--release`.
mod common;
use p3_matrix::Matrix as _;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg, WIDTH};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, FLOOR, F_FEE};

const DEPTH: usize = 30;

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF)) }

fn outcome(air: &BlockAir, n_segs: usize, trace: p3_matrix::dense::RowMajorMatrix<F>, pis: &Vec<F>) -> common::Outcome {
    match common::constraint_outcome(air, &trace, pis) {
        common::Outcome::Proves => {}
        other => return other,
    }
    let cfg = make_config();
    let db = (n_segs * (DEPTH + 2)).next_power_of_two().trailing_zeros() as usize;
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, air, db).unwrap();
        let proof = prove_with_preprocessed(&cfg, air, trace, pis, Some(&pd));
        verify_with_preprocessed(&cfg, air, &proof, pis, Some(&vk)).is_ok()
    })) {
        Ok(true) => common::Outcome::Proves,
        Ok(false) => common::Outcome::ProofRejected,
        Err(e) => common::Outcome::UnexpectedPanic(common::panic_msg(e)),
    }
}

fn sweep(name: &str, segs: &[Seg], txfe: &[(u64, u64)], height: u64) {
    let c = Consts24::frozen();
    let mut owned = segs.to_vec();
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut owned, height);
    let segs: &[Seg] = &owned;
    let emission = 50u64;
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (msgs, tx_of_msg) = msgs_per_input(&c, segs, txfe);
    let n_tx = tx_of_msg.iter().max().map(|&t| t + 1).unwrap_or(0);
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height };
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, DEPTH, emission, segs, &msgs, 0, &[], txfe, height);
    assert_eq!(trace.width(), WIDTH);
    let mut pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, segs, &msgs);
    pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32); pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
    if std::env::var("SWEEP_DIAG").is_ok() { eprintln!("[{name}] check_constraints: {:?}", common::constraint_outcome(&air, &trace, &pis)); }
    common::assert_proves(&format!("[{name}] LIVENESS: the honest block must prove at production depth"), outcome(&air, segs.len(), trace, &pis));
    for t in 0..n_tx {
        let mut m = msgs.clone();
        for (k, &tk) in tx_of_msg.iter().enumerate() { if tk == t { m[k][0] = m[k][0] + F::new(1); } }
        let (trace, r_old, r_new) = block::build_trace_expiry(&c, DEPTH, emission, segs, &m, 0, &[], txfe, height);
        let mut pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, segs, &m);
        pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32); pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
        common::assert_constraint_rejected_fmt!(outcome(&air, segs.len(), trace, &pis),
            "[{name}] SIGNATURE-LIVENESS: tx {t}'s signed message flipped by one limb must be UNPROVABLE (the lane weld must be live for this tx)");
    }
    eprintln!("[{name}] ok: honest proves; {n_tx} tx message(s) each bound");
}

fn msgs_per_input(c: &Consts24, segs: &[Seg], txfe: &[(u64, u64)]) -> (Vec<Word12>, Vec<usize>) {
    let seeds = block::block_tx_dig_seeds(c, segs, txfe);
    let (mut msgs, mut tx_of) = (Vec::new(), Vec::new());
    let mut cur: isize = -1; let mut prev_del = false;
    for s in segs {
        let is_del = matches!(s.op, Op::InputDelete | Op::InputDeleteLock);
        if is_del { if !prev_del { cur += 1; } msgs.push(tx_message(c, &seeds[cur as usize])); tx_of.push(cur as usize); }
        prev_del = is_del;
    }
    (msgs, tx_of)
}

fn grammar_rejects(name: &str, segs: &[Seg], txfe: &[(u64, u64)]) {
    let c = Consts24::frozen();
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (msgs, _) = msgs_per_input(&c, segs, txfe);
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, DEPTH, 50, segs, &msgs, 0, &[], txfe, 0);
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, 50, segs, &msgs);
    common::assert_constraint_rejected_fmt!(outcome(&air, segs.len(), trace, &pis), "[{name}] this layout is outside the circuit's grammar and must be UNPROVABLE");
}

fn cb(c: &Consts24, r: &mut SmallRng) -> Seg { Seg { op: Op::CoinbaseInsert, amount: 50, owner: nd12(r), salt: standalone_cb_salt(c, 0) } }
fn v1(r: &mut SmallRng, n_in: usize, n_out: usize, a_in: u64) -> (Vec<Seg>, (u64, u64)) {
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, n_in, n_out));
    let total = a_in * n_in as u64;
    let mut v = Vec::new();
    for _ in 0..n_in { v.push(Seg { op: Op::InputDelete, amount: a_in, owner: nd12(r), salt: nd12(r) }); }
    let each = (total - rfee) / n_out as u64;
    for o in 0..n_out { let amt = if o + 1 == n_out { total - rfee - each * (n_out as u64 - 1) } else { each }; v.push(Seg { op: Op::OutputInsert, amount: amt, owner: nd12(r), salt: nd12(r) }); }
    (v, (rfee + 1_000, 1_000_000))
}
fn v2(r: &mut SmallRng, a_in: u64, a_lock: u64, with_change: bool) -> (Vec<Seg>, (u64, u64)) {
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, if with_change { 1 } else { 0 }));
    let mut v = vec![Seg { op: Op::InputDeleteLock, amount: if with_change { a_in } else { a_lock + rfee }, owner: nd12(r), salt: nd12(r) }];
    if with_change { v.push(Seg { op: Op::OutputInsert, amount: a_in - rfee - a_lock, owner: nd12(r), salt: nd12(r) }); }
    v.push(Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(r), salt: nd12(r) });
    (v, (rfee + 1_000, 1_000_000))
}
fn v3(r: &mut SmallRng) -> (Vec<Seg>, (u64, u64)) {
    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let a_in = reg_fee + rfee + 500_000;
    (vec![
        Seg { op: Op::InputDelete, amount: a_in, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::OutputInsert, amount: a_in - reg_fee - rfee, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::BridgeRegister, amount: 0, owner: nd12(r), salt: ZERO12 },
    ], (rfee + 1_000, 1_000_000))
}

#[test] fn shape_v1_1in_1out() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(1); let (t, f) = v1(&mut r, 1, 1, 500_000); let mut s = vec![cb(&c, &mut r)]; s.extend(t); sweep("v1 1in/1out", &s, &[f], 0); }
#[test] fn shape_v1_2in_1out() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(2); let (t, f) = v1(&mut r, 2, 1, 300_000); let mut s = vec![cb(&c, &mut r)]; s.extend(t); sweep("v1 2in/1out", &s, &[f], 0); }
#[test] fn shape_v1_1in_2out() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(3); let (t, f) = v1(&mut r, 1, 2, 500_000); let mut s = vec![cb(&c, &mut r)]; s.extend(t); sweep("v1 1in/2out", &s, &[f], 0); }
#[test] fn shape_v1_3in_3out() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(4); let (t, f) = v1(&mut r, 3, 3, 400_000); let mut s = vec![cb(&c, &mut r)]; s.extend(t); sweep("v1 3in/3out", &s, &[f], 0); }
#[test] fn shape_two_v1_txs() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(5); let (t1, f1) = v1(&mut r, 1, 1, 500_000); let (t2, f2) = v1(&mut r, 2, 2, 300_000); let mut s = vec![cb(&c, &mut r)]; s.extend(t1); s.extend(t2); sweep("two v1 txs", &s, &[f1, f2], 0); }
#[test] fn shape_v2_lock_1out() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(6); let (t, f) = v2(&mut r, 500_000, 25_000, true); let mut s = vec![cb(&c, &mut r)]; s.extend(t); sweep("v2 lock 1out", &s, &[f], 0); }
#[test] fn shape_v2_lock_0out_is_rejected() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(7); let (t, f) = v2(&mut r, 0, F_FEE + FLOOR + 50_000, false); let mut s = vec![cb(&c, &mut r)]; s.extend(t); grammar_rejects("v2 lock 0out (lock-all) — lock change-output requires one output", &s, &[f]); }
#[test] fn shape_two_v2_locks_accepted() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(8); let (t1, f1) = v2(&mut r, 500_000, 25_000, true); let (t2, f2) = v2(&mut r, 700_000, 90_000, true); let mut s = vec![cb(&c, &mut r)]; s.extend(t1); s.extend(t2); sweep("two v2 lock txs (K = 2)", &s, &[f1, f2], 0); }
#[test] fn shape_v2_then_v1_is_grammar_rejected() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(18); let (t1, f1) = v2(&mut r, 500_000, 25_000, true); let (t2, f2) = v1(&mut r, 1, 1, 500_000); let mut s = vec![cb(&c, &mut r)]; s.extend(t1); s.extend(t2); grammar_rejects("v2 lock then v1 (violates bridge-tx suffix)", &s, &[f1, f2]); }
#[test] fn shape_v1_then_v2_lock() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(13); let (t1, f1) = v1(&mut r, 1, 1, 500_000); let (t2, f2) = v2(&mut r, 700_000, 90_000, true); let mut s = vec![cb(&c, &mut r)]; s.extend(t1); s.extend(t2); sweep("v1 then v2 lock (last)", &s, &[f1, f2], 0); }
#[test] fn shape_v3_register() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(9); let (t, f) = v3(&mut r); let mut s = vec![cb(&c, &mut r)]; s.extend(t); sweep("v3 register", &s, &[f], 0); }
#[test] fn shape_v1_matured_separator_v1_is_grammar_rejected() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(10); let (t1, f1) = v1(&mut r, 1, 1, 500_000); let (t2, f2) = v1(&mut r, 1, 1, 400_000); let mut s = vec![cb(&c, &mut r)]; s.extend(t1); s.push(Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: nd12(&mut r), salt: nd12(&mut r) }); s.extend(t2); grammar_rejects("v1 | matured | v1", &s, &[f1, f2]); }
#[test] fn shape_matured_leading_then_two_v1() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(14); let (t1, f1) = v1(&mut r, 1, 1, 500_000); let (t2, f2) = v1(&mut r, 1, 1, 400_000); let mut s = vec![cb(&c, &mut r), Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: nd12(&mut r), salt: nd12(&mut r) }]; s.extend(t1); s.extend(t2); sweep("matured | v1 | v1", &s, &[f1, f2], 0); }
#[test] fn shape_v2_then_v3_accepted() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(11); let (t1, f1) = v2(&mut r, 500_000, 25_000, true); let (t2, f2) = v3(&mut r); let mut s = vec![cb(&c, &mut r)]; s.extend(t1); s.extend(t2); sweep("v2 lock then v3 register (K = 2)", &s, &[f1, f2], 0); }
#[test] fn shape_v1_then_v3_register() { let c = Consts24::frozen(); let mut r = SmallRng::seed_from_u64(15); let (t1, f1) = v1(&mut r, 2, 1, 300_000); let (t2, f2) = v3(&mut r); let mut s = vec![cb(&c, &mut r)]; s.extend(t1); s.extend(t2); sweep("v1 then v3 register (last)", &s, &[f1, f2], 0); }


#[test]
fn shape_v1_then_release() {
    use specie_prover::hash::bridge_derived_salt_12;
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(16);
    let height = 100u64;
    let (t1, f1) = v1(&mut r, 1, 1, 500_000);
    let nf = nd12(&mut r); let dest = nd12(&mut r);
    let rel = Seg::bridge_release(&c, nf, 25_000, height, dest);
    let mut s = vec![Seg { op: Op::CoinbaseInsert, amount: 50, owner: nd12(&mut r), salt: specie_prover::hash::coinbase_salt_12(&c, height, 0) }];
    s.extend(t1); s.push(rel);
    sweep("v1 then release (height 100)", &s, &[f1], height);
}

#[test]
fn every_shape_satisfies_the_constraints_without_proving() {
    let c = Consts24::frozen();
    let emission = 50u64;
    let mut bad = 0;
    let cases: Vec<(&str, u64, Box<dyn Fn(&mut SmallRng) -> (Vec<Seg>, Vec<(u64, u64)>)>)> = vec![
        ("v1 1in/1out", 1, Box::new(|r| { let (t, f) = v1(r, 1, 1, 500_000); (t, vec![f]) })),
        ("v1 2in/1out", 2, Box::new(|r| { let (t, f) = v1(r, 2, 1, 300_000); (t, vec![f]) })),
        ("v1 1in/2out", 3, Box::new(|r| { let (t, f) = v1(r, 1, 2, 500_000); (t, vec![f]) })),
        ("v1 3in/3out", 4, Box::new(|r| { let (t, f) = v1(r, 3, 3, 400_000); (t, vec![f]) })),
        ("two v1", 5, Box::new(|r| { let (mut t, f1) = v1(r, 1, 1, 500_000); let (t2, f2) = v1(r, 2, 2, 300_000); t.extend(t2); (t, vec![f1, f2]) })),
        ("v2 lock 1out", 6, Box::new(|r| { let (t, f) = v2(r, 500_000, 25_000, true); (t, vec![f]) })),
        ("v3 register", 9, Box::new(|r| { let (t, f) = v3(r); (t, vec![f]) })),
        ("v1 then v2", 13, Box::new(|r| { let (mut t, f1) = v1(r, 1, 1, 500_000); let (t2, f2) = v2(r, 700_000, 90_000, true); t.extend(t2); (t, vec![f1, f2]) })),
        ("v1 then v3", 15, Box::new(|r| { let (mut t, f1) = v1(r, 2, 1, 300_000); let (t2, f2) = v3(r); t.extend(t2); (t, vec![f1, f2]) })),
    ];
    for (name, seed, mk) in cases {
        let mut r = SmallRng::seed_from_u64(seed);
        let (t, txfe) = mk(&mut r);
        let mut segs = vec![cb(&c, &mut r)];
        segs.extend(t);
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let (msgs, _) = msgs_per_input(&c, &segs, &txfe);
        let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
        let (trace, r_old, r_new) = block::build_trace_expiry(&c, DEPTH, emission, &segs, &msgs, 0, &[], &txfe, 0);
        let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
        let o = common::constraint_outcome(&air, &trace, &pis);
        let ok = matches!(o, common::Outcome::Proves);
        eprintln!("  {:<14} {}", name, if ok { "constraints HOLD".to_string() } else { format!("{o:?}") });
        bad += !ok as usize;
    }
    assert_eq!(bad, 0, "{bad} shape(s) still violate the constraints");
}
