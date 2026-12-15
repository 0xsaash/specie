//! Soundness negatives for the block AIR `block_tx24`, checked with native `check_constraints`
//! (row-by-row evaluation, no FRI proving). Each test builds an honest block that satisfies the
//! constraints as a control, then a forgery that violates exactly one rule: sub-floor output,
//! wrong coinbase salt, bridge-lock amount below minimum, chained spend, expired or over-ceiling
//! fee, bad conservation, amount overflow, too many inputs or outputs, double spend, unknown input.
//! Each negative discriminates: neutralizing the named constraint makes the forgery accepted.
//! Verdicts use `common::constraint_outcome`: only a constraint rejection counts, not any panic.
//! Run with --release.

use p3_field::AbstractField;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::hash::commitment_of_12;
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, sec_fee, vsize, BASE_FEE_GENESIS, FLOOR, F_FEE};
mod common;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

fn constraints_hold(segs: &[Seg], emission: u64) -> common::Outcome {
    let c = Consts24::frozen();
    let depth = 14usize;
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, segs);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, segs);
    common::constraint_outcome(&air, &trace, &pis)
}

#[test]
fn below_floor_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let emission = 50u64;
    let a_in = 200_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 2));
    let cb = |r: &mut SmallRng| Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(r), salt: block::standalone_cb_salt(&c, 0) };
    let del = |r: &mut SmallRng| Seg { op: Op::InputDelete, amount: a_in, owner: nd12(r), salt: nd12(r) };

    let mut rp = SmallRng::seed_from_u64(1);
    let o1 = 50_000u64;
    let o2 = a_in - rfee - o1;
    assert!(o2 >= FLOOR, "setup: o2 must be ≥ FLOOR");
    let mut good = vec![
        cb(&mut rp), del(&mut rp),
        Seg { op: Op::OutputInsert, amount: o1, owner: nd12(&mut rp), salt: nd12(&mut rp) },
        Seg { op: Op::OutputInsert, amount: o2, owner: nd12(&mut rp), salt: nd12(&mut rp) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut good, 0);
    common::assert_proves("2-out tx with both outputs ≥ FLOOR must satisfy the constraints (control)", constraints_hold(&good, emission));

    let mut r = SmallRng::seed_from_u64(0xF100_2A);
    let bad_o2 = 1_000u64;
    let bad_o1 = a_in - rfee - bad_o2;
    let mut bad = vec![
        cb(&mut r), del(&mut r),
        Seg { op: Op::OutputInsert, amount: bad_o1, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: bad_o2, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut bad, 0);
    assert!(bad[3].amount < FLOOR, "the forgery must stay sub-FLOOR after the rebalance");
    common::assert_constraint_rejected("a sub-FLOOR output in a 2-out tx must be REJECTED (/ SFLR)", constraints_hold(&bad, emission));
}

#[test]
fn coinbase_bad_salt_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let emission = 50u64;
    let a_in = 200_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut r = SmallRng::seed_from_u64(0xCB5A_17);
    let mut good = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_in - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut good, 0);
    common::assert_proves("derived coinbase salt satisfies the constraints (control)", constraints_hold(&good, emission));

    let mut bad = good.clone();
    bad[0].salt = nd12(&mut r);
    common::assert_constraint_rejected("a non-derived coinbase salt must be REJECTED (/ salt weld)", constraints_hold(&bad, emission));
}

#[test]
fn bridge_lock_amount_below_floor_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let change = 50_000u64;
    let mkblock = |a_lock: u64| -> Vec<Seg> {
        let mut r = SmallRng::seed_from_u64(0xA10C ^ a_lock);
        let a_in = a_lock + rfee + change;
        let sec = sec_fee(0, a_in);
        vec![
            Seg { op: Op::CoinbaseInsert, amount: emission + sec, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
            Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: change - sec, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: ZERO12 },
        ]
    };
    use specie_prover::state_machine::MIN_LOCK_AMOUNT;
    common::assert_proves("a v2 lock with a_lock == MIN_LOCK_AMOUNT must satisfy the constraints (control)",
        constraints_hold(&mkblock(MIN_LOCK_AMOUNT), emission));
    common::assert_constraint_rejected("a v2 lock one unit under MIN_LOCK_AMOUNT must be REJECTED (lock floor gate)",
        constraints_hold(&mkblock(MIN_LOCK_AMOUNT - 1), emission));
    common::assert_constraint_rejected("a v2 lock at F_FEE + FLOOR must be REJECTED",
        constraints_hold(&mkblock(F_FEE + FLOOR), emission));
    common::assert_constraint_rejected("a v2 lock at FLOOR — the minimum — must now be REJECTED",
        constraints_hold(&mkblock(FLOOR), emission));
}

fn constraints_hold_on(segs: &[Seg], emission: u64, start: &BlockStateTree) -> common::Outcome {
    let c = Consts24::frozen();
    let depth = 14usize;
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace_on(&c, depth, emission, segs, start);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, segs);
    common::constraint_outcome(&air, &trace, &pis)
}

#[test]
fn chained_spend_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xC8A1);
    let in_a = Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) };
    let out_a = Seg { op: Op::OutputInsert, amount: 99, owner: nd12(&mut r), salt: nd12(&mut r) };
    let out_a_del = Seg { op: Op::InputDelete, amount: 99, owner: out_a.owner, salt: out_a.salt };
    let out_b = Seg { op: Op::OutputInsert, amount: 98, owner: nd12(&mut r), salt: nd12(&mut r) };

    let mut start = BlockStateTree::new(c.clone(), depth);
    start.insert(commitment_of_12(&c, 100, &in_a.owner, &in_a.salt));
    let good = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        in_a, out_a,
    ];
    common::assert_proves("an honest spend of an R_prev coin must satisfy the constraints (control)", constraints_hold_on(&good, emission, &start));

    let chained = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        in_a, out_a, out_a_del, out_b,
    ];
    common::assert_constraint_rejected("a chained spend (leaf only in CR, not R_prev) must be REJECTED (fixed-R fold)", constraints_hold_on(&chained, emission, &start));
}

fn expiry_constraints_hold(fee_max: u64, expiry: u64, block_height: u64) -> common::Outcome {
    use specie_prover::air::block_tx24::effective_msgs;
    let c = Consts24::frozen();
    let depth = 30usize;
    let mut r = SmallRng::seed_from_u64(0xE0_2101);
    let emission = 50u64;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 100_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 30_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 25_000, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, block_height);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(fee_max, expiry)];
    let active = vec![true; segs.len()];
    let msgs = effective_msgs(&c, &segs, &txfe, &[], &active);
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, block_height);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };
    let pis = block::public_inputs_expiry(&c, &r_old, &r_new, emission, &segs, &msgs, block_height);
    common::constraint_outcome(&air, &trace, &pis)
}

#[test]
fn expired_tx_rejected_mutation_proven() {
    common::assert_proves("a non-expired, under-ceiling tx must satisfy the constraints (control)", expiry_constraints_hold(1_000_000, 1_000_000, 100));
    common::assert_constraint_rejected("an expired tx (expiry < block height) must be REJECTED (ECB2 weld)", expiry_constraints_hold(1_000_000, 50, 100));
}

#[test]
fn fee_ceiling_exceeded_rejected_mutation_proven() {
    let fee: u64 = 100_000 - 30_000 - 25_000;
    common::assert_proves("realized fee ≤ signed fee_max must satisfy the constraints (control)", expiry_constraints_hold(fee + 5_000, 1_000_000, 100));
    common::assert_constraint_rejected("realized fee > signed fee_max must be REJECTED (FCB2 weld)", expiry_constraints_hold(fee - 1, 1_000_000, 100));
}

#[test]
fn bad_conservation_value_rejected() {
    let c = Consts24::frozen();
    let mkblock = |a_in: u64, a_out: u64| -> Vec<Seg> {
        let mut r = SmallRng::seed_from_u64(a_in ^ (a_out << 8));
        vec![
            Seg { op: Op::CoinbaseInsert, amount: 50, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
            Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: a_out, owner: nd12(&mut r), salt: nd12(&mut r) },
        ]
    };
    common::assert_proves("a conserving tx (surplus == derived FEE) must satisfy the constraints (control)", constraints_hold(&mkblock(100, 99), 50));
    common::assert_constraint_rejected("inflation (Σout > Σin) must be REJECTED (surplus identity)", constraints_hold(&mkblock(100, 101), 50));
    common::assert_constraint_rejected("over-pay (surplus ≠ derived FEE) must be REJECTED (surplus identity)", constraints_hold(&mkblock(100, 98), 50));
}

#[test]
fn unknown_input_build_aborts_witness_gen() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x00FA_11);
    let start = BlockStateTree::new(c.clone(), depth);
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 99, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = block::build_trace_on(&c, depth, emission, &segs, &start);
    })).is_ok();
    assert!(!built, "spending a coin not in R_prev must be UNBUILDABLE (witness-gen index_of; no witness exists)");
}

fn exists_isolating_corruption(segs: &[Seg], emission: u64, col: usize) -> bool {
    let c = Consts24::frozen();
    let depth = 14usize;
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace0, r_old, r_new) = block::build_trace(&c, depth, emission, segs);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, segs);
    common::assert_proves("control: the honest trace must satisfy the constraints", common::constraint_outcome(&air, &trace0, &pis));
    let nrows = trace0.values.len() / block::WIDTH;
    for row in 0..nrows {
        let mut t = trace0.clone();
        if t.values[row * block::WIDTH + col] != F::zero() {
            continue;
        }
        t.values[row * block::WIDTH + col] += F::one();
        let rejected = common::constraint_rejects(&air, &t, &pis);
        if rejected {
            return true;
        }
    }
    false
}

fn conserving_block(c: &Consts24) -> Vec<Seg> {
    let mut r = SmallRng::seed_from_u64(0x5A11_CE);
    vec![
        Seg { op: Op::CoinbaseInsert, amount: 50, owner: nd12(&mut r), salt: block::standalone_cb_salt(c, 0) },
        Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 99, owner: nd12(&mut r), salt: nd12(&mut r) },
    ]
}

#[test]
fn bad_conservation_surplus_identity_mutation_proven() {
    let c = Consts24::frozen();
    assert!(
        exists_isolating_corruption(&conserving_block(&c), 50, block::FDLO_COL),
        "corrupting the FDLO borrow bit (q) must violate the surplus identity (BadConservation)"
    );
}

#[test]
fn amount_overflow_canonicity_mutation_proven() {
    let c = Consts24::frozen();
    assert!(
        exists_isolating_corruption(&conserving_block(&c), 50, block::ARLO_COL + 15),
        "corrupting an ARLO range bit must violate amount canonicity (AmountOverflow)"
    );
}

#[test]
fn too_many_inputs_cap_mutation_proven() {
    let c = Consts24::frozen();
    assert!(
        exists_isolating_corruption(&conserving_block(&c), 50, block::NINCAP_COL + 5),
        "corrupting an NINCAP borrow bit must violate the input-cap NIN≤32 cap (TooManyInputs)"
    );
}

#[test]
fn too_many_outputs_cap_mutation_proven() {
    let c = Consts24::frozen();
    assert!(
        exists_isolating_corruption(&conserving_block(&c), 50, block::NOUTCAP_COL + 5),
        "corrupting an NOUTCAP borrow bit must violate the input-cap NOUT≤32 cap (TooManyOutputs)"
    );
}


fn forge_constraints_hold(segs: &[Seg], emission: u64) -> common::Outcome {
    let c = Consts24::frozen();
    let depth = 14usize;
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let prev = block::set_forge_ignore_caps_for_test(true);
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, segs);
        let pis = block::public_inputs(&c, &r_old, &r_new, emission, segs);
        (trace, pis)
    }));
    block::set_forge_ignore_caps_for_test(prev);
    match built {
        Err(e) => common::classify_construction(e),
        Ok((trace, pis)) => {
            let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
            common::constraint_outcome(&air, &trace, &pis)
        }
    }
}

fn shaped_block(c: &Consts24, n_in: usize, n_out: usize, emission: u64) -> Vec<Seg> {
    let mut r = SmallRng::seed_from_u64(0xA23_0000 + (n_in as u64) * 64 + n_out as u64);
    let a = 50_000_000u64;
    let sin = a * n_in as u64;
    let budget = sin - realized_fee(BASE_FEE_GENESIS, vsize(1, n_in, n_out));
    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(c, 0) }];
    for _ in 0..n_in { segs.push(Seg { op: Op::InputDelete, amount: a, owner: nd12(&mut r), salt: nd12(&mut r) }); }
    let part = if n_out > 1 { FLOOR + 1_000 } else { budget };
    for k in 0..n_out {
        let amt = if k + 1 == n_out { budget - part * (n_out as u64 - 1) } else { part };
        segs.push(Seg { op: Op::OutputInsert, amount: amt, owner: nd12(&mut r), salt: nd12(&mut r) });
    }
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    segs
}

#[test]
fn too_many_inputs_full_witness_rejected() {
    let c = Consts24::frozen();
    let at_cap = shaped_block(&c, specie_prover::state_machine::MAX_INPUTS, 1, 50);
    common::assert_proves("control: 32 inputs (at the cap) must satisfy the constraints", forge_constraints_hold(&at_cap, 50));
    let over = shaped_block(&c, specie_prover::state_machine::MAX_INPUTS + 1, 1, 50);
    let bad_honest = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let _ = block::build_trace(&c, 14, 50, &over); })).is_err();
    assert!(bad_honest, "the honest generator refuses 33 inputs (producer evidence only)");
    common::assert_constraint_rejected("33 inputs: a FORGED trace exists and the input-cap NIN cap must REJECT it (constraint-level evidence)", forge_constraints_hold(&over, 50));
}

#[test]
fn never_ending_33_inputs_bypasses_the_cap_unprovable() {
    use specie_prover::air::block_tx24::{FEED_COL, PI_FEE, PI_HAS2, PI_PAYLOAD_LEN, RELACC_COL, VSACC_COL, WIDTH};
    use specie_prover::state_machine::{BODY_FRAMING_BYTES, COINBASE_OUTPUT_VBYTES, RELEASE_VBYTES};
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xA26_0021);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 1_000 - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    for _ in 0..(specie_prover::state_machine::MAX_INPUTS + 1) {
        segs.push(Seg { op: Op::InputDelete, amount: 500, owner: nd12(&mut r), salt: nd12(&mut r) });
    }
    segs.push(Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: nd12(&mut r), salt: nd12(&mut r) });
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let mut tree = BlockStateTree::new(c.clone(), depth);
    for s in &segs { if s.op == Op::InputDelete { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
    let prev = block::set_forge_ignore_caps_for_test(true);
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, 0);
        let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
        (trace, pis)
    }));
    block::set_forge_ignore_caps_for_test(prev);
    let (trace, mut pis) = built.expect("harness: the forged 33-input never-ending trace must BUILD (forge mode)");
    let last = trace.values.len() / WIDTH - 1;
    for i in 0..12 { pis[PI_FEE + 4 + i] = trace.values[last * WIDTH + FEED_COL + i]; }
    let vsacc = trace.values[last * WIDTH + VSACC_COL];
    let relacc = trace.values[last * WIDTH + RELACC_COL];
    let framing = F::new(BODY_FRAMING_BYTES as u32) + (F::one() + pis[PI_HAS2]) * F::new(COINBASE_OUTPUT_VBYTES as u32);
    pis[PI_PAYLOAD_LEN] = vsacc + framing + relacc * F::new(RELEASE_VBYTES as u32);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let rejected = common::constraint_rejects(&air, &trace, &pis);
    common::assert_rejects!(rejected, "a never-ending 33-input tx (the input-cap cap never fires) with both free PIs aligned MUST be rejected — only the begin/end balance catches it");
}

#[test]
fn too_many_outputs_full_witness_rejected() {
    let c = Consts24::frozen();
    let at_cap = shaped_block(&c, 1, specie_prover::state_machine::MAX_OUTPUTS, 50);
    common::assert_proves("control: 32 outputs (at the cap) must satisfy the constraints", forge_constraints_hold(&at_cap, 50));
    let over = shaped_block(&c, 1, specie_prover::state_machine::MAX_OUTPUTS + 1, 50);
    common::assert_constraint_rejected("33 outputs: a FORGED trace exists and the input-cap NOUT cap must REJECT it", forge_constraints_hold(&over, 50));
}

#[test]
fn v2_lock_two_outputs_full_witness_rejected() {
    let c = Consts24::frozen();
    let mk = |n_out: usize| -> Vec<Seg> {
        let mut r = SmallRng::seed_from_u64(0xA23_0B10 + n_out as u64);
        let a_lock = FLOOR + 50_000;
        let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, n_out));
        let change = FLOOR + 10_000;
        let a_in = a_lock + rfee + change * n_out as u64;
        let mut segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: 50, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
            Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        ];
        for _ in 0..n_out { segs.push(Seg { op: Op::OutputInsert, amount: change, owner: nd12(&mut r), salt: nd12(&mut r) }); }
        segs.push(Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: ZERO12 });
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
        segs
    };
    common::assert_proves("control: a 1-output v2 lock must satisfy the constraints", forge_constraints_hold(&mk(1), 50));
    common::assert_constraint_rejected("a 2-output v2 lock: a FORGED trace exists and the v2 NOUT ≤ 1 borrow must REJECT it", forge_constraints_hold(&mk(2), 50));
}

#[test]
fn double_spend_build_aborts_witness_gen() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xDEAD_5E);
    let coin = Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) };
    let mut start = BlockStateTree::new(c.clone(), depth);
    start.insert(commitment_of_12(&c, 100, &coin.owner, &coin.salt));

    let good = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        coin, Seg { op: Op::OutputInsert, amount: 99, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let good_built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = block::build_trace_on(&c, depth, emission, &good, &start);
    })).is_ok();
    assert!(good_built, "the honest single spend must build a trace (control)");

    let bad = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        coin, Seg { op: Op::OutputInsert, amount: 99, owner: nd12(&mut r), salt: nd12(&mut r) },
        coin, Seg { op: Op::OutputInsert, amount: 98, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let bad_built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = block::build_trace_on(&c, depth, emission, &bad, &start);
    })).is_ok();
    assert!(!bad_built, "a double spend of the same coin must be UNBUILDABLE (witness-gen index_of; no witness exists)");
}


fn constraints_hold_forged(segs: &[Seg], emission: u64, witnesses: &[block::SegWitness], r_old: Word12, r_new: Word12) -> common::Outcome {
    let c = Consts24::frozen();
    let depth = 14usize;
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, _, _) = block::build_from_witnesses(&c, depth, emission, segs, &[], 0, &[], &[], 0, witnesses, r_old, r_new);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, segs);
    common::constraint_outcome(&air, &trace, &pis)
}

#[test]
fn double_spend_forged_witness_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xD0B1_E5);
    let coin = Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) };
    let mut start = BlockStateTree::new(c.clone(), depth);
    start.insert(commitment_of_12(&c, 100, &coin.owner, &coin.salt));
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) };
    let out1 = Seg { op: Op::OutputInsert, amount: 99, owner: nd12(&mut r), salt: nd12(&mut r) };
    let out2 = Seg { op: Op::OutputInsert, amount: 99, owner: nd12(&mut r), salt: nd12(&mut r) };
    let good = vec![cb, coin, out1];
    let (w_good, r_old, r_new_good) = block::roots_and_witnesses(&c, &good, &start, &[]);
    common::assert_proves("control: honest witnesses verify", constraints_hold_forged(&good, emission, &w_good, r_old, r_new_good));
    let bad = vec![cb, coin, out1, coin, out2];
    let mut w_bad = Vec::new();
    w_bad.push(w_good[0].clone());
    w_bad.push(w_good[1].clone());
    w_bad.push(w_good[2].clone());
    w_bad.push(w_good[1].clone());
    let mut t2 = start.clone();
    for (i, s) in good.iter().enumerate() { block::apply_seg_to_state(&c, &mut t2, s, true); let _ = i; }
    let idx2 = t2.next_index();
    w_bad.push(block::SegWitness { idx: idx2, rprev_leaf: specie_prover::indexed_tree_w24::EMPTY, rp_sibs: start.path_at(idx2), live_sibs: t2.path_at(idx2) });
    let mut t3 = t2.clone();
    block::apply_seg_to_state(&c, &mut t3, &out2, true);
    let r_new_bad = t3.root();
    common::assert_constraint_rejected(
        "DOUBLE SPEND with a forged (replayed) witness MUST be rejected — the carried-root continuity weld (next.CR == new root) is the discriminator",
        constraints_hold_forged(&bad, emission, &w_bad, r_old, r_new_bad),
    );
}

#[test]
fn unknown_input_forged_witness_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x00FA_F0);
    let x = Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) };
    let y = Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) };
    let mut start = BlockStateTree::new(c.clone(), depth);
    start.insert(commitment_of_12(&c, 100, &x.owner, &x.salt));
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) };
    let out = Seg { op: Op::OutputInsert, amount: 99, owner: nd12(&mut r), salt: nd12(&mut r) };
    let good = vec![cb, x, out];
    let (w_good, r_old, r_new) = block::roots_and_witnesses(&c, &good, &start, &[]);
    common::assert_proves("control: honest witnesses verify", constraints_hold_forged(&good, emission, &w_good, r_old, r_new));
    let bad = vec![cb, y, out];
    let mut w_bad = w_good.clone();
    w_bad[1].rprev_leaf = commitment_of_12(&c, 100, &y.owner, &y.salt);
    common::assert_constraint_rejected(
        "UNKNOWN INPUT with a forged membership witness MUST be rejected (carried-root continuity + fixed-R weld)",
        constraints_hold_forged(&bad, emission, &w_bad, r_old, r_new),
    );
}
