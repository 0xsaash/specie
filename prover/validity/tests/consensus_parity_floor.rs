//! Soundness tests for the FLOOR and bridge-lock minimum rules in the block AIR.
//!
//! Sub-threshold values must be rejected, which shows the constraints are not vacuous. Each negative
//! case conserves value, so only the rule under test can reject it. Covers a sub-FLOOR output of a
//! two-output tx, a coinbase salt that is not the derived one, and a v2 lock below the minimum amount
//! (checked with a boundary pair). Run with `--release`.

mod common;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, FLOOR, F_FEE};

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

/// Native constraint check of a block. Construction panics are classified.
fn prove_ok(segs: &[Seg], emission: u64, seed: u64) -> common::Outcome {
    let mut segs = segs.to_vec();
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        let c = Consts24::frozen();
        let depth = 14usize;
        let _ = seed;
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
        let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
        let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
        (air, trace, pis)
    }));
    match built {
        Err(e) => common::classify_construction(e),
        Ok((air, trace, pis)) => common::constraint_outcome(&air, &trace, &pis),
    }
}

#[test]
fn floor_two_output_subfloor_rejected() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xF100_2A);
    let emission = 50u64;
    let a_in = 200_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 2));
    let cb = |r: &mut SmallRng| Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(r), salt: block::standalone_cb_salt(&c, 0) };
    let del = |r: &mut SmallRng| Seg { op: Op::InputDelete, amount: a_in, owner: nd12(r), salt: nd12(r) };

    let mut rp = SmallRng::seed_from_u64(1);
    let o1 = 50_000u64;
    let o2 = a_in - rfee - o1;
    assert!(o2 >= FLOOR, "test setup: o2 must be ≥ FLOOR");
    let good = vec![
        cb(&mut rp), del(&mut rp),
        Seg { op: Op::OutputInsert, amount: o1, owner: nd12(&mut rp), salt: nd12(&mut rp) },
        Seg { op: Op::OutputInsert, amount: o2, owner: nd12(&mut rp), salt: nd12(&mut rp) },
    ];
    common::assert_proves("2-out tx with both outputs ≥ FLOOR must verify", prove_ok(&good, emission, 1));

    let bad_o2 = 1_000u64;
    let bad_o1 = a_in - rfee - bad_o2;
    let bad = vec![
        cb(&mut r), del(&mut r),
        Seg { op: Op::OutputInsert, amount: bad_o1, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: bad_o2, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    common::assert_constraint_rejected("a sub-FLOOR output in a 2-out tx must be UNPROVABLE", prove_ok(&bad, emission, 2));
}

#[test]
fn coinbase_wrong_salt_rejected() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xCB5A_17);
    let emission = 50u64;
    let a_in = 200_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let good = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_in - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    common::assert_proves("derived coinbase salt verifies (control)", prove_ok(&good, emission, 0));
    let mut bad = good.clone();
    bad[0].salt = nd12(&mut r);
    common::assert_constraint_rejected("non-derived coinbase salt must be UNPROVABLE", prove_ok(&bad, emission, 0));
}

#[test]
fn a_lock_below_minimum_rejected() {
    let c = Consts24::frozen();
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let change = 50_000u64;
    let build = |a_lock: u64, seed: u64| -> Vec<Seg> {
        let mut r = SmallRng::seed_from_u64(seed);
        let a_in = a_lock + rfee + change;
        vec![
            Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
            Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: change, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: ZERO12 },
        ]
    };
    use specie_prover::state_machine::MIN_LOCK_AMOUNT;
    let under = build(MIN_LOCK_AMOUNT - 1, 0xA10C_2B);
    common::assert_constraint_rejected(
        "a_lock one unit under MIN_LOCK_AMOUNT must be UNPROVABLE",
        prove_ok(&under, emission, 3),
    );
    let old_q10 = build(F_FEE + FLOOR, 0xA10C_2E);
    common::assert_constraint_rejected(
        "a_lock = F_FEE + FLOOR must be UNPROVABLE",
        prove_ok(&old_q10, emission, 3),
    );
    let old_min = build(FLOOR, 0xA10C_2C);
    common::assert_constraint_rejected(
        "a_lock = FLOOR (the minimum) must be UNPROVABLE",
        prove_ok(&old_min, emission, 3),
    );
    let at_min = build(MIN_LOCK_AMOUNT, 0xA10C_2D);
    common::assert_proves(
        "a_lock = MIN_LOCK_AMOUNT exactly must PROVE — without this the rejections above identify no rule",
        prove_ok(&at_min, emission, 3),
    );
}
