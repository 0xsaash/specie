//! Forged-witness negatives for the maturation link of the block AIR.
//! Each test keeps the trace honest and forges the maturation public inputs (or, for the sticky
//! carry, the carry columns) so that exactly one weld of the block AIR can reject it: the first
//! or second matured-leaf weld, the has2_mat bind, the no-maturation pin, the has2_mat boolean,
//! the matured-count step, the absent-mcb1 pin, and the sticky carry.
//! A block matures at most two coinbase segments. Rejection is classified strictly: only a
//! constraint assertion counts, any other panic fails the test. Constraint level only (no FRI),
//! depth 14; run with --release.
mod common;
use p3_field::AbstractField;
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2};

const DEPTH: usize = 14;
const EMISSION: u64 = 50;

fn w(seed: u32) -> Word12 { core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1))) }
fn cb(c: &Consts24) -> Seg { Seg { op: Op::CoinbaseInsert, amount: EMISSION, owner: w(0x1), salt: block::standalone_cb_salt(c, 0) } }
fn mat(amount: u64, owner: Word12, salt: Word12) -> Seg { Seg { op: Op::MaturedCoinbaseInsert, amount, owner, salt } }

/// Builds the honest trace and public inputs, applies the tamper, and reports strict rejection.
fn rejects(segs: &[Seg], tamper: impl FnOnce(&mut p3_matrix::dense::RowMajorMatrix<F>, &mut Vec<F>)) -> bool {
    let c = Consts24::frozen();
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (mut trace, r_old, r_new) = block::build_trace(&c, DEPTH, EMISSION, segs);
    let mut pis = block::public_inputs(&c, &r_old, &r_new, EMISSION, segs);
    tamper(&mut trace, &mut pis);
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    common::constraint_rejects(&air, &trace, &pis)
}

fn one_matured(c: &Consts24) -> (Vec<Seg>, Word12) {
    let (a, o, s) = (50_000_000u64, w(0x0A70), w(0x5A17));
    (vec![cb(c), mat(a, o, s)], commitment_of_12(c, a, &o, &s))
}
fn two_matured(c: &Consts24) -> (Vec<Seg>, Word12, Word12) {
    let (a0, o0, s0) = (40_000_000u64, w(0x0A70), w(0x5A10));
    let (a1, o1, s1) = (10_000_000u64, w(0x0A71), w(0x5A11));
    (vec![cb(c), mat(a0, o0, s0), mat(a1, o1, s1)], commitment_of_12(c, a0, &o0, &s0), commitment_of_12(c, a1, &o1, &s1))
}

#[test]
fn controls_one_and_two_maturations_accepted() {
    let c = Consts24::frozen();
    let (segs1, cm) = one_matured(&c);
    assert!(!rejects(&segs1, |_, p| {
        assert_eq!(&p[block::PI_MATURED..block::PI_MATURED + N2], &cm[..], "mcb0 = the matured commitment");
        assert_eq!(p[block::PI_HAS2MAT], F::zero(), "one maturation ⇒ has2_mat = 0");
    }), "the honest one-maturation block must satisfy the constraints (control)");
    let (segs2, cm0, cm1) = two_matured(&c);
    assert!(!rejects(&segs2, |_, p| {
        assert_eq!(&p[block::PI_MATURED..block::PI_MATURED + N2], &cm0[..], "mcb0 = the FIRST matured commitment");
        assert_eq!(&p[block::PI_MCB1..block::PI_MCB1 + N2], &cm1[..], "mcb1 = the SECOND matured commitment");
        assert_eq!(p[block::PI_HAS2MAT], F::one(), "two maturations ⇒ has2_mat = 1");
    }), "the honest two-maturation block must satisfy the constraints (control)");
}

#[test]
fn forged_mcb0_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let (segs, cm) = one_matured(&c);
    let forged = w(0xDEAD);
    assert_ne!(forged.to_vec(), cm.to_vec());
    common::assert_rejects!(rejects(&segs, |_, p| p[block::PI_MATURED..block::PI_MATURED + N2].copy_from_slice(&forged)),
        "a matured_leaf ≠ the inserted coin must be REJECTED (first leaf weld)");
}

#[test]
fn forged_mcb1_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let (segs, _, cm1) = two_matured(&c);
    let forged = w(0xBEEF);
    assert_ne!(forged.to_vec(), cm1.to_vec());
    common::assert_rejects!(rejects(&segs, |_, p| p[block::PI_MCB1..block::PI_MCB1 + N2].copy_from_slice(&forged)),
        "an mcb1 ≠ the second inserted coin must be REJECTED (second leaf weld)");
}

#[test]
fn absent_mcb1_pi_must_be_zero() {
    let c = Consts24::frozen();
    let (segs, _cm0) = one_matured(&c);
    for k in 0..N2 {
        common::assert_rejects!(
            rejects(&segs, |_, p| p[block::PI_MCB1 + k] += F::one()),
            "a nonzero mcb1 limb with has2_mat = 0 must be REJECTED by (1 − has2_mat)·mcb1 = 0"
        );
    }
}

#[test]
fn has2mat_without_second_segment_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let (segs, _) = one_matured(&c);
    let cm1 = commitment_of_12(&c, 10_000_000, &w(0x0A71), &w(0x5A11));
    common::assert_rejects!(rejects(&segs, |_, p| {
        p[block::PI_HAS2MAT] = F::one();
        p[block::PI_MCB1..block::PI_MCB1 + N2].copy_from_slice(&cm1);
    }), "has2_mat = 1 without a second matured segment must be REJECTED (MAT2ACC bind)");
}

#[test]
fn mcb0_nonzero_without_maturation_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let segs = vec![cb(&c), Seg { op: Op::InputDelete, amount: 100, owner: w(0xD1), salt: w(0xD2) },
        Seg { op: Op::OutputInsert, amount: 99, owner: w(0xE1), salt: w(0xE2) }];
    common::assert_rejects!(rejects(&segs, |_, p| p[block::PI_MATURED..block::PI_MATURED + N2].copy_from_slice(&w(0xDEAD))),
        "a nonzero mcb0 with no MaturedCoinbaseInsert must be REJECTED (no-maturation pin)");
}

#[test]
fn three_matured_segments_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let (a0, o0, s0) = (40_000_000u64, w(0x0A70), w(0x5A10));
    let (a1, o1, s1) = (10_000_000u64, w(0x0A71), w(0x5A11));
    let segs = vec![cb(&c), mat(a0, o0, s0), mat(a1, o1, s1), mat(a1, o1, s1)];
    common::assert_rejects!(rejects(&segs, |_, p| p[block::PI_HAS2MAT] = F::from_canonical_u32(2)),
        "three matured segments (has2_mat = 2) must be REJECTED (has2_mat boolean)");
}

#[test]
fn flat_mat2acc_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let (segs, _, _) = two_matured(&c);
    let h = DEPTH + 2;
    common::assert_rejects!(rejects(&segs, |t, p| {
        let total = t.values.len() / block::WIDTH;
        for row in (2 * h + 2)..total { t.values[row * block::WIDTH + block::MAT2ACC_COL] = F::zero(); }
        p[block::PI_HAS2MAT] = F::zero();
    }), "a flattened MAT2ACC with has2_mat = 0 under two maturations must be REJECTED (MAT2ACC step)");
}

#[test]
fn separated_double_insert_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let h = DEPTH + 2;
    let (a0, o0, s0) = (50_000_000u64, w(0x0A70), w(0x5A17));
    let segs = vec![cb(&c), mat(a0, o0, s0),
        Seg { op: Op::InputDelete, amount: 100, owner: w(0xD1), salt: w(0xD2) },
        Seg { op: Op::OutputInsert, amount: 99, owner: w(0xE1), salt: w(0xE2) },
        mat(a0, o0, s0)];
    assert!(!rejects(&segs, |_, p| assert_eq!(p[block::PI_HAS2MAT], F::one())), "the honest separated two-maturation block must be accepted (control)");
    common::assert_rejects!(rejects(&segs, |t, p| {
        let total = t.values.len() / block::WIDTH;
        for row in (3 * h)..(5 * h) { t.values[row * block::WIDTH + block::PREVMAT_COL] = F::zero(); }
        for row in (4 * h)..total { t.values[row * block::WIDTH + block::MAT2ACC_COL] = F::zero(); }
        p[block::PI_HAS2MAT] = F::zero();
    }), "the separated double-insert with reset carries must be REJECTED (sticky PREVMAT)");
}
