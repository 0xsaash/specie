//! Independent negative tests for the index public input of registry_transition24.
//! Index linkage and deterministic allocation rely on the AIR binding that input to the folded path.
//! Each test keeps the Merkle fold honest and corrupts exactly one thing, so one accumulator
//! constraint is the rejector: a forged index, an offset or doubled first row, a padding row bit,
//! or a broken index or power recurrence. Evaluation uses native check_constraints in catch_unwind;
//! only constraint-builder assertion panics count as rejection.
//! Run with --release.

use p3_field::{AbstractField, Field};
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;
use p3_uni_stark::{prove, verify};

mod common;
use common::constraint_rejects;

use specie_prover::air::registry_transition24 as rt;
use specie_prover::config::make_config;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::registry_w24::{leaf_hash, Registry, DEPTH};

const ACTIVE: usize = 0;
const BIT: usize = 2;
const IDX: usize = rt::IDX_COL;
const POW: usize = rt::POW_COL;
const ABP: usize = rt::POW_COL + 1;

fn cw(t: u32) -> Word12 {
    core::array::from_fn(|i| F::new(t.wrapping_mul(2654435761).wrapping_add(i as u32)))
}
fn bits_of(index: u64) -> Vec<bool> {
    (0..DEPTH).map(|l| (index >> l) & 1 == 1).collect()
}

struct Fixture {
    air: rt::RegistryTransition24Air,
    trace: RowMajorMatrix<F>,
    pis: Vec<F>,
    index: u64,
}
fn fixture() -> Fixture {
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    for k in 0..6u32 {
        reg.register(&cw(10 + k), &cw(1)).unwrap();
    }
    let a = cw(13);
    let ia = reg.index_of(&a).unwrap();
    reg.credit(&a, 100_000).unwrap();
    let leaf_old = leaf_hash(&c, &reg.leaves[&ia]);
    let path = reg.path(&c, ia);
    let bits = bits_of(ia);
    reg.credit(&a, 50_000).unwrap();
    let leaf_new = leaf_hash(&c, &reg.leaves[&ia]);
    let (o, n) = rt::roots(&c, &leaf_old, &leaf_new, &path, &bits);
    let pis = rt::public_inputs(&leaf_old, &leaf_new, &o, &n, &bits);
    assert_eq!(pis[rt::PI_INDEX], F::from_canonical_u64(ia), "public_inputs exposes the path index");
    let trace = rt::build_trace(&c, &leaf_old, &leaf_new, &path, &bits);
    Fixture { air: rt::RegistryTransition24Air { c }, trace, pis, index: ia }
}
fn rejects(f: &Fixture, trace: &RowMajorMatrix<F>, pis: &Vec<F>) -> bool {
    constraint_rejects(&f.air, trace, pis)
}
fn cell(t: &mut RowMajorMatrix<F>, r: usize, col: usize) -> &mut F {
    &mut t.values[r * rt::WIDTH + col]
}
fn get(t: &RowMajorMatrix<F>, r: usize, col: usize) -> F {
    t.values[r * rt::WIDTH + col]
}
fn rechain_idx(t: &mut RowMajorMatrix<F>) -> F {
    let h = t.height();
    for r in 0..h - 1 {
        let v = get(t, r, IDX) + get(t, r, ABP) * get(t, r, POW);
        *cell(t, r + 1, IDX) = v;
    }
    get(t, h - 1, IDX) + get(t, h - 1, ABP) * get(t, h - 1, POW)
}

#[test]
fn honest_index_pi_proves_and_evaluates() {
    let f = fixture();
    assert!(f.index >= 4, "fixture index has a set bit above level 0");
    assert!(!rejects(&f, &f.trace, &f.pis), "honest trace satisfies every constraint");
    let cfg = make_config();
    let p = prove(&cfg, &f.air, f.trace.clone(), &f.pis);
    assert!(verify(&cfg, &f.air, &p, &f.pis).is_ok(), "honest transition with its index PI verifies");
}

#[test]
fn t1_forged_index_pi_on_valid_path_is_rejected() {
    let f = fixture();
    let mut bad = f.pis.clone();
    bad[rt::PI_INDEX] = F::from_canonical_u64(f.index + 1);
    assert!(rejects(&f, &f.trace, &bad), "index + 1 on a valid path must be rejected");
    let mut bad2 = f.pis.clone();
    bad2[rt::PI_INDEX] = F::from_canonical_u64(f.index ^ (1 << 3));
    assert!(rejects(&f, &f.trace, &bad2), "index with bit 3 flipped on a valid path must be rejected");
    let mut bad3 = f.pis.clone();
    bad3[rt::PI_INDEX] = F::zero();
    assert!(rejects(&f, &f.trace, &bad3), "index 0 on a valid non-zero path must be rejected");
}

#[test]
fn t2_idx_first_row_offset_is_rejected() {
    let f = fixture();
    let delta = F::from_canonical_u32(5);
    let mut t = f.trace.clone();
    for r in 0..t.height() {
        *cell(&mut t, r, IDX) += delta;
    }
    let exit = rechain_idx(&mut t);
    assert_eq!(exit, F::from_canonical_u64(f.index) + delta, "the offset chain exits at index + δ");
    let mut pis = f.pis.clone();
    pis[rt::PI_INDEX] = exit;
    assert!(rejects(&f, &t, &pis), "an IDX chain starting at δ must be rejected (first-row IDX pin)");
}

#[test]
fn t3_pow_first_row_doubled_is_rejected() {
    let f = fixture();
    let mut t = f.trace.clone();
    for r in 0..t.height() {
        *cell(&mut t, r, POW) = get(&t, r, POW) * F::from_canonical_u32(2);
    }
    let exit = rechain_idx(&mut t);
    assert_eq!(exit, F::from_canonical_u64(2 * f.index), "doubled powers exit at 2·index");
    let mut pis = f.pis.clone();
    pis[rt::PI_INDEX] = exit;
    assert!(rejects(&f, &t, &pis), "a POW chain starting at 2 must be rejected (first-row POW pin)");
}

#[test]
fn t4_padding_row_bit_reaching_the_index_is_rejected() {
    let f = fixture();
    let mut t = f.trace.clone();
    let pad = DEPTH;
    assert_eq!(get(&t, pad, ACTIVE), F::zero(), "row DEPTH is a padding row");
    assert_eq!(get(&t, pad, BIT), F::zero(), "the padding row's BIT is 0 as built (path-ordering rows stay honest)");
    *cell(&mut t, pad, ABP) = F::one();
    let exit = rechain_idx(&mut t);
    assert_eq!(exit, F::from_canonical_u64(f.index + (1u64 << DEPTH)), "the fake bit adds 2^DEPTH");
    let mut pis = f.pis.clone();
    pis[rt::PI_INDEX] = exit;
    assert!(rejects(&f, &t, &pis), "a padding-row bit reaching the index must be rejected (ABP product)");
}

#[test]
fn t5_idx_recurrence_break_is_rejected() {
    let f = fixture();
    let mut t = f.trace.clone();
    let r = 10usize;
    assert_eq!(get(&t, r, ACTIVE), F::one(), "row 10 is active");
    let exit_honest = rechain_idx(&mut t);
    assert_eq!(exit_honest, F::from_canonical_u64(f.index));
    for row in r + 1..t.height() {
        *cell(&mut t, row, IDX) += F::from_canonical_u32(7);
    }
    let mut pis = f.pis.clone();
    pis[rt::PI_INDEX] = F::from_canonical_u64(f.index + 7);
    assert!(rejects(&f, &t, &pis), "an IDX jump at an interior row must be rejected (IDX recurrence)");
}

#[test]
fn t6_pow_recurrence_break_is_rejected() {
    let f = fixture();
    let mut t = f.trace.clone();
    let r = 1usize;
    assert_eq!(get(&t, r, ACTIVE), F::one(), "row 1 is active");
    for row in r + 1..t.height() {
        *cell(&mut t, row, POW) = get(&t, row, POW) * F::from_canonical_u32(2).inverse();
    }
    assert_eq!(get(&t, r + 1, POW), get(&t, r, POW), "POW held at row 1 → 2");
    let exit = rechain_idx(&mut t);
    assert_eq!(exit, F::from_canonical_u64(f.index / 2), "the halved powers exit at index / 2");
    let mut pis = f.pis.clone();
    pis[rt::PI_INDEX] = exit;
    assert!(rejects(&f, &t, &pis), "a POW chain that stops doubling must be rejected (POW recurrence)");
}
