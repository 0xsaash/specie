//! Tests the width-24 Merkle-membership AIR against the native root computation.
//! The native fold hashes leaf to root with one two-to-one compression per level; the AIR must agree.
//! A valid path verifies and a wrong root is unprovable. A further test flips each free path-direction
//! bit and shows the final fold-equals-root weld rejects it, since a wrong bit folds to another root.
//! An ignored test dumps a golden for the C++ three-way gate.
//! Run with --release; the negatives panic under debug constraint checking.

use p3_field::{AbstractField, PrimeField32};
use p3_uni_stark::{prove, verify};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::membership24::{build_trace, compute_root, Membership24Air};
use specie_prover::config::make_config;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2};

const DEPTH: usize = 8;

fn word12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() % (1 << 30)))
}

#[test]
fn w24_membership_air_matches_native() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let air = Membership24Air { c: c.clone() };
    let mut r = SmallRng::seed_from_u64(42);

    let leaf = word12(&mut r);
    let sibs: Vec<Word12> = (0..DEPTH).map(|_| word12(&mut r)).collect();
    let bits: Vec<bool> = (0..DEPTH).map(|_| r.random::<bool>()).collect();
    let root = compute_root(&c, &leaf, &sibs, &bits);

    let mut pis: Vec<F> = leaf.to_vec();
    pis.extend_from_slice(&root);

    let proof = prove(&cfg, &air, build_trace(&c, &leaf, &sibs, &bits), &pis);
    assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "valid width-24 membership must verify");

    let mut bad = pis.clone();
    bad[N2] += F::one();
    let p2 = prove(&cfg, &air, build_trace(&c, &leaf, &sibs, &bits), &bad);
    assert!(verify(&cfg, &air, &p2, &bad).is_err(), "wrong width-24 root must be unprovable");
}

#[test]
fn w24_membership_free_bit_cannot_hit_committed_root() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let air = Membership24Air { c: c.clone() };
    let mut r = SmallRng::seed_from_u64(0x0817);
    let leaf = word12(&mut r);
    let sibs: Vec<Word12> = (0..DEPTH).map(|_| word12(&mut r)).collect();
    let bits: Vec<bool> = (0..DEPTH).map(|_| r.random::<bool>()).collect();
    let root = compute_root(&c, &leaf, &sibs, &bits);
    let mut pis: Vec<F> = leaf.to_vec();
    pis.extend_from_slice(&root);

    let p = prove(&cfg, &air, build_trace(&c, &leaf, &sibs, &bits), &pis);
    assert!(verify(&cfg, &air, &p, &pis).is_ok(), "honest membership verifies");

    for k in 0..DEPTH {
        let mut wrong = bits.clone();
        wrong[k] = !wrong[k];
        assert_ne!(compute_root(&c, &leaf, &sibs, &wrong), root, "flipping path bit {k} folds to a different root");
        let pw = prove(&cfg, &air, build_trace(&c, &leaf, &sibs, &wrong), &pis);
        assert!(verify(&cfg, &air, &pw, &pis).is_err(),
            "a free/wrong BIT (self-consistent) cannot hit the committed root ⇒ UNPROVABLE (BIT weld-discharge, bit {k})");
    }
    eprintln!("BIT DETERMINACY DISCHARGE: a free path direction bit cannot hit the committed root ✓");
}

#[test]
#[ignore]
fn dump_w24_membership_golden() {
    let c = Consts24::frozen();
    let leaf: Word12 = core::array::from_fn(|i| F::new(i as u32 + 1));
    let sibs: Vec<Word12> =
        (0..4).map(|r| core::array::from_fn(|i| F::new((100 * r as u32) + i as u32 + 1))).collect();
    let bits = [false, true, true, false];
    let root = compute_root(&c, &leaf, &sibs, &bits);
    println!("MEMB_ROOT12 {:?}", root.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>());
}
