//! Differential and soundness gate for the in-circuit 12-limb comparison (`air::word_cmp24`), the
//! primitive behind the non-membership ordering weld.
//! Checks that the in-circuit `lt` matches the native comparison over random and boundary inputs,
//! that a flipped `lt` public input is unprovable, and that a non-canonical bit decomposition
//! (`x + p`, which reconstructs to the same field element) is rejected by the canonical check.
//! Run with `--release`.

use p3_field::{AbstractField, PrimeField32};
use p3_uni_stark::{prove, verify};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::word_cmp24 as wc;
use specie_prover::config::make_config;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Word12, N2};

const P: u32 = 0x7f00_0001;

fn lt_native(a: &Word12, b: &Word12) -> bool {
    for i in (0..N2).rev() {
        let (x, y) = (a[i].as_canonical_u32(), b[i].as_canonical_u32());
        if x != y {
            return x < y;
        }
    }
    false
}

fn w(limbs: [u32; N2]) -> Word12 {
    core::array::from_fn(|i| F::from_canonical_u32(limbs[i] % P))
}

/// Proves the comparison of (a, b) with the claimed `lt`; returns whether it verifies.
fn cmp_verifies(a: &Word12, b: &Word12, claimed_lt: bool) -> bool {
    let cfg = make_config();
    let air = wc::WordCmp24Air;
    let pis = wc::public_inputs(a, b, claimed_lt);
    let trace = wc::build_trace(a, b, 2);
    let p = prove(&cfg, &air, trace, &pis);
    verify(&cfg, &air, &p, &pis).is_ok()
}

#[test]
fn word_cmp_matches_native_and_rejects_flips() {
    let mut r = SmallRng::seed_from_u64(0xC_012_4);
    for _ in 0..40 {
        let a: Word12 = core::array::from_fn(|_| F::new(r.random::<u32>()));
        let b: Word12 = core::array::from_fn(|_| F::new(r.random::<u32>()));
        let lt = lt_native(&a, &b);
        assert!(cmp_verifies(&a, &b, lt), "honest lt must verify");
        assert!(!cmp_verifies(&a, &b, !lt), "flipped lt must be unprovable");
    }

    let cases: &[([u32; N2], [u32; N2])] = &[
        ([5; N2], [5; N2]),
        ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
        ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]),
        ([0x7f00_0000; N2], [0x7f00_0000; N2]),
        ([0x7f00_0000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0x00ff_ffff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
        ([(1 << 24) - 2; N2], [(1 << 24) - 1; N2]),
    ];
    for (al, bl) in cases {
        let (a, b) = (w(*al), w(*bl));
        let lt = lt_native(&a, &b);
        assert!(cmp_verifies(&a, &b, lt), "boundary honest lt must verify: {al:?} vs {bl:?}");
        assert!(!cmp_verifies(&a, &b, !lt), "boundary flipped lt must be unprovable: {al:?} vs {bl:?}");
    }
}

#[test]
fn word_cmp_rejects_noncanonical_bits() {
    let cfg = make_config();
    let air = wc::WordCmp24Air;
    let x: u32 = 12345;
    let a: Word12 = core::array::from_fn(|i| if i == 0 { F::from_canonical_u32(x) } else { F::zero() });
    let b: Word12 = a;
    let pis = wc::public_inputs(&a, &b, false);

    assert!(cmp_verifies(&a, &b, false), "honest equal case verifies");

    let mut trace = wc::build_trace(&a, &b, 2);
    let xp = (x as u64 + P as u64) as u32;
    for row in 0..2 {
        for j in 0..wc::LB {
            trace.values[row * wc::WIDTH + j] = F::from_bool((xp >> j) & 1 == 1);
        }
    }
    let p = prove(&cfg, &air, trace, &pis);
    assert!(
        verify(&cfg, &air, &p, &pis).is_err(),
        "non-canonical (x+p) bit decomposition must be UNPROVABLE (canonical check)"
    );
}
