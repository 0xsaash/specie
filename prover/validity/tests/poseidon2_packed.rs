//! Checks that the SIMD-packed MMCS permutation equals the scalar Poseidon2 lane by lane.
//! Proofs committed with the packed hasher must verify against the scalar verifier, so any drift
//! between `permute16_packed` and `permute16` is a failure. The test runs only where the packing
//! is wider than scalar: aarch64 (NEON) and x86-64 with AVX2 or AVX-512.

#![cfg(any(target_arch = "aarch64", all(target_arch = "x86_64", target_feature = "avx2")))]

use p3_field::{AbstractField, Field, PackedField, PackedValue};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::poseidon2::{permute16, permute16_packed, F, W};

type P = <F as Field>::Packing;

#[test]
fn poseidon2_packed_matches_scalar() {
    let lanes = P::WIDTH;
    eprintln!("packed lanes {lanes}");
    let mut r = SmallRng::seed_from_u64(0xACED_1234);

    for _ in 0..64 {
        let states: Vec<[F; W]> = (0..lanes)
            .map(|_| core::array::from_fn(|_| F::new(r.random::<u32>())))
            .collect();

        let mut packed: [P; W] = core::array::from_fn(|i| P::from_fn(|lane| states[lane][i]));
        permute16_packed(&mut packed);

        for lane in 0..lanes {
            let mut scalar = states[lane];
            permute16(&mut scalar);
            for i in 0..W {
                assert_eq!(
                    packed[i].as_slice()[lane], scalar[i],
                    "packed lane {lane} pos {i} must equal scalar permute"
                );
            }
        }
    }
}
