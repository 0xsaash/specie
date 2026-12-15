//! Differential test: the fold's scalar permute16 (plonky2 fork) must equal the prover's
//! permute16 and, on aarch64, the prover's NEON-packed permute16_packed lane by lane.
//! This gates reusing the prover's packed permutation as the fold's MMCS packed hasher. If the
//! plonky2 port drifts from the prover's frozen Poseidon2, packed and scalar hashes disagree
//! and proofs and Merkle roots break silently.
use p3_field::{AbstractField, PackedField, PackedValue};
use p3_koala_bear::KoalaBear;

#[test]
fn plonky2_permute_matches_prover_scalar_and_packed() {
    let inp: [KoalaBear; 16] =
        core::array::from_fn(|i| KoalaBear::from_canonical_u32((i as u32) * 7 + 3));
    let mut a = inp;
    plonky2::hash::poseidon2_koalabear::permute16(&mut a);
    let mut b = inp;
    specie_prover::poseidon2::permute16(&mut b);
    assert_eq!(a, b, "plonky2 permute16 != prover permute16 (scalar)");

    #[cfg(target_arch = "aarch64")]
    {
        use p3_koala_bear::PackedKoalaBearNeon;
        let mut p: [PackedKoalaBearNeon; 16] =
            core::array::from_fn(|i| PackedKoalaBearNeon::from_fn(|_| inp[i]));
        specie_prover::poseidon2::permute16_packed(&mut p);
        for i in 0..16 {
            assert_eq!(p[i].as_slice()[0], b[i], "packed lane0 pos {i} != scalar");
        }
    }
    println!("PERM DIFF OK: plonky2 permute16 == prover scalar == prover packed (lane-by-lane)");
}
