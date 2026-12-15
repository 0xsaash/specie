//! Width-24 Poseidon2 anchors. The consensus permutation is the exact Plonky3 KoalaBear width-24
//! Poseidon2 instance: the internal layer is upstream's optimized diffusion matrix expressed in
//! canonical field arithmetic, out[i] = sumCoeff*sum(state) + diag[i]*state[i] with
//! sumCoeff = (2^32)^-1 mod p.
//! Three independent anchors hold it: upstream's own test_poseidon2_width_24_random vector, a
//! direct differential against the vendored DiffusionMatrixKoalaBear permutation, and a frozen
//! self-KAT that the normative profile artifact re-derives.

use p3_field::{AbstractField, PrimeField32};
use p3_uni_stark::{prove, verify};
use specie_prover::air::poseidon24::{build_trace, Poseidon24Air};
use specie_prover::config::make_config;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{
    hash_two_n12, internal_diag_u32, pend, perm_block, Consts24, HF2, INTERNAL_SUM_COEFF24, N2, PR2,
    W2, ZERO12,
};

#[rustfmt::skip]
const UPSTREAM_KAT_IN: [u32; W2] = [
    886409618, 1327899896, 1902407911, 591953491, 648428576, 1844789031, 1198336108, 355597330,
    1799586834, 59617783, 790334801, 1968791836, 559272107, 31054313, 1042221543, 474748436,
    135686258, 263665994, 1962340735, 1741539604, 2026927696, 449439011, 1131357108, 50869465,
];
#[rustfmt::skip]
const UPSTREAM_KAT_OUT: [u32; W2] = [
    960059210, 1580868478, 1801196597, 904704071, 855821469, 1913275695, 1509383446, 1044214192,
    627721401, 905385372, 1577681198, 1162796264, 2082498994, 488108023, 909588461, 1160073886,
    1386956787, 10169827, 1492928499, 843558832, 580466197, 1008002900, 1086108283, 697296755,
];

fn perm24(c: &Consts24, input: &[F; W2]) -> [u32; W2] {
    let (blk, _) = perm_block(c, input);
    core::array::from_fn(|i| blk[pend(HF2 - 1, i)].as_canonical_u32())
}

#[test]
fn w24_reproduces_upstream_plonky3_kat() {
    let c = Consts24::frozen();
    let input: [F; W2] = core::array::from_fn(|i| F::from_canonical_u32(UPSTREAM_KAT_IN[i]));
    assert_eq!(
        perm24(&c, &input),
        UPSTREAM_KAT_OUT,
        "consensus width-24 perm must equal Plonky3's test_poseidon2_width_24_random vector"
    );
}

fn vendored_perm24(c: &Consts24, input: &[F; W2]) -> [u32; W2] {
    use p3_koala_bear::DiffusionMatrixKoalaBear;
    use p3_poseidon2::{Poseidon2, Poseidon2ExternalMatrixGeneral};
    use p3_symmetric::Permutation;

    let external: Vec<[F; W2]> = c.beg.iter().chain(c.end.iter()).copied().collect();
    let internal: Vec<F> = c.part.to_vec();
    let p2: Poseidon2<F, Poseidon2ExternalMatrixGeneral, DiffusionMatrixKoalaBear, W2, 3> =
        Poseidon2::new(
            2 * HF2,
            external,
            Poseidon2ExternalMatrixGeneral,
            PR2,
            internal,
            DiffusionMatrixKoalaBear::default(),
        );
    let mut state = *input;
    p2.permute_mut(&mut state);
    core::array::from_fn(|i| state[i].as_canonical_u32())
}

#[test]
fn w24_matches_vendored_plonky3_permutation() {
    let c = Consts24::frozen();
    for seed in 0..8u32 {
        let input: [F; W2] =
            core::array::from_fn(|i| F::new(seed.wrapping_mul(2_654_435_761).wrapping_add(i as u32 * 97 + 1)));
        assert_eq!(
            perm24(&c, &input),
            vendored_perm24(&c, &input),
            "consensus perm must equal the vendored DiffusionMatrixKoalaBear permutation (seed {seed})"
        );
    }
}

#[test]
fn w24_sum_coefficient_is_load_bearing() {
    let c = Consts24::frozen();
    let diag = internal_diag_u32();

    let replay = |sum_coeff: u32, input: &[F; W2]| -> [u32; W2] {
        let int_ll = |state: &mut [F; W2]| {
            let full: F = state.iter().copied().fold(F::zero(), |a, x| a + x);
            let scaled = full * F::from_canonical_u32(sum_coeff);
            for i in 0..W2 {
                state[i] = scaled + state[i] * F::from_canonical_u32(diag[i]);
            }
        };
        let mut state = *input;
        specie_prover::poseidon2_w24::external_linear_layer(&mut state);
        for k in 0..HF2 {
            for i in 0..W2 {
                state[i] = (state[i] + c.beg[k][i]).cube();
            }
            specie_prover::poseidon2_w24::external_linear_layer(&mut state);
        }
        for k in 0..PR2 {
            state[0] = (state[0] + c.part[k]).cube();
            int_ll(&mut state);
        }
        for k in 0..HF2 {
            for i in 0..W2 {
                state[i] = (state[i] + c.end[k][i]).cube();
            }
            specie_prover::poseidon2_w24::external_linear_layer(&mut state);
        }
        core::array::from_fn(|i| state[i].as_canonical_u32())
    };

    let input: [F; W2] = core::array::from_fn(|i| F::from_canonical_u32(UPSTREAM_KAT_IN[i]));

    assert_eq!(replay(INTERNAL_SUM_COEFF24, &input), UPSTREAM_KAT_OUT, "replay harness is wrong");

    for bad in [1u32, 0, INTERNAL_SUM_COEFF24 + 1] {
        assert_ne!(
            replay(bad, &input),
            UPSTREAM_KAT_OUT,
            "sum coefficient {bad} must NOT reproduce the vendored permutation"
        );
    }
}

#[test]
fn w24_perm_block_kat() {
    let c = Consts24::frozen();
    let input: [F; W2] = core::array::from_fn(|i| F::new((i as u32) + 1));
    let out = perm24(&c, &input);

    #[rustfmt::skip]
    const KAT: [u32; W2] = [
        885130441, 546922218, 1175240730, 1935622314, 1062309103, 185816384, 719873187, 360430024,
        2080913049, 17724782, 1535732120, 1956337935, 1819756093, 1719114152, 1782133436, 608942235,
        2077051336, 167663238, 1666477095, 1448920445, 2005354615, 294307515, 1788079828, 94376649,
    ];
    assert_eq!(out, KAT, "frozen width-24 perm_block KAT drifted");
}

#[test]
#[ignore]
fn dump_w24_cpp_goldens() {
    use specie_prover::hash::commitment_of_12;
    let c = Consts24::frozen();
    let a: [F; N2] = core::array::from_fn(|i| F::new((i as u32) + 1));
    let b: [F; N2] = core::array::from_fn(|i| F::new((i as u32) + 13));
    let ht = hash_two_n12(&c, &a, &b);
    let owner: [F; N2] = core::array::from_fn(|i| F::new((i as u32) + 1));
    let salt: [F; N2] = core::array::from_fn(|i| F::new((i as u32) + 13));
    let cm = commitment_of_12(&c, 1_234_567, &owner, &salt);
    let p = |w: &[F; N2]| w.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>();
    println!("HT12 {:?}", p(&ht));
    println!("CM12 {:?}", p(&cm));
}

#[test]
fn w24_hash_two_n12_is_one_pass() {
    let c = Consts24::frozen();
    let a: [F; N2] = core::array::from_fn(|i| F::new((i as u32) * 11 + 1));
    let b: [F; N2] = core::array::from_fn(|i| F::new((i as u32) * 13 + 7));
    let h1 = hash_two_n12(&c, &a, &b);
    assert_eq!(h1, hash_two_n12(&c, &a, &b), "hash_two_n12 must be deterministic");
    assert_ne!(h1, ZERO12, "digest must be non-trivial");

    let mut input = [F::zero(); W2];
    input[..N2].copy_from_slice(&a);
    input[N2..].copy_from_slice(&b);
    let (_, out) = perm_block(&c, &input);
    assert_eq!(h1, out, "hash_two_n12 must equal perm_block([a‖b]).digest");
}

#[test]
fn w24_emit_perm_matches_native() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let air = Poseidon24Air { c: c.clone() };

    let input: [F; W2] = core::array::from_fn(|i| F::new((i as u32) * 17 + 5));
    let (_, digest) = perm_block(&c, &input);

    let mut pis: Vec<F> = input.to_vec();
    pis.extend_from_slice(&digest);
    let proof = prove(&cfg, &air, build_trace(&c, &input, 2), &pis);
    assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "valid width-24 perm must verify");

    let mut bad = pis.clone();
    bad[W2] += F::one();
    let p2 = prove(&cfg, &air, build_trace(&c, &input, 2), &bad);
    assert!(verify(&cfg, &air, &p2, &bad).is_err(), "wrong width-24 digest must be unprovable");
}
