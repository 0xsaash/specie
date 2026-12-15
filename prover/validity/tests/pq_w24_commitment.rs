//! Width-24 commitment: the native `commitment_of_12` structure and the in-circuit
//! `Commitment24Air`, which must agree with it (a valid commitment verifies, a wrong one is
//! unprovable). Also checks that an amount above A_MAX panics instead of silently truncating.
//! Run with `--release` (debug check_constraints panics on the negative).

use p3_field::AbstractField;
use p3_uni_stark::{prove, verify};
use specie_prover::air::commitment24::{build_trace, Commitment24Air};
use specie_prover::config::make_config;
use specie_prover::hash::{amount_word_12, commitment_of_12};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, N2, ZERO12};

fn word12(seed: u32) -> Word12 {
    core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32) | 1))
}

#[test]
fn w24_commitment_native_structure() {
    let c = Consts24::frozen();
    let (amount, owner, salt) = (1_234_567u64, word12(7), word12(99));

    let inner = hash_two_n12(&c, &amount_word_12(amount), &owner);
    let expected = hash_two_n12(&c, &inner, &salt);
    let got = commitment_of_12(&c, amount, &owner, &salt);
    assert_eq!(got, expected, "commitment_of_12 must be the two-level hash_two_n12 fold");
    assert_ne!(got, ZERO12);

    assert_ne!(commitment_of_12(&c, amount + 1, &owner, &salt), got, "amount binds");
    assert_ne!(commitment_of_12(&c, amount, &word12(8), &salt), got, "owner binds");
    assert_ne!(commitment_of_12(&c, amount, &owner, &word12(100)), got, "salt binds");
}

#[test]
fn w24_commitment_air_matches_native() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let air = Commitment24Air { c: c.clone() };
    let (amount, owner, salt) = (98_765u64, word12(3), word12(5));
    let cc = commitment_of_12(&c, amount, &owner, &salt);

    let aw = amount_word_12(amount);
    let mut pis: Vec<F> = vec![aw[0], aw[1]];
    pis.extend_from_slice(&owner);
    pis.extend_from_slice(&salt);
    pis.extend_from_slice(&cc);

    let proof = prove(&cfg, &air, build_trace(&c, amount, &owner, &salt, 2), &pis);
    assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "valid width-24 commitment must verify");

    let mut bad = pis.clone();
    bad[2 + 2 * N2] += F::one();
    let p2 = prove(&cfg, &air, build_trace(&c, amount, &owner, &salt, 2), &bad);
    assert!(verify(&cfg, &air, &p2, &bad).is_err(), "wrong width-24 C must be unprovable");
}

#[test]
#[should_panic(expected = "amount exceeds A_MAX")]
fn amount_word_12_over_a_max_panics_not_truncates() {
    let _ = amount_word_12((1u64 << 32) + 5);
}
