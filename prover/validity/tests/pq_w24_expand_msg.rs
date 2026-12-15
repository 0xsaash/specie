//! Checks the in-circuit seed-to-message expansion gadget (ExpandMsg24Air).
//! The AIR must reproduce digest_w24::expand_seed_to_message, which ties a reconstructed digest seed
//! to the expanded message the signatures sign. The test proves and verifies an honest expansion,
//! then shows that a wrong message word or a wrong seed cannot be proven (the low-16-bit lane split
//! binds the message). Run with --release.

use p3_field::AbstractField;
use p3_uni_stark::{prove, verify};
use specie_prover::air::expand_msg24::{build_trace, public_inputs, ExpandMsg24Air, PI_LEN};
use specie_prover::config::make_config;
use specie_prover::digest_w24::{expand_seed_to_message, MSG_WORDS};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2};

fn seedw(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s.wrapping_mul(2654435761).wrapping_add(i as u32) & 0x7FFF_FFFF | 1))
}

#[test]
fn expand_msg_air_matches_native() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let air = ExpandMsg24Air { c: c.clone() };
    let seed = seedw(42);

    let pis = public_inputs(&c, &seed);
    assert_eq!(pis.len(), PI_LEN);
    assert_eq!(&pis[N2..N2 + MSG_WORDS], &expand_seed_to_message(&c, &seed)[..], "message == native expand");

    let proof = prove(&cfg, &air, build_trace(&c, &seed, 2), &pis);
    assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "valid expansion verifies");

    assert_ne!(expand_seed_to_message(&c, &seedw(43)), expand_seed_to_message(&c, &seed), "seed binds message");

    let mut bad = pis.clone();
    bad[N2] += F::one();
    let p = prove(&cfg, &air, build_trace(&c, &seed, 2), &bad);
    assert!(verify(&cfg, &air, &p, &bad).is_err(), "wrong message word 0 unprovable");

    let mut bad2 = pis.clone();
    bad2[N2 + 9] += F::one();
    let p2 = prove(&cfg, &air, build_trace(&c, &seed, 2), &bad2);
    assert!(verify(&cfg, &air, &p2, &bad2).is_err(), "wrong message word 9 unprovable");

    let mut bad3 = pis.clone();
    bad3[0] += F::one();
    let p3 = prove(&cfg, &air, build_trace(&c, &seed, 2), &bad3);
    assert!(verify(&cfg, &air, &p3, &bad3).is_err(), "wrong seed unprovable");
}
