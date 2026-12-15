//! Tests for the width-24 WOTS+ signature surface (post-quantum digest widening to 12 words).
//! Checks native keygen, sign and verify at N2=12, that wrong digits or a wrong owner are rejected,
//! that keygen is deterministic, and a frozen known-answer test (KAT) of the owner computed from
//! deterministic keys. The KAT catches drift and is mirrored by the C++ golden vector.
//! Run with `--release`.

use p3_field::PrimeField32;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::wots_w24::{keygen, sign, verify, KpSeed, CHAINS, KP, L};

/// Deterministic secret chain starts and key-pair seed, so the owner is a reproducible KAT.
fn det_keys() -> ([Word12; CHAINS], KpSeed) {
    let sk: [Word12; CHAINS] = core::array::from_fn(|i| core::array::from_fn(|j| F::new((i as u32) * 13 + (j as u32) + 1)));
    let kp: KpSeed = core::array::from_fn(|k| F::new((k as u32) * 7 + 3));
    (sk, kp)
}

#[test]
fn w24_wots_sign_verify_and_tamper() {
    let c = Consts24::frozen();
    let (sk, kp) = det_keys();
    let k = keygen(&c, sk, kp);
    assert_eq!(keygen(&c, sk, kp).owner, k.owner, "keygen deterministic");

    let digits: [u32; CHAINS] = core::array::from_fn(|i| (i as u32) % (L as u32 + 1));
    let sig = sign(&c, &k, &digits);
    assert!(verify(&c, &k.owner, &sig, &digits), "valid width-24 WOTS sig verifies");

    let mut bad = digits;
    bad[0] = (bad[0] + 1) % (L as u32 + 1);
    assert!(!verify(&c, &k.owner, &sig, &bad), "wrong digits must reject");

    let other: Word12 = core::array::from_fn(|j| F::new((j as u32) + 999));
    assert!(!verify(&c, &other, &sig, &digits), "wrong owner must reject");
}

/// Prints the owner words for the frozen KAT and the C++ golden; never transcribe by hand.
#[test]
#[ignore]
fn dump_w24_wots_owner() {
    let c = Consts24::frozen();
    let (sk, kp) = det_keys();
    let owner = keygen(&c, sk, kp).owner;
    let v: Vec<u32> = owner.iter().map(|x| x.as_canonical_u32()).collect();
    println!("WOTS_OWNER12 {v:?}");
}

#[test]
fn w24_wots_owner_kat() {
    let c = Consts24::frozen();
    let (sk, kp) = det_keys();
    let owner = keygen(&c, sk, kp).owner;
    let got: [u32; 12] = core::array::from_fn(|i| owner[i].as_canonical_u32());
    #[rustfmt::skip]
    const KAT: [u32; 12] = [
        1751380524,1111214239,286619999,1270668057,2027150322,1100295174,1495109337,1678343268,
        594406982,1768973762,1648184415,523344889,
    ];
    assert_eq!(got, KAT, "frozen width-24 WOTS owner (compress_pk) drifted");
    let _ = KP;
}
