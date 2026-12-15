//! Tests the in-circuit width-24 WOTS+ public-key compression AIR.
//! The AIR proves `owner = compress_pk(ends, kp)` at N2=12: a Merkle-Damgard fold over the 133 chain
//! endpoints followed by a tweaked pk_tag row, matching the native keygen owner. A valid proof
//! verifies and a wrong owner public input is rejected. Uses preprocessed FOLD/TAG selectors over 256
//! rows. Run with `--release`.

use p3_field::AbstractField;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::wots_pk24::{build_trace, ends_digest, WotsPkAir, ROWS};
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::wots_w24::{keygen, KpSeed, CHAINS, KP};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

#[test]
fn w24_wots_pk_compress_verifies() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let air = WotsPkAir { c: c.clone() };
    let mut r = SmallRng::seed_from_u64(0x24_9C);
    let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let k = keygen(&c, sk, kp);

    let (trace, owner) = build_trace(&c, &k.ends, &kp);
    assert_eq!(owner, k.owner, "build_trace owner == native keygen owner");
    let ed = ends_digest(&c, &k.ends);

    let db = (ROWS as u32).trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let mut pis: Vec<F> = kp.to_vec();
    pis.extend_from_slice(&owner);
    pis.extend_from_slice(&k.ends[0]);
    pis.extend_from_slice(&ed);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "valid width-24 owner = compress_pk(ends, kp) must verify"
    );

    let mut bad = pis.clone();
    bad[KP] += F::one();
    let (t2, _) = build_trace(&c, &k.ends, &kp);
    let p2 = prove_with_preprocessed(&cfg, &air, t2, &bad, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &p2, &bad, Some(&vk)).is_err(),
        "wrong width-24 owner must be unprovable"
    );
}
