//! Tests the width-24 nullifier leaf, the binding surface that enforces spend uniqueness.
//! The native nf_key_12 and leaf_hash_12 are checked to bind every input (nf, chain id, next index,
//! next value). The in-circuit NullifierLeaf24Air must agree with the native hash: a valid leaf
//! verifies and a wrong leaf is rejected. An ignored test prints golden values for the C++ cross-check.
//! Run with --release.

use p3_field::{AbstractField, PrimeField32};
use p3_uni_stark::{check_constraints, prove, verify};
use specie_prover::air::nullifier_leaf24::{build_trace, public_inputs, NullifierLeaf24Air, LEAF_OFF, NUM_PIS};
use specie_prover::config::make_config;
use specie_prover::nullifier_w24::{leaf_hash_12, nf_key_12};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2};
mod common;

/// Builds a 12-limb word with consecutive limb values starting at base.
fn word12(base: u32) -> Word12 {
    core::array::from_fn(|i| F::new(base + i as u32))
}

#[test]
fn w24_nullifier_native_binding() {
    let c = Consts24::frozen();
    let cid = word12(0xC0DE);
    let (nf, next_value, next_index) = (word12(1), word12(13), 7u32);
    let v = nf_key_12(&c, &cid, &nf);
    let leaf = leaf_hash_12(&c, &v, &next_value, next_index);
    assert_eq!(v, nf_key_12(&c, &cid, &nf), "nf_key_12 deterministic");
    assert_ne!(nf_key_12(&c, &cid, &word12(2)), v, "nf binds v");
    assert_ne!(nf_key_12(&c, &word12(0xBEEF), &nf), v, "chain_id binds v ");
    assert_ne!(leaf_hash_12(&c, &v, &next_value, next_index + 1), leaf, "next_index binds leaf");
    assert_ne!(leaf_hash_12(&c, &v, &word12(14), next_index), leaf, "next_value binds leaf");
}

#[test]
fn w24_nullifier_air_matches_native() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let air = NullifierLeaf24Air { c: c.clone() };
    let cid = word12(0xC0DE);
    let (nf, next_value, next_index) = (word12(3), word12(20), 11u32);

    let pis = public_inputs(&c, &cid, &nf, &next_value, next_index);
    assert_eq!(pis.len(), NUM_PIS);
    let trace = build_trace(&c, &cid, &nf, &next_value, next_index, 2);
    let proof = prove(&cfg, &air, trace.clone(), &pis);
    assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "valid width-24 nullifier leaf must verify");

    let mut bad = pis.clone();
    bad[LEAF_OFF] += F::one();
    let rejected = common::constraint_rejects(&air, &trace, &bad);
    assert!(rejected, "wrong width-24 nullifier leaf must be rejected");
}

#[test]
#[ignore]
fn dump_w24_nullifier_golden() {
    let c = Consts24::frozen();
    let (nf, next_value, next_index) = (word12(1), word12(13), 7u32);
    let v = nf_key_12(&c, &word12(0xC0DE), &nf);
    let leaf = leaf_hash_12(&c, &v, &next_value, next_index);
    let p = |w: &Word12| w.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>();
    println!("NF_V12 {:?}", p(&v));
    println!("NF_LEAF12 {:?}", p(&leaf));
}
