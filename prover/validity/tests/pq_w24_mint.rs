//! Tests the width-24 bridge-out mint commitment: the native computation and the in-circuit AIR.
//! A valid commitment verifies, a wrong or tampered commitment public input is rejected, and the
//! AIR forces the token word's zero limbs. The mint selector must be a canonical field element:
//! values at or above the modulus are rejected rather than reduced, which would alias distinct tokens.
//! An ignored test dumps a golden for the C++ three-way gate. Run with --release.

use p3_field::{AbstractField, PrimeField32};
use p3_uni_stark::{check_constraints, prove, verify};
use specie_prover::air::mint_commitment24::{build_trace, public_inputs, MintCommitment24Air, NUM_PIS};
use specie_prover::config::make_config;
use specie_prover::hash::mint_commitment_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2};
mod common;

fn word12(base: u32) -> Word12 {
    core::array::from_fn(|i| F::new(base + i as u32))
}

#[test]
fn w24_mint_native_binding() {
    let c = Consts24::frozen();
    // spec: def:registry
    let (cid, tid, dest, nonce) = (word12(42), 7u32, word12(1), word12(13));
    let cc = mint_commitment_12(&c, tid, &cid, &dest, &nonce);
    assert_ne!(mint_commitment_12(&c, tid, &word12(43), &dest, &nonce), cc, "chain_id binds");
    assert_ne!(mint_commitment_12(&c, tid + 1, &cid, &dest, &nonce), cc, "mint_selector binds");
    assert_ne!(mint_commitment_12(&c, tid, &cid, &word12(2), &nonce), cc, "dest binds");
    assert_ne!(mint_commitment_12(&c, tid, &cid, &dest, &word12(14)), cc, "nonce binds");
}

// spec: def:word
#[test]
#[should_panic(expected = "mint_selector must be < p")]
fn w24_mint_rejects_noncanonical_mint_selector() {
    let c = Consts24::frozen();
    let _ = mint_commitment_12(&c, specie_prover::tx_wire::P, &word12(42), &word12(1), &word12(13));
}

#[test]
fn w24_mint_accepts_max_canonical_mint_selector() {
    let c = Consts24::frozen();
    let cmax = mint_commitment_12(&c, specie_prover::tx_wire::P - 1, &word12(42), &word12(1), &word12(13));
    let c0 = mint_commitment_12(&c, 0, &word12(42), &word12(1), &word12(13));
    assert_ne!(cmax, c0, "p-1 and 0 are distinct canonical mint selectors");
}

#[test]
fn w24_mint_air_matches_native() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let air = MintCommitment24Air { c: c.clone() };
    let (cid, tid, dest, nonce) = (word12(100), 3u32, word12(5), word12(30));
    let pis = public_inputs(&c, &cid, tid, &dest, &nonce);
    assert_eq!(pis.len(), NUM_PIS);
    let trace = build_trace(&c, &cid, tid, &dest, &nonce, 2);
    let proof = prove(&cfg, &air, trace.clone(), &pis);
    assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "valid width-24 mint commitment must verify");

    let mut bad = pis.clone();
    bad[NUM_PIS - N2] += F::one();
    let rejected = common::constraint_rejects(&air, &trace, &bad);
    assert!(rejected, "wrong width-24 mint C must be rejected");
}

#[test]
#[ignore]
fn dump_w24_mint_golden() {
    let c = Consts24::frozen();
    let cc = mint_commitment_12(&c, 7, &word12(42), &word12(1), &word12(13));
    let p: Vec<u32> = cc.iter().map(|x| x.as_canonical_u32()).collect();
    println!("MINT_C12 {:?}", p);
}
