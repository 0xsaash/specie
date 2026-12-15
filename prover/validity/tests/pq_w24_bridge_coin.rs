//! Tests the width-24 coin created by a bridge release (bridge-in).
//! The native function bridge_released_coin_12 binds the net amount, destination and nullifier.
//! The in-circuit BridgeReleaseCoin24Air must agree with it: a valid coin verifies and a wrong coin
//! is unprovable. An ignored test prints a golden value for cross-checking the C++ implementation.
//! Run in release mode.

use p3_field::{AbstractField, PrimeField32};
use p3_uni_stark::{prove, verify};
use specie_prover::air::bridge_release_coin24::{build_trace, public_inputs, BridgeReleaseCoin24Air, NUM_PIS};
use specie_prover::config::make_config;
use specie_prover::hash::bridge_released_coin_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2};

fn word12(base: u32) -> Word12 {
    core::array::from_fn(|i| F::new(base + i as u32))
}

#[test]
fn w24_bridge_coin_native_binding() {
    let c = Consts24::frozen();
    let (net, dest, nf) = (1_000_000u64, word12(1), word12(13));
    let coin = bridge_released_coin_12(&c, net, &dest, &nf);
    assert_eq!(coin, bridge_released_coin_12(&c, net, &dest, &nf), "deterministic");
    assert_ne!(bridge_released_coin_12(&c, net + 1, &dest, &nf), coin, "net binds");
    assert_ne!(bridge_released_coin_12(&c, net, &word12(2), &nf), coin, "dest binds");
    assert_ne!(bridge_released_coin_12(&c, net, &dest, &word12(14)), coin, "nf binds");
}

#[test]
fn w24_bridge_coin_air_matches_native() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let air = BridgeReleaseCoin24Air { c: c.clone() };
    let (net, dest, nf) = (777_777u64, word12(5), word12(30));
    let (trace, coin) = build_trace(&c, net, &dest, &nf, 2);
    assert_eq!(coin, bridge_released_coin_12(&c, net, &dest, &nf), "trace coin == native");

    let pis = public_inputs(net, &dest, &nf, &coin);
    assert_eq!(pis.len(), NUM_PIS);
    let proof = prove(&cfg, &air, trace, &pis);
    assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "valid width-24 released coin must verify");

    let mut bad = pis.clone();
    bad[3 * N2] += F::one();
    let (t2, _) = build_trace(&c, net, &dest, &nf, 2);
    let p2 = prove(&cfg, &air, t2, &bad);
    assert!(verify(&cfg, &air, &p2, &bad).is_err(), "wrong width-24 released coin must be unprovable");
}

#[test]
#[ignore]
fn dump_w24_bridge_coin_golden() {
    let c = Consts24::frozen();
    let (net, dest, nf) = (1_000_000u64, word12(1), word12(13));
    let coin = bridge_released_coin_12(&c, net, &dest, &nf);
    let p: Vec<u32> = coin.iter().map(|x| x.as_canonical_u32()).collect();
    println!("BRIDGE_COIN12 {:?}", p);
}
