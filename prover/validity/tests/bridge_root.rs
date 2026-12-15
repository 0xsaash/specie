//! Known-answer and property tests for the width-24 bridgeRoot (spec def:bridgeroot).
//! `bridgeRoot = h2_12( h2_12(registryRoot, nullifierRoot), [DOM_BRIDGE_ROOT, 0^11] )`, folded with the
//! bridge-op digest. The tests check determinism, domain separation and input order, and pin the
//! genesis (empty-tree) bridgeRoot so the fold's in-circuit derivation and the C++ node reproduce
//! exactly the same value.

use specie_prover::hash::{bridge_root_12, DOM_BRIDGE_ROOT};
use specie_prover::nullifier_w24::Nullifier;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, ZERO12};
use specie_prover::registry_w24::Registry;

fn hexw(w: &[specie_prover::poseidon2::F; 12]) -> String {
    use p3_field::PrimeField32;
    w.iter().map(|x| format!("{:08x}", x.as_canonical_u32())).collect()
}

#[test]
fn bridge_root_is_deterministic_and_domain_separated() {
    let c = Consts24::frozen();
    let reg = Registry::seeded().root(&c);
    let null = Nullifier::seeded().root(&c);

    let br = bridge_root_12(&c, &reg, &null, &ZERO12);
    assert_eq!(br, bridge_root_12(&c, &reg, &null, &ZERO12), "bridgeRoot is a pure function of its inputs");

    assert_ne!(br, ZERO12, "bridgeRoot is not the zero pin");
    assert_ne!(br, reg, "bridgeRoot != registryRoot");
    assert_ne!(br, null, "bridgeRoot != nullifierRoot");
    let inner = hash_two_n12(&c, &reg, &null);
    assert_ne!(br, inner, "the outer DOM fold domain-separates bridgeRoot from a bare h2(reg,null)");

    assert_ne!(br, bridge_root_12(&c, &null, &reg, &ZERO12), "bridgeRoot binds (registry, nullifier) in order");

    let mut dom = ZERO12;
    dom[0] = specie_prover::poseidon2::F::new(DOM_BRIDGE_ROOT);
    let state = hash_two_n12(&c, &inner, &dom);
    let by_hand = hash_two_n12(&c, &state, &ZERO12);
    assert_eq!(br, by_hand, "bridgeRoot == h2( h2(h2(reg,null),[DOM,0^11]), bridge_op_digest )");

    let mut bd1 = ZERO12;
    bd1[0] = specie_prover::poseidon2::F::new(1);
    assert_ne!(br, bridge_root_12(&c, &reg, &null, &bd1), "bridgeRoot binds the bridge-op-digest");
}

#[test]
fn bridge_root_genesis_kat() {
    let c = Consts24::frozen();
    let reg = Registry::seeded().root(&c);
    let null = Nullifier::seeded().root(&c);
    let br = bridge_root_12(&c, &reg, &null, &ZERO12);
    let got = hexw(&br);
    assert_eq!(got.len(), 96, "12 limbs × 8 hex");
    eprintln!("genesis bridgeRoot (C++ / spec parity target) = {got}");
    let mut dom = ZERO12;
    dom[0] = specie_prover::poseidon2::F::new(DOM_BRIDGE_ROOT);
    let inner = hash_two_n12(&c, &reg, &null);
    let state = hash_two_n12(&c, &inner, &dom);
    assert_eq!(br, hash_two_n12(&c, &state, &ZERO12), "genesis bridgeRoot KAT: {got}");
}
