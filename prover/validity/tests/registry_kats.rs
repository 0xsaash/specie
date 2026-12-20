//! Bridge-registry conformance KATs (spec def:registry, rule:bridgeregister). Rust-side drift guard:
//! the committed `conformance/registry_kats.json` must equal a fresh regeneration from the width-24
//! registry oracle (`registry_w24`) and the DOM_CHAIN_ID fold (`bridge_register::chain_id_12`).
//! The same file is checked by `state-trees/check_registry_kats.cpp` (`make check-registry-kats`), so
//! both reference implementations reproduce the KAT. Run with `cargo test --release`.
use std::fs;

use specie_prover::bridge_register::chain_id_kat_json_12;
use specie_prover::poseidon2_w24::Consts24;
use specie_prover::registry_w24::kat_json;

#[test]
fn registry_kats_match_reference() {
    let c = Consts24::frozen();
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../conformance/registry_kats.json");
    let on_disk = fs::read_to_string(path).expect("read registry_kats.json");
    assert_eq!(
        on_disk,
        kat_json(&c, &export_spec_version(), &chain_id_kat_json_12(&c)),
        "registry_kats.json drift — regenerate via gen_conformance"
    );
}

#[test]
fn bridge_lock_kats_match_reference() {
    use specie_prover::poseidon2_w24::{hexw, F, ZERO12};
    use specie_prover::registry_w24::{Registry, RegistryError};
    use specie_prover::state_machine::MIN_LOCK_AMOUNT;

    let kat: serde_json::Value = serde_json::from_str(include_str!(
        "../../../conformance/bridge_lock_kats.json"
    )).unwrap();
    let word = |v: &serde_json::Value| serde_json::from_value::<[u32; 12]>(v.clone()).unwrap().map(F::new);
    let cid = word(&kat["registered"]["chain_id"]);
    let reserved = word(&kat["reserved"]["chain_id"]);
    let amount = kat["amount"].as_u64().unwrap();
    let c = Consts24::frozen();
    let mut r = Registry::seeded();
    assert_eq!(reserved, ZERO12);
    assert_eq!(amount, MIN_LOCK_AMOUNT);
    assert_eq!(r.register(&cid, &word(&kat["anchor_genesis"])).unwrap(), kat["registered"]["slot"].as_u64().unwrap());
    assert_eq!(hexw(&r.root(&c)), kat["pre_root"].as_str().unwrap());
    assert_eq!(r.credit(&reserved, amount), Err(RegistryError::NotRegistered));
    assert_eq!(hexw(&r.root(&c)), kat["reserved"]["post_root"].as_str().unwrap());
    r.credit(&cid, amount).unwrap();
    assert_eq!(hexw(&r.root(&c)), kat["registered"]["post_root"].as_str().unwrap());
}

fn export_spec_version() -> String {
    let p = concat!(env!("CARGO_MANIFEST_DIR"), "/../../conformance/VERSION");
    let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(p).unwrap()).unwrap();
    v["spec_version"].as_str().unwrap().to_string()
}
