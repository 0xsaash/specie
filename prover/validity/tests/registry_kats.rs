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

fn export_spec_version() -> String {
    let p = concat!(env!("CARGO_MANIFEST_DIR"), "/../../conformance/VERSION");
    let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(p).unwrap()).unwrap();
    v["spec_version"].as_str().unwrap().to_string()
}
