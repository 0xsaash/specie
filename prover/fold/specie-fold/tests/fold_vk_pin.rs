//! The pinned consensus fold verifying key must describe the current production circuit.
//!
//! This bakes the production fold circuit and compares its verifying key and metadata against
//! `conformance/<network>/fold_vk.bin` and `fold_vk.json`. Comparing a fixture to the pin is not
//! enough: if the circuit changes and neither is regenerated, both go stale together. Only building
//! the circuit answers whether a key matches it, so the tests cost about 470s and are `#[ignore]`d.
//!
//! Run: `cargo test --release -p specie-fold --test fold_vk_pin -- --ignored`

use sha2::{Digest, Sha256};
use specie_fold::*;
use serde_json::json;

fn sha256_hex(b: &[u8]) -> String {
    Sha256::digest(b).iter().map(|x| format!("{x:02x}")).collect()
}

/// Bakes the production fold circuit at `ring_depth` and checks its pinned VK and metadata.
fn check_pin(ring_depth: usize, pin_path: &str, meta_path: &str, label: &str) {
    let pinned = std::fs::read(pin_path)
        .unwrap_or_else(|e| panic!("{label}: cannot read {pin_path}: {e}"));

    let prover = FoldProver::new_with_ring_depth(0, ring_depth);
    let derived = prover.vk_bytes();

    assert_eq!(
        sha256_hex(&derived),
        sha256_hex(&pinned),
        "{label}: conformance VK pin does NOT describe the current circuit.\n  \
         derived {}\n  pinned  {}\n  \
         The circuit changed without a regenerate. Regenerate with:\n    \
         SPECIE_FOLD_PROD=1 cargo run --release -p specie-fold --bin gen_fold_vk -- --full\n    \
         (and RING_DEPTH=3 ... for regtest), then regenerate BOTH aggregate KATs.",
        sha256_hex(&derived),
        sha256_hex(&pinned)
    );
    assert_eq!(derived.len(), pinned.len(), "{label}: VK byte length differs");

    let metadata: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(meta_path)
            .unwrap_or_else(|e| panic!("{label}: cannot read {meta_path}: {e}")),
    )
    .unwrap_or_else(|e| panic!("{label}: invalid {meta_path}: {e}"));
    let (log_blowup, num_queries, pow_bits) = fri_params();
    let cfg = &prover.common().config;
    assert_eq!(
        metadata,
        json!({
            "status": "production",
            "fold_vk_sha256": sha256_hex(&derived),
            "classes": SIG_CLASSES,
            "fri": {"log_blowup": log_blowup, "num_queries": num_queries, "pow_bits": pow_bits},
            "outer_fri": {
                "rate_bits": cfg.fri_config.rate_bits,
                "num_query_rounds": cfg.fri_config.num_query_rounds,
                "pow_bits": cfg.fri_config.proof_of_work_bits,
                "cap_height": cfg.fri_config.cap_height,
            },
            "degree_bits": prover.common().degree_bits(),
            "num_public_inputs": prover.common().num_public_inputs,
            "recursion_config": format!(
                "standard_recursion_config_kb ({}w/{}rw/{}ch/sec{})",
                cfg.num_wires, cfg.num_routed_wires, cfg.num_challenges, cfg.security_bits
            ),
            "generator": "specie-fold gen_fold_vk",
        }),
        "{label}: fold_vk.json differs from the metadata of the current production circuit",
    );
}

#[test]
#[ignore = "bakes the production fold circuit (~470s); full tier only"]
fn mainnet_fold_vk_pin_matches_the_circuit() {
    check_pin(
        specie_prover::ring_w24::RING_DEPTH,
        concat!(env!("CARGO_MANIFEST_DIR"), "/../../../conformance/mainnet/fold_vk.bin"),
        concat!(env!("CARGO_MANIFEST_DIR"), "/../../../conformance/mainnet/fold_vk.json"),
        "mainnet",
    );
}

#[test]
#[ignore = "bakes the production fold circuit at regtest depth (~470s); full tier only"]
fn regtest_fold_vk_pin_matches_the_circuit() {
    check_pin(
        3,
        concat!(env!("CARGO_MANIFEST_DIR"), "/../../../conformance/regtest/fold_vk.bin"),
        concat!(env!("CARGO_MANIFEST_DIR"), "/../../../conformance/regtest/fold_vk.json"),
        "regtest",
    );
}
