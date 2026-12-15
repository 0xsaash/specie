//! Composition gate: every consensus AIR must be composed into a production consumer.
//! A component AIR referenced only by its own definition and tests is a constraint that is not in
//! the circuit. This test scans the block AIR and fold aggregate sources and fails, by name, for any
//! listed AIR whose composition state differs from the documented table.
//! A second test, launch_readiness, stays red while any documented gap is open.
//! It is deliberately not ignored: a silent ignore would hide an unwired AIR.

use std::fs;
use std::path::PathBuf;

/// Whether an AIR is expected to be composed; Open records a known gap and keeps the launch gate red.
#[derive(PartialEq)]
enum Status {
    Composed,
    Open(&'static str),
}
use Status::*;

/// Production sources a component AIR can be composed from, relative to the crate manifest.
const PRODUCTION_SOURCES: &[&str] = &[
    "src/testkit.rs",
    "src/canonicity.rs",
    "src/prove.rs",
    "src/wrap.rs",
    "src/vk.rs",
    "../../validity/src/air/block_tx24.rs",
    "../../validity/src/air/block_tx_kernel24.rs",
    "../../validity/src/air/block_wots24.rs",
];

/// Consensus bridge component AIRs with their required composition status.
const BRIDGE_AIRS: &[(&str, Status)] = &[
    ("chain_id_fold24", Composed),
    ("bridge_pair24", Composed),
    ("bridge_lock_pair24", Composed),
    ("bridge_op_fold24", Composed),
    ("bridge_release_coin24", Composed),
    ("nullifier_leaf_hash24", Composed),
    ("mint_commitment24", Composed),
];

fn production_blob() -> String {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut blob = String::new();
    for rel in PRODUCTION_SOURCES {
        let p = root.join(rel);
        blob.push_str(&fs::read_to_string(&p).unwrap_or_else(|e| panic!("production source {rel} unreadable: {e}")));
        blob.push('\n');
    }
    blob
}

#[test]
fn composition_state_matches_documented() {
    let prod = production_blob();
    let mut failures: Vec<String> = Vec::new();

    for (air, status) in BRIDGE_AIRS {
        let composed = prod.contains(air);
        match status {
            Composed if !composed => failures.push(format!(
                "REGRESSION: `{air}` is marked Composed but is referenced by no production consumer \
                 (block AIR / fold aggregate) — it dropped out of the circuit and is now test-only."
            )),
            Open(reason) if composed => failures.push(format!(
                "GAP CLOSED: `{air}` is now composed into production — flip its entry from Open to Composed. ({reason})"
            )),
            _ => {}
        }
    }

    assert!(
        failures.is_empty(),
        "composition state drifted from the documented table:\n  - {}",
        failures.join("\n  - ")
    );
}

#[test]
fn launch_readiness_all_consensus_airs_composed() {
    let open: Vec<String> = BRIDGE_AIRS
        .iter()
        .filter_map(|(air, s)| match s {
            Open(reason) => Some(format!("`{air}`: {reason}")),
            Composed => None,
        })
        .collect();

    assert!(
        open.is_empty(),
        "LAUNCH BLOCKER: {} consensus AIR(s) are NOT composed into production (test-only constraints \
         are not in the circuit):\n  - {}",
        open.len(),
        open.join("\n  - ")
    );
}
