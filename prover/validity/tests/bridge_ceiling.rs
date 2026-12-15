//! Boundary tests for the bridge-operation ceiling.
//!
//! Bridge locks, registrations and releases all draw from the single MAX_BRIDGE_PROOFS budget.
//! These tests sweep every mix of the three counts around that limit and check the ceiling
//! counts all kinds, so omitting any one kind changes a boundary verdict.

use specie_prover::registry_w24::{bridge_op_count, within_bridge_op_ceiling, MAX_BRIDGE_PROOFS};

#[test]
fn every_kind_and_mixed_count_uses_one_budget() {
    let k = MAX_BRIDGE_PROOFS as usize;
    assert_eq!(k, 32, "review the boundary cases if the bridge-operation ceiling changes");

    let mut accepted = 0;
    let mut rejected = 0;
    for locks in 0..=k + 2 {
        for registers in 0..=k + 2 {
            for releases in 0..=k + 2 {
                let total = locks + registers + releases;
                assert_eq!(bridge_op_count(locks, registers, releases), total);
                assert_eq!(
                    within_bridge_op_ceiling(locks, registers, releases),
                    total <= k,
                    "locks={locks}, registers={registers}, releases={releases}"
                );
                if total <= k { accepted += 1; } else { rejected += 1; }
            }
        }
    }
    assert!(accepted > 0 && rejected > 0);
}

#[test]
fn omitting_any_kind_changes_a_boundary_verdict() {
    let k = MAX_BRIDGE_PROOFS as usize;
    for (name, counts) in [
        ("bridge_lock", [k + 1, 0, 0]),
        ("registration", [0, k + 1, 0]),
        ("release", [0, 0, k + 1]),
    ] {
        assert!(!within_bridge_op_ceiling(counts[0], counts[1], counts[2]), "{name} must count");
        assert_eq!(
            [counts[1] + counts[2], counts[0] + counts[2], counts[0] + counts[1]]
                .into_iter().filter(|&n| n <= k).count(),
            1,
            "dropping only {name} must flip the result"
        );
    }
}
