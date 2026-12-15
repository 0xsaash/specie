//! Boundary tests for the bridge-position rule: version-2 and version-3 transactions occupy a
//! contiguous trailing suffix of the transaction list. Several bridge transactions in a row are
//! accepted. `bridge_tx_position_reject` returns `BridgeTxNotLast` exactly when a version-1
//! transaction follows a version-2 or version-3 transaction, and accepts every other sequence.
//! Enumerates every sequence of up to four transaction versions (1 to 3), then checks explicit
//! multi-bridge suffixes.

use specie_prover::state_machine::{bridge_tx_position_reject, BlockReject};

#[test]
fn bridge_transactions_must_form_contiguous_suffix() {
    let mut accepted = 0;
    let mut rejected = 0;
    for length in 0..=4_u32 {
        let combinations = 3_u32.pow(length);
        for mut code in 0..combinations {
            let versions: Vec<u32> = (0..length)
                .map(|_| {
                    let version = 1 + code % 3;
                    code /= 3;
                    version
                })
                .collect();
            let mut seen_bridge = false;
            let mut violated = false;
            for &v in &versions {
                if v == 2 || v == 3 { seen_bridge = true; }
                else if seen_bridge { violated = true; break; }
            }
            let expected = violated.then_some(BlockReject::BridgeTxNotLast);
            assert_eq!(bridge_tx_position_reject(&versions), expected, "{versions:?}");
            if violated { rejected += 1; } else { accepted += 1; }
        }
    }
    assert!(accepted > 0 && rejected > 0);
    assert_eq!(bridge_tx_position_reject(&[1, 2, 3, 2]), None);
    assert_eq!(bridge_tx_position_reject(&[2, 3]), None);
    assert_eq!(bridge_tx_position_reject(&[2, 3, 1]), Some(BlockReject::BridgeTxNotLast));
}
