//! Source-level checks that the launch rules version is 1.
//! There is exactly one body grammar, so `header::RULES_VERSION` is 1. The tests run the
//! production helpers (`Header::serialize`/`deserialize`, `header::off`, the `tx_wire` producer-body
//! codec): the constant, its little-endian placement in the header, why both 16-bit limbs are pinned,
//! and that the v2 body parser and its wrapper accept the same bytes.
//! The in-circuit pin of both limbs lives in the classed fold builder (`canonicity.rs`); the proving
//! test that a mislabelled header is unprovable is `specie-fold/tests/fold_step_weld_negatives.rs`.
//! These tests show source consistency only, not integration or deployment readiness.

use specie_prover::header::{self, Header, ROOT_LEN, RULES_VERSION};
use specie_prover::tx_wire;

fn hdr(rules_version: u32) -> Header {
    Header {
        n_version: header::FORMAT_VERSION,
        hash_prev: [3u8; 32],
        payload_root: [7u8; 32],
        n_time: 1_700_000_000,
        n_bits: 0x1e01_0000,
        n_nonce: 42,
        state_root: [0u8; ROOT_LEN],

        rules_version,
        extra_nonce: 0,
        ring_root: [0u8; ROOT_LEN],
        execution_root: [0u8; ROOT_LEN],
        bridge_root: [0u8; ROOT_LEN],
        base_fee: 21_000,
    }
}

#[test]
fn launch_rules_version_is_one() {
    assert_eq!(RULES_VERSION, 1, "the launch rule set is 1 (pre-launch correction; was 2 while the placement-slot rule was in flight)");
}

#[test]
fn rules_version_one_round_trips_at_its_offset() {
    let h = hdr(RULES_VERSION);
    let bytes = h.serialize();
    assert_eq!(
        &bytes[header::off::RULES_VERSION..header::off::RULES_VERSION + 4],
        &1u32.to_le_bytes(),
        "the serialized rulesVersion field is the little-endian launch value"
    );
    let back = Header::deserialize(&bytes[..header::HEADER_LEN].try_into().unwrap());
    assert_eq!(back.rules_version, RULES_VERSION);
    assert_eq!(back.rules_version, 1);
}

#[test]
fn both_rules_version_limbs_are_distinguishing() {
    assert_eq!(RULES_VERSION & 0xFFFF, 1, "low limb");
    assert_eq!(RULES_VERSION >> 16, 0, "high limb is zero at the launch value");
    let relabel = RULES_VERSION | (1 << 16);
    assert_ne!(relabel, RULES_VERSION, "the high-limb re-label is a different header field value");
    assert_eq!(relabel & 0xFFFF, RULES_VERSION & 0xFFFF, "...but it shares the low limb, which is why both are pinned");
}

#[test]
fn body_grammar_is_unchanged_by_the_label() {
    let cb = vec![(50_000_000u64, tx_wire::wd(0x99))];
    let tx = tx_wire::worked_example();
    let matured: Vec<u32> = vec![];
    let body = tx_wire::serialize_producer_body_v2(&cb, &matured, &[tx.clone()]);

    let (em, cbv, mat, txs) = tx_wire::deserialize_producer_body_v2(&body).expect("v2 body parses");
    assert_eq!(em, 50_000_000);
    assert_eq!(cbv, cb);
    assert_eq!(mat, matured);
    assert_eq!(txs.len(), 1);

    let (em1, cbv1, txs1) = tx_wire::deserialize_producer_body(&body).expect("the wrapper parses the same bytes");
    assert_eq!((em1, cbv1), (em, cbv));
    assert_eq!(txs1.len(), txs.len());
    assert_eq!(txs1[0], txs[0], "one grammar: the wrapper is not a second format");
}
