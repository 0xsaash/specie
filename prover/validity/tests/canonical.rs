//! Field-canonicalization gate for 48-byte words at the consensus wire boundary.
//! A KoalaBear limb is canonical iff it is below p. `F::new` and the infallible `word_from_bytes_12`
//! reduce mod p, so a non-canonical encoding silently aliases the canonical word. Untrusted bytes that
//! become a consensus identity (header roots, peer transaction words) must reject non-canonical limbs.
//! These tests pin that at the width-24 (12-limb, 48-byte) boundary in `tx_wire`.

use p3_field::PrimeField32;
use specie_prover::tx_wire::{self, word_from_bytes_12, word_from_bytes_checked_12, P, WORD_BYTES};

fn le(limbs: [u32; 12]) -> [u8; WORD_BYTES] {
    let mut b = [0u8; WORD_BYTES];
    for i in 0..12 {
        b[i * 4..i * 4 + 4].copy_from_slice(&limbs[i].to_le_bytes());
    }
    b
}

#[test]
fn canonical_accepted_noncanonical_rejected() {
    let canon = le([0, 1, 2, P - 1, 7, 8, 9, 10, 11, 12, 13, 14]);
    assert_eq!(word_from_bytes_checked_12(&canon), Some(word_from_bytes_12(&canon)));

    for bad_limb in [P, P + 1, 0xffff_ffff] {
        let bad = le([bad_limb, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(word_from_bytes_checked_12(&bad), None, "limb {bad_limb:#x} must be rejected");
    }
    let bad_hi = le([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, P]);
    assert_eq!(word_from_bytes_checked_12(&bad_hi), None, "non-canonical top limb must be rejected");
}

#[test]
fn noncanonical_aliases_the_canonical_word_proving_the_check_is_load_bearing() {
    let v = 123_456u32;
    let canon = le([v, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    let alias = le([v.wrapping_add(P), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    assert_ne!(canon, alias, "the two byte encodings must differ");
    assert_eq!(
        word_from_bytes_12(&canon)[0].as_canonical_u32(),
        word_from_bytes_12(&alias)[0].as_canonical_u32()
    );
    assert!(word_from_bytes_checked_12(&canon).is_some());
    assert_eq!(word_from_bytes_checked_12(&alias), None);
}

#[test]
fn tx_wire_rejects_a_noncanonical_word() {
    let mut bytes = vec![1u8, 0, 1];
    bytes.extend_from_slice(&0u64.to_le_bytes());
    bytes.extend_from_slice(&0u64.to_le_bytes());
    bytes.extend_from_slice(&0u64.to_le_bytes());
    let mut owner = [0u8; 48];
    owner[0..4].copy_from_slice(&P.to_le_bytes());
    bytes.extend_from_slice(&owner);
    match tx_wire::deserialize(&bytes) {
        Err(tx_wire::TxError::NonCanonicalWord) => {}
        other => panic!("expected NonCanonicalWord, got {other:?}"),
    }
}
