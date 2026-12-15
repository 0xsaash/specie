//! Known-answer tests for frozen consensus parameters (spec def:hash and def:payload).
//! The parameter digest is SHA-256 over the 148 Poseidon2 round constants, serialized as 4-byte
//! little-endian u32 in the order beg[0..4][0..16], part[0..20], end[0..4][0..16] (592 bytes).
//! An implementation must reproduce the published digest.
//! The payload root is the RFC 6962 Merkle tree hash; odd subtrees split at the largest power of
//! two below the leaf count rather than duplicating the last leaf.

use p3_field::PrimeField32;
use sha2::{Digest, Sha256};
use specie_prover::header::payload_root;
use specie_prover::poseidon2::Consts;

/// The digest of the Poseidon2 round constants equals the published value.
#[test]
fn v3_parameter_digest_kat() {
    let c = Consts::frozen();
    let mut bytes = Vec::with_capacity(592);
    for k in 0..4 { for i in 0..16 { bytes.extend_from_slice(&c.beg[k][i].as_canonical_u32().to_le_bytes()); } }
    for k in 0..20 { bytes.extend_from_slice(&c.part[k].as_canonical_u32().to_le_bytes()); }
    for k in 0..4 { for i in 0..16 { bytes.extend_from_slice(&c.end[k][i].as_canonical_u32().to_le_bytes()); } }
    assert_eq!(bytes.len(), 592, "148 constants × 4 bytes = 592");

    let pd = Sha256::digest(&bytes);
    let hex: String = pd.iter().map(|b| format!("{:02x}", b)).collect();
    assert_eq!(
        hex,
        "d0fc41a00aca77671013be51a5d6a12087b1412bb093c37fc3b8d9d3bb644cd4",
        "parameter digest PD (spec 2 def:hash) MUST be reproduced"
    );
}

// spec: def:payload
/// payload_root matches the RFC 6962 recurrence for 0, 1, 2, 3 and 4 leaves.
#[test]
fn v3_payload_root_rfc6962() {
    let leaf = |d: &[u8]| -> [u8; 32] { let mut h = Sha256::new(); h.update([0x00]); h.update(d); h.finalize().into() };
    let node = |l: [u8; 32], r: [u8; 32]| -> [u8; 32] { let mut h = Sha256::new(); h.update([0x01]); h.update(l); h.update(r); h.finalize().into() };
    let (a, b, cc, d) = (b"a".to_vec(), b"b".to_vec(), b"c".to_vec(), b"d".to_vec());

    assert_eq!(payload_root(&[]), { let h: [u8; 32] = Sha256::new().finalize().into(); h }, "empty -> SHA256(ε)");
    assert_eq!(payload_root(&[a.clone()]), leaf(b"a"), "single -> leaf hash");
    assert_eq!(payload_root(&[a.clone(), b.clone()]), node(leaf(b"a"), leaf(b"b")), "two leaves");
    assert_eq!(payload_root(&[a.clone(), b.clone(), cc.clone()]),
               node(node(leaf(b"a"), leaf(b"b")), leaf(b"c")), "three -> (2,1) split, no duplication");
    assert_eq!(payload_root(&[a, b, cc, d]),
               node(node(leaf(b"a"), leaf(b"b")), node(leaf(b"c"), leaf(b"d"))), "four -> balanced");
}
