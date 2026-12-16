//! Canonical unplaced ReleaseBatch wire codec, batch_id, and Word12 hex helpers.
//! Matches BRIDGE-IN-RELAYER.md section 2.1 and the node's release_batch codec byte for byte.
//! A batch holds 1..=MAX_BRIDGE_PROOFS (32) items; the unplaced form omits placement idx.
//! batch_id is SHA-256 of the unplaced bytes. hex_to_word rejects any Word12 limb >= p.

use sha2::{Digest, Sha256};
use specie_prover::bridge_verify::expected_nf;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::tx_wire::{word_from_bytes_checked_12, word_to_bytes_12, WORD_BYTES};

/// Maximum burns in one ReleaseBatch; the engine selects at most this many per proof.
pub const MAX_BRIDGE_PROOFS: usize = 32;

/// Maximum wrapped proof size in bytes (2 MiB, matching node DeserializeUnplaced).
pub const MAX_RELEASE_PROOF_BYTES: usize = 1 << 21;

/// Maximum verifying-key size in bytes (256 KiB, matching node DeserializeUnplaced).
pub const MAX_RELEASE_VK_BYTES: usize = 1 << 18;

/// Maximum unplaced ReleaseBatch wire size in bytes (BRIDGE-IN-RELAYER.md section 2.1).
pub const MAX_RELEASE_BATCH_WIRE_BYTES: usize = 2_364_412;

/// One unplaced 152-byte item: chain_id, gross, dest, and nf, with no placement idx.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnplacedReleaseItem {
    pub chain_id: Word12,
    pub gross: u64,
    pub dest: Word12,
    pub nf: Word12,
}

/// Checked encoded byte length of an unplaced ReleaseBatch; rejects usize overflow.
fn encoded_unplaced_len(item_count: usize, proof_len: usize, vk_len: usize) -> Result<usize, String> {
    item_count
        .checked_mul(152)
        .and_then(|n| 4usize.checked_add(n))
        .and_then(|n| n.checked_add(4))
        .and_then(|n| n.checked_add(proof_len))
        .and_then(|n| n.checked_add(4))
        .and_then(|n| n.checked_add(vk_len))
        .and_then(|n| n.checked_add(5 * WORD_BYTES))
        .ok_or_else(|| "encoded ReleaseBatch size overflows usize".to_string())
}

/// Encode an unplaced ReleaseBatch into canonical RELBATCH wire bytes.
pub fn encode_unplaced(
    items: &[UnplacedReleaseItem],
    proof: &[u8],
    vk: &[u8],
    param_words: &[Word12; 5],
) -> Result<Vec<u8>, String> {
    if items.is_empty() || items.len() > MAX_BRIDGE_PROOFS {
        return Err(format!("invalid b_cnt {} (must be in 1..={})", items.len(), MAX_BRIDGE_PROOFS));
    }
    if proof.is_empty() || proof.len() > MAX_RELEASE_PROOF_BYTES {
        return Err(format!(
            "invalid proof size {} (must be in 1..={})",
            proof.len(),
            MAX_RELEASE_PROOF_BYTES
        ));
    }
    if vk.is_empty() || vk.len() > MAX_RELEASE_VK_BYTES {
        return Err(format!(
            "invalid vk size {} (must be in 1..={})",
            vk.len(),
            MAX_RELEASE_VK_BYTES
        ));
    }
    let total = encoded_unplaced_len(items.len(), proof.len(), vk.len())?;
    if total > MAX_RELEASE_BATCH_WIRE_BYTES {
        return Err(format!("encoded ReleaseBatch size {} exceeds cap {}", total, MAX_RELEASE_BATCH_WIRE_BYTES));
    }
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&(items.len() as u32).to_le_bytes());
    for item in items {
        out.extend_from_slice(&word_to_bytes_12(&item.chain_id));
        out.extend_from_slice(&item.gross.to_le_bytes());
        out.extend_from_slice(&word_to_bytes_12(&item.dest));
        out.extend_from_slice(&word_to_bytes_12(&item.nf));
    }
    out.extend_from_slice(&(proof.len() as u32).to_le_bytes());
    out.extend_from_slice(proof);
    out.extend_from_slice(&(vk.len() as u32).to_le_bytes());
    out.extend_from_slice(vk);
    for pw in param_words {
        out.extend_from_slice(&word_to_bytes_12(pw));
    }
    debug_assert_eq!(out.len(), total);
    Ok(out)
}

/// batch_id as SHA-256 of the unplaced wire bytes, in raw digest order.
pub fn compute_batch_id(raw_unplaced: &[u8]) -> [u8; 32] {
    let digest = Sha256::digest(raw_unplaced);
    let mut out = [0u8; 32];
    out.copy_from_slice(&digest);
    out
}

/// Encode a canonical Word12 as 96 lowercase hex characters (per-limb little-endian).
pub fn word_to_hex(w: &Word12) -> String {
    hex::encode(word_to_bytes_12(w))
}

/// Parse 96 hex characters into a Word12; rejects wrong length or any limb >= p.
pub fn hex_to_word(s: &str) -> Result<Word12, String> {
    let raw = hex::decode(s).map_err(|e| format!("invalid hex: {e}"))?;
    if raw.len() != WORD_BYTES {
        return Err(format!("expected {WORD_BYTES} bytes (96 hex), got {}", raw.len()));
    }
    let mut arr = [0u8; WORD_BYTES];
    arr.copy_from_slice(&raw);
    word_from_bytes_checked_12(&arr).ok_or_else(|| "non-canonical Word12 limb (>= p)".to_string())
}

/// Canonical release nullifier nf = h2(chain_id, burn_id) (width-24 Poseidon2).
pub fn derive_nf(chain_id: &Word12, burn_id: &Word12) -> Word12 {
    expected_nf(&Consts24::frozen(), chain_id, burn_id)
}

/// Format a 32-byte batch_id as 64 lowercase hex characters.
pub fn batch_id_to_hex(id: &[u8; 32]) -> String {
    hex::encode(id)
}

#[cfg(test)]
mod tests {
    use super::*;
    use specie_prover::poseidon2::F;

    fn w(base: u32) -> Word12 {
        core::array::from_fn(|i| F::new(base + i as u32))
    }

    fn items() -> Vec<UnplacedReleaseItem> {
        vec![
            UnplacedReleaseItem { chain_id: w(0x10), gross: 0x0102_0304_0506_0708, dest: w(0x20), nf: w(0x30) },
            UnplacedReleaseItem { chain_id: w(0x40), gross: 42, dest: w(0x50), nf: w(0x60) },
        ]
    }

    fn params() -> [Word12; 5] {
        [w(0x70), w(0x80), w(0x90), w(0xA0), w(0xB0)]
    }

    // The same batch is pinned in the node's release_batch tests and was computed independently;
    // equal batch ids mean the relayer and node encodings agree byte for byte.
    const CROSS_BATCH_ID: &str = "b3e230d797106c0ad3263f0f75c07cae92ac78aa3bfb91459f2d627c013476ca";

    #[test]
    fn encoding_matches_the_node_cross_vector() {
        let raw = encode_unplaced(&items(), &[1, 2, 3], &[4, 5], &params()).unwrap();
        assert_eq!(raw.len(), 561);
        assert_eq!(&raw[..4], &2u32.to_le_bytes());
        assert_eq!(&raw[4..52], &word_to_bytes_12(&w(0x10)));
        assert_eq!(&raw[52..60], &0x0102_0304_0506_0708u64.to_le_bytes());
        assert_eq!(batch_id_to_hex(&compute_batch_id(&raw)), CROSS_BATCH_ID);
    }

    #[test]
    fn batch_count_and_size_bounds() {
        assert_eq!(MAX_RELEASE_PROOF_BYTES, specie_prover::tx_wire::MAX_RELEASE_PROOF_BYTES);
        assert_eq!(MAX_RELEASE_VK_BYTES, specie_prover::tx_wire::MAX_RELEASE_VK_BYTES);
        let one = items()[0].clone();
        assert!(encode_unplaced(&[], &[1], &[1], &params()).is_err(), "b_cnt 0 is refused");
        let full = vec![one.clone(); MAX_BRIDGE_PROOFS];
        assert!(encode_unplaced(&full, &[1], &[1], &params()).is_ok(), "b_cnt K encodes");
        let over = vec![one.clone(); MAX_BRIDGE_PROOFS + 1];
        assert!(encode_unplaced(&over, &[1], &[1], &params()).is_err(), "b_cnt K+1 is refused");
        assert!(encode_unplaced(&[one.clone()], &[], &[1], &params()).is_err(), "empty proof is refused");
        assert!(encode_unplaced(&[one.clone()], &[1], &[], &params()).is_err(), "empty vk is refused");

        let max_proof = vec![0x11u8; MAX_RELEASE_PROOF_BYTES];
        assert!(
            encode_unplaced(&[one.clone()], &max_proof, &[1], &params()).is_ok(),
            "proof at MAX_RELEASE_PROOF_BYTES encodes"
        );
        let over_proof = vec![0x11u8; MAX_RELEASE_PROOF_BYTES + 1];
        assert!(
            encode_unplaced(&[one.clone()], &over_proof, &[1], &params()).is_err(),
            "proof over MAX_RELEASE_PROOF_BYTES is refused"
        );

        let max_vk = vec![0x22u8; MAX_RELEASE_VK_BYTES];
        assert!(
            encode_unplaced(&[one.clone()], &[1], &max_vk, &params()).is_ok(),
            "vk at MAX_RELEASE_VK_BYTES encodes"
        );
        let over_vk = vec![0x22u8; MAX_RELEASE_VK_BYTES + 1];
        assert!(
            encode_unplaced(&[one], &[1], &over_vk, &params()).is_err(),
            "vk over MAX_RELEASE_VK_BYTES is refused"
        );

        assert_eq!(MAX_RELEASE_BATCH_WIRE_BYTES, 2_364_412, "matches the node's pre-parse ceiling");
        let max_batch = encode_unplaced(&full, &max_proof, &max_vk, &params())
            .expect("K items with max proof and max vk hits the exact wire ceiling");
        assert_eq!(max_batch.len(), MAX_RELEASE_BATCH_WIRE_BYTES);
    }

    #[test]
    fn encoded_length_overflow_is_rejected() {
        let fixed = 4 + 152 + 4 + 4 + 5 * WORD_BYTES;
        assert_eq!(encoded_unplaced_len(1, 0, 0).unwrap(), fixed);
        assert!(encoded_unplaced_len(1, usize::MAX, 0).is_err(), "proof_len overflow is refused");
        assert!(encoded_unplaced_len(1, 0, usize::MAX).is_err(), "vk_len overflow is refused");
        assert!(
            encoded_unplaced_len(1, usize::MAX / 2, usize::MAX / 2 + 1).is_err(),
            "combined proof_len + vk_len overflow is refused"
        );
        assert!(encoded_unplaced_len(usize::MAX, 0, 0).is_err(), "item_count overflow is refused");
        // Wraparound past MAX_RELEASE_BATCH_WIRE_BYTES must fail instead of wrapping below cap.
        assert!(
            encoded_unplaced_len(1, usize::MAX - fixed + 1, 0).is_err(),
            "wraparound below the wire cap is refused"
        );
    }

    #[test]
    fn word_hex_round_trip_and_rejections() {
        let x = w(0x1234);
        let h = word_to_hex(&x);
        assert_eq!(h.len(), 96);
        assert_eq!(hex_to_word(&h).unwrap(), x);
        assert!(hex_to_word(&h[..94]).is_err(), "short hex is refused");
        assert!(hex_to_word(&format!("{h}00")).is_err(), "long hex is refused");
        assert!(hex_to_word(&format!("zz{}", &h[2..])).is_err(), "non-hex is refused");
        let non_canonical = format!("ffffffff{}", &h[8..]);
        assert!(hex_to_word(&non_canonical).is_err(), "a limb >= p is refused");
    }

    #[test]
    fn nullifier_binds_chain_and_burn_in_order() {
        let (c, b) = (w(0x01), w(0x02));
        assert_eq!(derive_nf(&c, &b), derive_nf(&c, &b));
        assert_ne!(derive_nf(&c, &b), derive_nf(&b, &c), "argument order matters");
        assert_ne!(derive_nf(&c, &b), derive_nf(&c, &w(0x03)), "a different burn gives a different nf");
    }
}
