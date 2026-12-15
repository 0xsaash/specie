//! Light-client header model: the fixed 292-byte consensus header (spec section 6) with
//! serialize and deserialize, the nBits compact target decode, the proof-of-work precommit
//! (`pow_digest`, def:powdigest) and the Blake3 proof-of-work hash over it, which is also the block
//! identifier (def:pow, def:hdrid). This is the reference serializer that produces the conformance
//! header KATs; this crate's tests and the node's header tests both consume that file.
//! Header fields (offset/size): nVersion 0/4, hashPrevBlock 4/32, payloadRoot 36/32, nTime 68/4,
//! nBits 72/4, nNonce 76/4, stateRoot 80/48, rulesVersion 128/4, extraNonce 132/8, ringRoot 140/48,
//! executionRoot 188/48, bridgeRoot 236/48, baseFee 284/8. The four roots are 12 limbs of 4-byte LE.
//! hashPow = Blake3(DOM_POW_OUTER || len || header || pow_digest). It is derived, never stored.
//! baseFee is the per-vbyte base fee threaded from the parent (rule:basefee).

use sha2::{Digest, Sha256};

use crate::poseidon2_w24::{hash_two_n12, Consts24, Word12, F, N2};
use p3_field::PrimeField32;

/// Serialized header length in bytes.
pub const HEADER_LEN: usize = 292;
/// Length of the PoW-committed prefix, which is the whole header.
pub const PREFIX_LEN: usize = 292;
/// Serialized length of a Poseidon2 Word root: 12 limbs of 4-byte LE.
pub const ROOT_LEN: usize = 48;

/// Domain tag (ASCII SPPW) seeding the inner Poseidon2 fold of the PoW precommit.
pub const DOM_POW: u32 = 0x5350_5057;
// spec: def:pow
/// Domain tag (ASCII SPPO) opening the outer Blake3 preimage of the PoW hash.
pub const DOM_POW_OUTER: u32 = 0x5350_504F;
/// Number of Words the PoW precommit absorbs: the limbs plus zero padding.
pub const POW_WORDS: usize = 9;
/// Canonical limbs in the precommit: 1 domain, 18 scalar, 32 digest and 48 root limbs.
pub const POW_LIMBS: usize = 99;
/// Serialized pow_digest length: 12 limbs of 4-byte LE.
pub const POW_DIGEST_LEN: usize = 48;

// spec: def:powdigest
pub const PW_OFF_NVERSION: usize = 1;
pub const PW_OFF_HASHPREV: usize = 3;
pub const PW_OFF_NBITS: usize = 37;
pub const PW_OFF_STATEROOT: usize = 41;
pub const PW_OFF_RULESVERSION: usize = 53;
pub const PW_OFF_RINGROOT: usize = 59;
pub const PW_OFF_EXECROOT: usize = 71;
pub const PW_OFF_BRIDGEROOT: usize = 83;
pub const PW_OFF_BASEFEE: usize = 95;

/// Header byte-layout version carried in nVersion; the fold pins it, so other layouts are unprovable.
pub const FORMAT_VERSION: u32 = 1;

/// Rule-set version every header carries; the fold pins it and only its body grammar is implemented.
pub const RULES_VERSION: u32 = 1;

// spec: def:header
/// Byte offsets of each header field.
pub mod off {
    pub const N_VERSION: usize = 0;
    pub const HASH_PREV: usize = 4;
    pub const PAYLOAD_ROOT: usize = 36;
    pub const N_TIME: usize = 68;
    pub const N_BITS: usize = 72;
    pub const N_NONCE: usize = 76;
    pub const STATE_ROOT: usize = 80;
    pub const RULES_VERSION: usize = 128;
    pub const EXTRA_NONCE: usize = 132;
    pub const RING_ROOT: usize = 140;
    pub const EXECUTION_ROOT: usize = 188;
    pub const BRIDGE_ROOT: usize = 236;
    pub const BASE_FEE: usize = 284;
}

/// The consensus header as typed fields; the block id is derived from it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    pub n_version: u32,
    pub hash_prev: [u8; 32],
    pub payload_root: [u8; 32],
    pub n_time: u32,
    pub n_bits: u32,
    pub n_nonce: u32,
    pub state_root: [u8; ROOT_LEN],
    pub rules_version: u32,
    pub extra_nonce: u64,
    pub ring_root: [u8; ROOT_LEN],
    pub execution_root: [u8; ROOT_LEN],
    pub bridge_root: [u8; ROOT_LEN],
    pub base_fee: u64,
}

impl Header {
    /// Canonical 292-byte encoding: scalars little-endian, digests byte for byte.
    pub fn serialize(&self) -> [u8; HEADER_LEN] {
        let mut b = [0u8; HEADER_LEN];
        b[off::N_VERSION..off::N_VERSION + 4].copy_from_slice(&self.n_version.to_le_bytes());
        b[off::HASH_PREV..off::HASH_PREV + 32].copy_from_slice(&self.hash_prev);
        b[off::PAYLOAD_ROOT..off::PAYLOAD_ROOT + 32].copy_from_slice(&self.payload_root);
        b[off::N_TIME..off::N_TIME + 4].copy_from_slice(&self.n_time.to_le_bytes());
        b[off::N_BITS..off::N_BITS + 4].copy_from_slice(&self.n_bits.to_le_bytes());
        b[off::N_NONCE..off::N_NONCE + 4].copy_from_slice(&self.n_nonce.to_le_bytes());
        b[off::STATE_ROOT..off::STATE_ROOT + ROOT_LEN].copy_from_slice(&self.state_root);
        b[off::RULES_VERSION..off::RULES_VERSION + 4].copy_from_slice(&self.rules_version.to_le_bytes());
        b[off::EXTRA_NONCE..off::EXTRA_NONCE + 8].copy_from_slice(&self.extra_nonce.to_le_bytes());
        b[off::RING_ROOT..off::RING_ROOT + ROOT_LEN].copy_from_slice(&self.ring_root);
        b[off::EXECUTION_ROOT..off::EXECUTION_ROOT + ROOT_LEN].copy_from_slice(&self.execution_root);
        b[off::BRIDGE_ROOT..off::BRIDGE_ROOT + ROOT_LEN].copy_from_slice(&self.bridge_root);
        b[off::BASE_FEE..off::BASE_FEE + 8].copy_from_slice(&self.base_fee.to_le_bytes());
        b
    }

    /// Parses the 292-byte encoding; inverse of serialize.
    pub fn deserialize(b: &[u8; HEADER_LEN]) -> Self {
        let u32at = |o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap());
        let d32 = |o: usize| -> [u8; 32] { let mut x = [0u8; 32]; x.copy_from_slice(&b[o..o + 32]); x };
        let d48 = |o: usize| -> [u8; ROOT_LEN] { let mut x = [0u8; ROOT_LEN]; x.copy_from_slice(&b[o..o + ROOT_LEN]); x };
        Header {
            n_version: u32at(off::N_VERSION),
            hash_prev: d32(off::HASH_PREV),
            payload_root: d32(off::PAYLOAD_ROOT),
            n_time: u32at(off::N_TIME),
            n_bits: u32at(off::N_BITS),
            n_nonce: u32at(off::N_NONCE),
            state_root: d48(off::STATE_ROOT),
            rules_version: u32at(off::RULES_VERSION),
            extra_nonce: u64::from_le_bytes(b[off::EXTRA_NONCE..off::EXTRA_NONCE + 8].try_into().unwrap()),
            ring_root: d48(off::RING_ROOT),
            execution_root: d48(off::EXECUTION_ROOT),
            bridge_root: d48(off::BRIDGE_ROOT),
            base_fee: u64::from_le_bytes(b[off::BASE_FEE..off::BASE_FEE + 8].try_into().unwrap()),
        }
    }

    /// The PoW-committed prefix, used as a serialization cross-check in the KATs.
    pub fn prefix(&self) -> [u8; PREFIX_LEN] {
        let mut p = [0u8; PREFIX_LEN];
        p.copy_from_slice(&self.serialize()[..PREFIX_LEN]);
        p
    }

    // spec: def:powdigest
    /// Canonical PoW limb sequence in Words; None if a root has a non-canonical limb (at least p).
    pub fn pow_words(&self) -> Option<[Word12; POW_WORDS]> {
        struct L {
            v: [u32; POW_WORDS * N2],
            n: usize,
        }
        impl L {
            fn u16s(&mut self, x: u64, limbs: usize) {
                for k in 0..limbs {
                    self.v[self.n] = ((x >> (16 * k)) & 0xFFFF) as u32;
                    self.n += 1;
                }
            }
            fn bytes16(&mut self, b: &[u8; 32]) {
                for ch in b.chunks_exact(2) {
                    self.v[self.n] = ch[0] as u32 | (ch[1] as u32) << 8;
                    self.n += 1;
                }
            }
            fn root(&mut self, r: &[u8; ROOT_LEN]) -> bool {
                for ch in r.chunks_exact(4) {
                    let x = u32::from_le_bytes(ch.try_into().unwrap());
                    if x >= F::ORDER_U32 {
                        return false;
                    }
                    self.v[self.n] = x;
                    self.n += 1;
                }
                true
            }
        }
        let mut l = L { v: [0u32; POW_WORDS * N2], n: 1 };
        l.v[0] = DOM_POW;
        l.u16s(self.n_version as u64, 2);
        l.bytes16(&self.hash_prev);
        l.bytes16(&self.payload_root);
        l.u16s(self.n_time as u64, 2);
        l.u16s(self.n_bits as u64, 2);
        l.u16s(self.n_nonce as u64, 2);
        if !l.root(&self.state_root) { return None; }
        l.u16s(self.rules_version as u64, 2);
        l.u16s(self.extra_nonce, 4);
        if !l.root(&self.ring_root) { return None; }
        if !l.root(&self.execution_root) { return None; }
        if !l.root(&self.bridge_root) { return None; }
        l.u16s(self.base_fee, 4);
        debug_assert_eq!(l.n, POW_LIMBS);
        Some(core::array::from_fn(|w| core::array::from_fn(|k| F::new(l.v[w * N2 + k]))))
    }

    // spec: def:powdigest
    /// PoW precommit: left fold of pow_words by hash_two_n12; None if the header is invalid.
    pub fn pow_digest(&self, c: &Consts24) -> Option<Word12> {
        let w = self.pow_words()?;
        Some(w[1..].iter().fold(w[0], |acc, x| hash_two_n12(c, &acc, x)))
    }

    // spec: def:hdrid, def:pow
    /// Blake3 PoW hash over domain tag, length, raw header and pow_digest; None if invalid.
    pub fn pow_hash(&self, c: &Consts24) -> Option<[u8; 32]> {
        let digest = self.pow_digest(c)?;
        let ser = self.serialize();
        let mut pre = Vec::with_capacity(4 + 4 + PREFIX_LEN + POW_DIGEST_LEN);
        pre.extend_from_slice(&DOM_POW_OUTER.to_be_bytes());
        pre.extend_from_slice(&(PREFIX_LEN as u32).to_le_bytes());
        pre.extend_from_slice(&ser[..PREFIX_LEN]);
        pre.extend_from_slice(&pow_digest_bytes(&digest));
        Some(blake3_256(&pre))
    }

    // spec: def:hdrid
    /// Block identifier (the PoW hash); all zeros for a header with a non-canonical root.
    pub fn id(&self) -> [u8; 32] {
        self.pow_hash(&Consts24::frozen()).unwrap_or([0u8; 32])
    }
}

// spec: def:pow
/// Serializes a pow_digest Word to 48 bytes, the Blake3 input of the PoW hash.
pub fn pow_digest_bytes(d: &Word12) -> [u8; POW_DIGEST_LEN] {
    let mut b = [0u8; POW_DIGEST_LEN];
    for (i, f) in d.iter().enumerate() {
        b[i * 4..i * 4 + 4].copy_from_slice(&f.as_canonical_u32().to_le_bytes());
    }
    b
}

/// Blake3 of a byte slice: the proof-of-work and block-identifier hash.
pub fn blake3_256(b: &[u8]) -> [u8; 32] { *blake3::hash(b).as_bytes() }

fn sha256(b: &[u8]) -> [u8; 32] { let mut h = Sha256::new(); h.update(b); h.finalize().into() }
/// Double SHA-256; not the block identifier.
pub fn sha256d(b: &[u8]) -> [u8; 32] { sha256(&sha256(b)) }

// Rejects every exponent above 32, a safe superset of Bitcoin Core's rejects; such targets
// exceed any network's maximum target, so the verdict on a header is the same.
/// Decodes nBits (SetCompact) to a big-endian target; None for negative or overflowing encodings.
pub fn target_from_nbits(n_bits: u32) -> Option<[u8; 32]> {
    if n_bits & 0x0080_0000 != 0 { return None; }
    let exp = (n_bits >> 24) as i32;
    let mant = (n_bits & 0x007f_ffff) as u64;
    let mut out = [0u8; 32];
    if exp <= 3 {
        let m = mant >> (8 * (3 - exp) as u64);
        out[29] = (m >> 16) as u8;
        out[30] = (m >> 8) as u8;
        out[31] = m as u8;
    } else {
        let lsb = 31i32 - (exp - 3);
        if lsb - 2 < 0 { return None; }
        let lsb = lsb as usize;
        out[lsb] = (mant & 0xff) as u8;
        out[lsb - 1] = ((mant >> 8) & 0xff) as u8;
        out[lsb - 2] = ((mant >> 16) & 0xff) as u8;
    }
    Some(out)
}

/// Encodes a nonzero target to nBits (GetCompact), truncating toward zero; 0 for a zero target.
pub fn nbits_from_target(target: &[u8; 32]) -> u32 {
    let mut s = 0usize;
    for (i, &b) in target.iter().enumerate() {
        if b != 0 { s = 32 - i; break; }
    }
    if s == 0 { return 0; }
    let msb = 32 - s;
    let at = |i: usize| -> u32 { if i < 32 { target[i] as u32 } else { 0 } };
    let mut mant = (at(msb) << 16) | (at(msb + 1) << 8) | at(msb + 2);
    let mut size = s as u32;
    if mant & 0x0080_0000 != 0 { mant >>= 8; size += 1; }
    (size << 24) | (mant & 0x007f_ffff)
}

// spec: def:payload
/// payloadRoot: RFC-6962 SHA-256 Merkle tree hash over the block body's serialized items.
pub fn payload_root(leaves: &[Vec<u8>]) -> [u8; 32] {
    match leaves.len() {
        0 => sha256(&[]),
        1 => {
            let mut h = Sha256::new();
            h.update([0x00]);
            h.update(&leaves[0]);
            h.finalize().into()
        }
        m => {
            let t = m.next_power_of_two() / 2;
            let mut h = Sha256::new();
            h.update([0x01]);
            h.update(payload_root(&leaves[..t]));
            h.update(payload_root(&leaves[t..]));
            h.finalize().into()
        }
    }
}

// spec: def:pow
/// True iff hashPow is at most the target as big-endian 256-bit integers.
pub fn meets_target(hash_pow: &[u8; 32], target: &[u8; 32]) -> bool {
    // spec: def:pow
    let mut rev = *hash_pow;
    rev.reverse();
    rev.as_slice() <= target.as_slice()
}

/// Lowercase hex of a byte slice, the KAT encoding.
pub fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }

#[cfg(test)]
mod tests {
    use super::*;

    fn mk(prev: [u8; 32], nonce: u32, n_bits: u32) -> Header {
        Header {
            n_version: 1, hash_prev: prev, payload_root: [7u8; 32], n_time: 1_700_000_000,
            n_bits, n_nonce: nonce, state_root: [0u8; ROOT_LEN],
            rules_version: RULES_VERSION, extra_nonce: 0, ring_root: [0u8; ROOT_LEN],
            execution_root: [0u8; ROOT_LEN], bridge_root: [0u8; ROOT_LEN], base_fee: 21_000,
        }
    }

    #[test]
    fn id_is_derived_pow_hash_and_serializes_round_trip() {
        let c = Consts24::frozen();
        let h = mk([0u8; 32], 42, 0x1e01_0000);
        // spec: def:hdrid
        assert_eq!(h.id(), h.pow_hash(&c).unwrap());
        let ser = h.serialize();
        assert_eq!(ser.len(), HEADER_LEN);
        assert_eq!(HEADER_LEN, PREFIX_LEN);
        assert_eq!(Header::deserialize(&ser), h);
    }

    #[test]
    fn chain_link_is_parent_pow_hash() {
        let parent = mk([0u8; 32], 1, 0x1e01_0000);
        let child = mk(parent.id(), 2, 0x1e01_0000);
        assert_eq!(child.hash_prev, parent.id());
    }

    #[test]
    fn pow_words_layout_and_injectivity_probes() {
        let c = Consts24::frozen();
        let h = mk([0xAB; 32], 7, 0x1e01_0000);
        let w = h.pow_words().unwrap();
        let limb = |i: usize| w[i / N2][i % N2];
        assert_eq!(w[0][0], F::new(DOM_POW));
        assert_eq!(w[0][1], F::new(1));
        assert_eq!(w[0][2], F::new(0));
        assert_eq!(w[0][3], F::new(0xABAB));
        for k in 0..16 {
            assert_eq!(limb(PW_OFF_HASHPREV + k), F::new(0xABAB), "hashPrev limb {k}");
        }
        assert_eq!(limb(PW_OFF_NBITS), F::new(0x1e01_0000 & 0xFFFF));
        assert_eq!(limb(PW_OFF_NBITS + 1), F::new(0x1e01_0000 >> 16));
        let mut h2 = h.clone();
        h2.state_root[..4].copy_from_slice(&0x0102_0304u32.to_le_bytes());
        let w2 = h2.pow_words().unwrap();
        assert_eq!(w2[PW_OFF_STATEROOT / N2][PW_OFF_STATEROOT % N2], F::new(0x0102_0304));
        for i in POW_LIMBS..POW_WORDS * N2 {
            assert_eq!(w[i / N2][i % N2], F::new(0));
        }
        let d0 = h.pow_digest(&c).unwrap();
        for f in [
            |h: &mut Header| h.n_version ^= 1,
            |h: &mut Header| h.hash_prev[31] ^= 1,
            |h: &mut Header| h.payload_root[0] ^= 1,
            |h: &mut Header| h.n_time ^= 1 << 31,
            |h: &mut Header| h.n_bits ^= 1,
            |h: &mut Header| h.n_nonce ^= 1,
            |h: &mut Header| h.state_root[0] ^= 1,
            |h: &mut Header| h.rules_version ^= 1,
            |h: &mut Header| h.extra_nonce ^= 1 << 63,
            |h: &mut Header| h.ring_root[47] ^= 1,
            |h: &mut Header| h.execution_root[0] ^= 1,
            |h: &mut Header| h.bridge_root[47] ^= 1,
            |h: &mut Header| h.base_fee ^= 1 << 63,
        ] {
            let mut m = h.clone();
            f(&mut m);
            assert_ne!(m.pow_digest(&c).unwrap(), d0);
        }
    }

    #[test]
    fn non_canonical_root_limb_is_invalid() {
        let c = Consts24::frozen();
        let mut h = mk([0u8; 32], 3, 0x1e01_0000);
        h.state_root[..4].copy_from_slice(&0xFFFF_FFFFu32.to_le_bytes());
        assert!(h.pow_words().is_none());
        assert!(h.pow_hash(&c).is_none());
        assert_eq!(h.id(), [0u8; 32]);
        h.state_root[..4].copy_from_slice(&(F::ORDER_U32 - 1).to_le_bytes());
        assert!(h.pow_words().is_some());
    }

    #[test]
    fn meets_target_little_endian() {
        let target = target_from_nbits(0x1e01_0000).unwrap();
        assert!(meets_target(&[0u8; 32], &target));
        assert!(!meets_target(&[0xffu8; 32], &target));
        let mut le_ok = [0u8; 32];
        le_ok[0] = 0x88;
        assert!(meets_target(&le_ok, &target), "LE-small hash meets target regardless of byte 0");
        let mut le_big = [0u8; 32];
        le_big[31] = 0xff;
        assert!(!meets_target(&le_big, &target), "LE-MSB (byte 31) governs the comparison");
    }
}
