//! Signature scheme interface for consensus, and the one-time WOTS+ leaf scheme with its wire format.
//! SigScheme is self-contained: a signature carries the key material needed to verify it against an
//! owner word, so verification needs no separate public key.
//! WotsScheme is the leaf layer only. The production scheme is XMSS over WOTS+ leaves, where a coin's
//! owner is the tree root; see crate::xmss_sig for the root-authenticated signature.

use crate::poseidon2_w24::{Consts24 as Consts, Word12 as Word};

/// Consensus signature interface: sign, verify, and canonical wire encoding.
pub trait SigScheme {
    type SecretKey;
    type Signature;

    /// Returns true if signing consumes state (a leaf) that the wallet must never reuse.
    fn stateful() -> bool;

    /// Returns the owner word committed in a coin for this key.
    fn address(c: &Consts, sk: &Self::SecretKey) -> Word;

    /// Signs msg (the transaction digest); nonce selects the leaf for stateful schemes.
    fn sign(c: &Consts, sk: &Self::SecretKey, nonce: u32, msg: &Word) -> Self::Signature;

    /// Returns true if sig authorizes msg under owner.
    fn verify(c: &Consts, owner: &Word, msg: &Word, sig: &Self::Signature) -> bool;

    /// Serializes a signature to its canonical wire bytes.
    fn to_bytes(sig: &Self::Signature) -> Vec<u8>;
    /// Parses wire bytes; returns None on any length or format mismatch.
    fn from_bytes(bytes: &[u8]) -> Option<Self::Signature>;

    /// Parses then verifies; a malformed signature returns false and never panics.
    fn verify_bytes(c: &Consts, owner: &Word, msg: &Word, bytes: &[u8]) -> bool {
        match Self::from_bytes(bytes) {
            Some(sig) => Self::verify(c, owner, msg, &sig),
            None => false,
        }
    }
}


/// One-time WOTS+ leaf scheme; the leaf layer beneath the XMSS consensus scheme.
pub struct WotsScheme;

impl SigScheme for WotsScheme {
    type SecretKey = crate::wots_w24::Keypair;
    type Signature = crate::wots_w24::Signature;

    fn stateful() -> bool { true }

    fn address(_c: &Consts, sk: &Self::SecretKey) -> Word { sk.owner }

    fn sign(c: &Consts, sk: &Self::SecretKey, _nonce: u32, msg: &Word) -> Self::Signature {
        let digits = crate::digest_w24::message_digits(c, msg);
        crate::wots_w24::sign(c, sk, &digits)
    }

    fn verify(c: &Consts, owner: &Word, msg: &Word, sig: &Self::Signature) -> bool {
        let digits = crate::digest_w24::message_digits(c, msg);
        crate::wots_w24::verify(c, owner, sig, &digits)
    }

    fn to_bytes(sig: &Self::Signature) -> Vec<u8> { wots_serialize(sig) }
    fn from_bytes(bytes: &[u8]) -> Option<Self::Signature> { wots_deserialize(bytes) }
}

fn wots_serialize(sig: &crate::wots_w24::Signature) -> Vec<u8> {
    use p3_field::PrimeField32;
    let mut out = Vec::with_capacity(crate::wots_w24::CHAINS * 48 + crate::wots_w24::KP * 4);
    for w in &sig.sigma { out.extend_from_slice(&crate::tx_wire::word_to_bytes_12(w)); }
    for k in &sig.kp { out.extend_from_slice(&k.as_canonical_u32().to_le_bytes()); }
    out
}
/// Parses a bare WOTS+ wire signature; None unless every limb is canonical and length matches.
pub fn wots_deserialize(buf: &[u8]) -> Option<crate::wots_w24::Signature> {
    use crate::poseidon2::F;
    if buf.len() != crate::wots_w24::CHAINS * 48 + crate::wots_w24::KP * 4 { return None; }
    let mut off = 0usize;
    let mut sigma = [crate::poseidon2_w24::ZERO12; crate::wots_w24::CHAINS];
    for s in sigma.iter_mut() {
        let b: [u8; 48] = buf[off..off + 48].try_into().ok()?;
        off += 48;
        *s = crate::tx_wire::word_from_bytes_checked_12(&b)?;
    }
    let mut kp: crate::wots_w24::KpSeed = [F::new(0); crate::wots_w24::KP];
    for k in kp.iter_mut() {
        let v = u32::from_le_bytes(buf[off..off + 4].try_into().ok()?);
        off += 4;
        if v >= crate::tx_wire::P {
            return None;
        }
        *k = F::new(v);
    }
    Some(crate::wots_w24::Signature { sigma, kp })
}
