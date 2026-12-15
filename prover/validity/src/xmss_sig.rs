//! The XMSS wire signature: what a transaction carries to spend a coin whose owner is an XMSS root.
//!
//! Layout is a bare WOTS signature as a byte-identical prefix followed by the XMSS suffix:
//!   sigma[133]*48B || kp_seed[5]*4B | auth[H]*48B || leaf_index u32 LE || kp_tree[4]*4B
//!   6404 B (WOTS prefix)           | 788 B (suffix)             = 7192 B total.
//! Keeping the WOTS bytes as a prefix leaves the WOTS-layer test vectors valid.
//!
//! `verify` is the consensus check: chain each sigma to its endpoint and compress to the leaf, then
//! fold the auth path under `leaf_index` and require the result to equal the coin's owner root.

use p3_field::{AbstractField, PrimeField32};

use crate::poseidon2::F;
use crate::poseidon2_w24::{Consts24, Word12, ZERO12};
use crate::wots_w24::{self, CHAINS, KP as WKP};
use crate::xmss_w24::{self, H, KP as XKP};

pub const WOTS_PREFIX_BYTES: usize = CHAINS * 48 + WKP * 4;
pub const AUTH_BYTES: usize = H * 48;
pub const LEAF_INDEX_BYTES: usize = 4;
pub const KP_TREE_BYTES: usize = XKP * 4;
pub const XMSS_SUFFIX_BYTES: usize = AUTH_BYTES + LEAF_INDEX_BYTES + KP_TREE_BYTES;
pub const XMSS_SIG_BYTES: usize = WOTS_PREFIX_BYTES + XMSS_SUFFIX_BYTES;

/// A self-contained spend authorization: a WOTS signature, auth path, leaf index and tree kp.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XmssSignature {
    pub wots: wots_w24::Signature,
    pub auth: Vec<Word12>,
    pub leaf_index: u32,
    pub kp_tree: xmss_w24::KpSeed,
}

/// Serializes to the canonical 7192-byte wire blob; panics unless auth has exactly H siblings.
pub fn serialize(sig: &XmssSignature) -> Vec<u8> {
    assert_eq!(sig.auth.len(), H, "xmss_sig::serialize: auth path must have exactly H siblings");
    let mut out = Vec::with_capacity(XMSS_SIG_BYTES);
    for w in &sig.wots.sigma {
        out.extend_from_slice(&crate::tx_wire::word_to_bytes_12(w));
    }
    for k in &sig.wots.kp {
        out.extend_from_slice(&k.as_canonical_u32().to_le_bytes());
    }
    for a in &sig.auth {
        out.extend_from_slice(&crate::tx_wire::word_to_bytes_12(a));
    }
    out.extend_from_slice(&sig.leaf_index.to_le_bytes());
    for k in &sig.kp_tree {
        out.extend_from_slice(&k.as_canonical_u32().to_le_bytes());
    }
    debug_assert_eq!(out.len(), XMSS_SIG_BYTES);
    out
}

/// Strictly parses a wire blob: exact length, canonical limbs, leaf_index < 2^H, else None.
pub fn deserialize(buf: &[u8]) -> Option<XmssSignature> {
    if buf.len() != XMSS_SIG_BYTES {
        return None;
    }
    // The leaf_index bound below keeps the encoding injective: an index >= 2^H would alias mod 2^H.
    let wots = crate::sig::wots_deserialize(&buf[..WOTS_PREFIX_BYTES])?;

    let mut off = WOTS_PREFIX_BYTES;
    let mut auth = Vec::with_capacity(H);
    for _ in 0..H {
        let b: [u8; 48] = buf[off..off + 48].try_into().ok()?;
        off += 48;
        auth.push(crate::tx_wire::word_from_bytes_checked_12(&b)?);
    }

    let leaf_index = u32::from_le_bytes(buf[off..off + 4].try_into().ok()?);
    off += 4;
    if (leaf_index as u64) >= (1u64 << H) {
        return None;
    }

    let mut kp_tree: xmss_w24::KpSeed = [F::zero(); XKP];
    for k in kp_tree.iter_mut() {
        let v = u32::from_le_bytes(buf[off..off + 4].try_into().ok()?);
        off += 4;
        if v >= crate::tx_wire::P {
            return None;
        }
        *k = F::new(v);
    }
    debug_assert_eq!(off, XMSS_SIG_BYTES);
    Some(XmssSignature { wots, auth, leaf_index, kp_tree })
}

/// Consensus verify: the signature on `msg` must fold up to the owner `root`.
pub fn verify(c: &Consts24, root: &Word12, msg: &Word12, sig: &XmssSignature) -> bool {
    if sig.auth.len() != H || (sig.leaf_index as u64) >= (1u64 << H) {
        return false;
    }
    let digits = crate::digest_w24::message_digits(c, msg);
    let ends: [Word12; CHAINS] = core::array::from_fn(|i| {
        wots_w24::chain(c, &sig.wots.sigma[i], &sig.wots.kp, i as u32, digits[i], wots_w24::L as u32)
    });
    let leaf = wots_w24::compress_pk(c, &ends, &sig.wots.kp);
    let got = crate::air::block_wots24::xmss_root_from_leaf(c, &leaf, sig.leaf_index, &sig.kp_tree, &sig.auth);
    got == *root
}

/// Returns the leaf public key the signature compresses to; not a verification result.
pub fn leaf_of(c: &Consts24, msg: &Word12, sig: &XmssSignature) -> Word12 {
    let digits = crate::digest_w24::message_digits(c, msg);
    let ends: [Word12; CHAINS] = core::array::from_fn(|i| {
        wots_w24::chain(c, &sig.wots.sigma[i], &sig.wots.kp, i as u32, digits[i], wots_w24::L as u32)
    });
    wots_w24::compress_pk(c, &ends, &sig.wots.kp)
}

/// Signs `msg` at `leaf_index` with the given auth path, producing the wire signature.
pub fn sign(
    c: &Consts24,
    sk_seed: &Word12,
    kp_tree: &xmss_w24::KpSeed,
    leaf_index: u32,
    msg: &Word12,
    auth: &[Word12],
) -> XmssSignature {
    assert!((leaf_index as u64) < (1u64 << H), "xmss_sig::sign: leaf_index must be < 2^H");
    let digits = crate::digest_w24::message_digits(c, msg);
    let wkp = xmss_w24::wots_kp_for_leaf(c, kp_tree, leaf_index);
    let sk = xmss_w24::wots_sk(c, sk_seed, leaf_index);
    let sigma: [Word12; CHAINS] =
        core::array::from_fn(|i| wots_w24::chain(c, &sk[i], &wkp, i as u32, 0, digits[i]));
    XmssSignature {
        wots: wots_w24::Signature { sigma, kp: wkp },
        auth: auth.to_vec(),
        leaf_index,
        kp_tree: *kp_tree,
    }
}

/// Returns a zero signature of the correct shape for length fixtures and padding only.
pub fn placeholder() -> XmssSignature {
    XmssSignature {
        wots: wots_w24::Signature { sigma: [ZERO12; CHAINS], kp: [F::zero(); WKP] },
        auth: vec![ZERO12; H],
        leaf_index: 0,
        kp_tree: [F::zero(); XKP],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[should_panic(expected = "leaf_index must be < 2^H")]
    fn sign_rejects_out_of_range_leaf() {
        let c = Consts24::frozen();
        sign(&c, &ZERO12, &[F::zero(); XKP], 1u32 << H, &ZERO12, &vec![ZERO12; H]);
    }
}
