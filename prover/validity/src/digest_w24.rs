//! Width-24 transaction digest and per-transaction effect summary.
//! The owner's one-time WOTS+ key signs `digest(tx)`, and the block proof composes the per-tx `eff`.
//!
//! The digest seed is a length-prefixed Merkle-Damgard fold with no padding, over Word12 values:
//! W0 (structure: tag, version, n_in, n_out, fee ceiling, expiry, network and fork ids), then every
//! input commitment, then every output word. Because W0 commits the counts, distinct shapes and
//! versions cannot collide. The signature commits the fee ceiling, not the realized fee. The last
//! (floating change) output folds only its owner and salt, via `change_word`.
//! Version 2 (bridge lock) folds three extra words; version 3 (bridge register) folds the chain id.
//! One Poseidon2 permutation expands the seed to 16 message words, matching the in-circuit AIR.

use crate::poseidon2::F;
use crate::poseidon2_w24::{hash_two_n12, pend_out, perm_block, Consts24, Word12, N2, W2, ZERO12};
use p3_field::{AbstractField, PrimeField32};

/// Domain tag of the transaction digest ("SPTX").
pub const DOM_DIGEST: u32 = 0x5350_5458;
/// Domain tag of the floating last output ("LAST"); exceeds every 16-bit amount limb.
pub const DOM_LAST_OUTPUT: u32 = 0x4C41_5354;
/// Input cap of the digest fold, single-sourced from the consensus cap.
pub const DIG_MAXIN: usize = crate::state_machine::MAX_INPUTS;
/// Output cap of the digest fold, single-sourced from the consensus cap.
pub const DIG_MAXOUT: usize = crate::state_machine::MAX_OUTPUTS;
pub const MSG_WORDS: usize = 16;

/// Low 16-bit limb of a fee or expiry value.
#[inline] pub fn fee_lo(fee: u64) -> u32 { (fee & 0xFFFF) as u32 }
#[inline] pub fn fee_hi(fee: u64) -> u32 { ((fee >> 16) & 0xFFFF) as u32 }

// spec: def:digest
/// Fold word of the floating change output: owner and salt only, tagged, no amount.
pub fn change_word(c: &Consts24, owner: &Word12, salt: &Word12) -> Word12 {
    let mut tag = ZERO12;
    tag[0] = F::new(DOM_LAST_OUTPUT);
    hash_two_n12(c, &hash_two_n12(c, &tag, owner), salt)
}

#[cfg(feature = "test-fixtures")]
// Test seam, compiled out unless `test-fixtures` is on: lets a trace for an over-cap tx be built
// so the constraints, not the generator's own refusal, are what reject it.
thread_local! { static FORGE_IGNORE_CAPS: core::cell::Cell<bool> = const { core::cell::Cell::new(false) }; }
/// Test-only: toggles forge mode that skips input/output cap checks; returns the old value.
#[cfg(feature = "test-fixtures")]
pub fn set_forge_ignore_caps_for_test(on: bool) -> bool { FORGE_IGNORE_CAPS.with(|c| c.replace(on)) }
#[cfg(feature = "test-fixtures")]
#[inline]
pub(crate) fn forge_ignore_caps() -> bool { FORGE_IGNORE_CAPS.with(|c| c.get()) }
#[cfg(not(feature = "test-fixtures"))]
#[inline]
pub(crate) fn forge_ignore_caps() -> bool { false }

/// Structure word W0 for any tx version; the signing domain is supplied by the caller.
pub fn struct_word_versioned(version: u32, n_in: usize, n_out: usize, fee: u64, expiry: u64, domain: [u32; 4]) -> Word12 {
    let mut w = ZERO12;
    w[0] = F::new(DOM_DIGEST);
    w[1] = F::new(version);
    w[2] = F::new(n_in as u32);
    w[3] = F::new(n_out as u32);
    w[4] = F::new(fee_lo(fee));
    w[5] = F::new(fee_hi(fee));
    w[6] = F::new(fee_lo(expiry));
    w[7] = F::new(fee_hi(expiry));
    w[8] = F::new(domain[0]);
    w[9] = F::new(domain[1]);
    w[10] = F::new(domain[2]);
    w[11] = F::new(domain[3]);
    w
}

/// Version 1 structure word; `fee` is the signed fee ceiling.
pub fn struct_word(n_in: usize, n_out: usize, fee: u64, expiry: u64, domain: [u32; 4]) -> Word12 {
    struct_word_versioned(TX_VERSION_V1, n_in, n_out, fee, expiry, domain)
}

/// Version limb of an ordinary transaction.
pub const TX_VERSION_V1: u32 = 1;
/// Version limb of a bridge lock transaction.
pub const TX_VERSION_LOCK: u32 = 2;
/// Version limb of a bridge registration transaction.
pub const TX_VERSION_REGISTER: u32 = 3;

/// Version 1 digest seed: length-prefixed fold over W0, every input and every output.
pub fn seed(c: &Consts24, c_in: &[Word12], c_out: &[Word12], fee: u64, expiry: u64, domain: [u32; 4]) -> Word12 {
    assert!(forge_ignore_caps() || (c_in.len() <= DIG_MAXIN && c_out.len() <= DIG_MAXOUT));
    let mut acc = struct_word(c_in.len(), c_out.len(), fee, expiry, domain);
    for w in c_in { acc = hash_two_n12(c, &acc, w); }
    for w in c_out { acc = hash_two_n12(c, &acc, w); }
    acc
}

/// Expands a digest seed to the 16 packed 16-bit message words with one Poseidon2 permutation.
pub fn expand_seed_to_message(c: &Consts24, seed_word: &Word12) -> [F; MSG_WORDS] {
    let mut input = [F::zero(); W2];
    input[..N2].copy_from_slice(seed_word);
    input[N2] = F::new(DOM_DIGEST);
    let blk = perm_block(c, &input).0;
    core::array::from_fn(|i| F::new(blk[pend_out(i)].as_canonical_u32() & 0xFFFF))
}

/// The 256-bit version 1 message that is signed, as 16 packed words.
pub fn digest_message(c: &Consts24, c_in: &[Word12], c_out: &[Word12], fee: u64, expiry: u64, domain: [u32; 4]) -> [F; MSG_WORDS] {
    expand_seed_to_message(c, &seed(c, c_in, c_out, fee, expiry, domain))
}


// spec: def:digest
/// Version 2 (bridge lock) structure word.
pub fn struct_word_lock(n_in: usize, n_out: usize, fee: u64, expiry: u64, domain: [u32; 4]) -> Word12 {
    struct_word_versioned(TX_VERSION_LOCK, n_in, n_out, fee, expiry, domain)
}

// spec: def:amounts
/// Word holding the two 16-bit limbs of the locked amount.
pub fn lock_word(a_lock: u64) -> Word12 {
    let mut w = ZERO12;
    w[0] = F::new(fee_lo(a_lock));
    w[1] = F::new(fee_hi(a_lock));
    w
}

/// Version 2 digest seed: the v1 fold plus mint commitment, chain id and lock word.
pub fn seed_lock(
    c: &Consts24, c_in: &[Word12], c_out: &[Word12], fee: u64, expiry: u64,
    mint_commitment: &Word12, chain_id: &Word12, a_lock: u64, domain: [u32; 4],
) -> Word12 {
    assert!(c_in.len() <= DIG_MAXIN && c_out.len() <= DIG_MAXOUT);
    let mut acc = struct_word_lock(c_in.len(), c_out.len(), fee, expiry, domain);
    for w in c_in { acc = hash_two_n12(c, &acc, w); }
    for w in c_out { acc = hash_two_n12(c, &acc, w); }
    acc = hash_two_n12(c, &acc, mint_commitment);
    acc = hash_two_n12(c, &acc, chain_id);
    acc = hash_two_n12(c, &acc, &lock_word(a_lock));
    acc
}

/// The 256-bit message signed for a bridge lock transaction.
pub fn digest_message_v2(
    c: &Consts24, c_in: &[Word12], c_out: &[Word12], fee: u64, expiry: u64,
    mint_commitment: &Word12, chain_id: &Word12, a_lock: u64, domain: [u32; 4],
) -> [F; MSG_WORDS] {
    expand_seed_to_message(c, &seed_lock(c, c_in, c_out, fee, expiry, mint_commitment, chain_id, a_lock, domain))
}

// spec: def:registry

/// Version 3 (bridge register) structure word.
pub fn struct_word_register(n_in: usize, n_out: usize, fee: u64, expiry: u64, domain: [u32; 4]) -> Word12 {
    struct_word_versioned(TX_VERSION_REGISTER, n_in, n_out, fee, expiry, domain)
}

/// Version 3 digest seed: the v1 fold plus the chain id, binding the registered configuration.
pub fn seed_register(c: &Consts24, c_in: &[Word12], c_out: &[Word12], fee: u64, expiry: u64, chain_id: &Word12, domain: [u32; 4]) -> Word12 {
    assert!(c_in.len() <= DIG_MAXIN && c_out.len() <= DIG_MAXOUT);
    let mut acc = struct_word_register(c_in.len(), c_out.len(), fee, expiry, domain);
    for w in c_in { acc = hash_two_n12(c, &acc, w); }
    for w in c_out { acc = hash_two_n12(c, &acc, w); }
    acc = hash_two_n12(c, &acc, chain_id);
    acc
}

/// The 256-bit message signed for a bridge registration transaction.
pub fn digest_message_v3(c: &Consts24, c_in: &[Word12], c_out: &[Word12], fee: u64, expiry: u64, chain_id: &Word12, domain: [u32; 4])
    -> [F; MSG_WORDS] {
    expand_seed_to_message(c, &seed_register(c, c_in, c_out, fee, expiry, chain_id, domain))
}

#[cfg(test)]
mod q2_l7_q21_tests {
    use super::*;
    use crate::signing_domain::Network;

    fn w(seed: u32) -> Word12 { core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1))) }
    fn limbs(x: u32) -> u32 { x }

    #[test]
    fn l7_every_version_carries_its_limb_in_the_same_place() {
        let d = Network::Mainnet.domain_limbs(0);
        let v1 = struct_word(2, 3, 11, 22, d);
        let v2 = struct_word_versioned(TX_VERSION_LOCK, 2, 3, 11, 22, d);
        let v3 = struct_word_versioned(TX_VERSION_REGISTER, 2, 3, 11, 22, d);
        for (w, v) in [(&v1, 1u32), (&v2, 2), (&v3, 3)] {
            assert_eq!(w[0], F::new(DOM_DIGEST), "limb 0 is the digest tag");
            assert_eq!(w[1], F::new(v), "limb 1 is the version, for EVERY version");
            assert_eq!(w[2], F::new(2), "n_in does not shift with the version");
            assert_eq!(w[3], F::new(3), "n_out does not shift with the version");
            assert_eq!(w[4], F::new(fee_lo(11)));
            assert_eq!(w[6], F::new(fee_lo(22)), "expiry does not shift with the version");
        }
        assert_ne!(v1, v2); assert_ne!(v2, v3); assert_ne!(v1, v3);
    }

    #[test]
    fn a_different_network_gives_a_different_structure_word() {
        let mut seen = Vec::new();
        for n in Network::ALL {
            let w = struct_word(1, 1, 5, 6, n.domain_limbs(0));
            assert_eq!(w[8], F::new(limbs(n.network_id() & 0xFFFF)), "{n}: network-id lo");
            assert_eq!(w[9], F::new(limbs(n.network_id() >> 16)), "{n}: network-id hi");
            assert!(!seen.contains(&w), "{n} must not collide with another network's word");
            seen.push(w);
        }
        assert_eq!(seen.len(), 3);
    }

    #[test]
    fn a_different_fork_gives_a_different_structure_word() {
        let a = struct_word(1, 1, 5, 6, [1, 0, 0, 0]);
        let b = struct_word(1, 1, 5, 6, [1, 0, 7, 0]);
        assert_ne!(a, b, "the fork limbs must reach the structure word");
        assert_eq!(b[10], F::new(7), "carries the fork id");
    }

    #[test]
    fn the_last_output_word_is_domain_tagged() {
        let c = Consts24::frozen();
        let (owner, salt) = (w(0x11), w(0x22));
        let tagged = change_word(&c, &owner, &salt);
        let bare = hash_two_n12(&c, &owner, &salt);
        assert_ne!(tagged, bare, "the tag must actually change the word");
        let mut tag = ZERO12; tag[0] = F::new(DOM_LAST_OUTPUT);
        assert_eq!(tagged, hash_two_n12(&c, &hash_two_n12(&c, &tag, &owner), &salt));
        assert!(DOM_LAST_OUTPUT > 0xFFFF, "the tag must exceed every 16-bit amount limb");
        assert_eq!(DOM_LAST_OUTPUT, 0x4C41_5354, "\"LAST\"");
    }

    #[test]
    fn the_domain_reaches_the_seed() {
        let c = Consts24::frozen();
        let (ci, co) = (vec![w(1)], vec![w(2)]);
        let main = seed(&c, &ci, &co, 7, 8, Network::Mainnet.domain_limbs(0));
        let reg = seed(&c, &ci, &co, 7, 8, Network::Regtest.domain_limbs(0));
        let forked = seed(&c, &ci, &co, 7, 8, [Network::Mainnet.network_id(), 0, 7, 0]);
        assert_ne!(main, reg, "the same transaction must digest differently on a different network");
        assert_ne!(main, forked, "and differently across a fork activation on the SAME network");
    }
}

#[cfg(test)]
mod v3_tests {
    use super::*;
    use crate::poseidon2_w24::Consts24;

    fn w(x: u32) -> Word12 { let mut a = ZERO12; a[0] = F::new(x); a }

    #[test]
    fn digest_binds_every_input_and_output_beyond_4_2() {
        let c = Consts24::frozen();
        let c_in: Vec<Word12> = (0..5).map(|k| w(100 + k)).collect();
        let c_out: Vec<Word12> = (0..3).map(|k| w(200 + k)).collect();
        let base = seed(&c, &c_in, &c_out, 21_000, 7, crate::signing_domain::Network::Mainnet.domain_limbs(0));
        let mut ci = c_in.clone(); ci[4] = w(999);
        assert_ne!(base, seed(&c, &ci, &c_out, 21_000, 7, crate::signing_domain::Network::Mainnet.domain_limbs(0)), "5th input must be signature-committed");
        let mut co = c_out.clone(); co[2] = w(999);
        assert_ne!(base, seed(&c, &c_in, &co, 21_000, 7, crate::signing_domain::Network::Mainnet.domain_limbs(0)), "3rd output must be signature-committed");
        assert_ne!(base, seed(&c, &c_in[..4], &c_out, 21_000, 7, crate::signing_domain::Network::Mainnet.domain_limbs(0)), "n_in is length-prefixed (no truncation replay)");
        let big_in: Vec<Word12> = (0..DIG_MAXIN).map(|k| w(k as u32)).collect();
        let big_out: Vec<Word12> = (0..DIG_MAXOUT).map(|k| w(1000 + k as u32)).collect();
        let _ = seed(&c, &big_in, &big_out, 21_000, 7, crate::signing_domain::Network::Mainnet.domain_limbs(0));
        assert_eq!(DIG_MAXIN, crate::state_machine::MAX_INPUTS, "digest fold width == the caps (single source)");
        assert_eq!(DIG_MAXOUT, crate::state_machine::MAX_OUTPUTS);
    }

    #[test]
    fn v3_seed_deterministic_and_binds_chain_id() {
        let c = Consts24::frozen();
        let c_in = [w(11), w(12)];
        let c_out = [w(13)];
        // spec: def:registry
        let cid = crate::bridge_register::chain_id_12(&c, &[w(1), w(2), w(3)]);
        let s = seed_register(&c, &c_in, &c_out, 2, 7, &cid, crate::signing_domain::Network::Mainnet.domain_limbs(0));
        assert_eq!(s, seed_register(&c, &c_in, &c_out, 2, 7, &cid, crate::signing_domain::Network::Mainnet.domain_limbs(0)), "deterministic");
        let cid2 = crate::bridge_register::chain_id_12(&c, &[w(1), w(2), w(4)]);
        assert_ne!(s, seed_register(&c, &c_in, &c_out, 2, 7, &cid2, crate::signing_domain::Network::Mainnet.domain_limbs(0)), "chain_id is bound");
    }

    #[test]
    fn v3_no_cross_version_replay() {
        let c = Consts24::frozen();
        let c_in = [w(11), w(12)];
        let c_out = [w(13)];
        let x = w(0xABCD);
        assert_ne!(seed_lock(&c, &c_in, &c_out, 2, 7, &x, &x, 5, crate::signing_domain::Network::Mainnet.domain_limbs(0)), seed_register(&c, &c_in, &c_out, 2, 7, &x, crate::signing_domain::Network::Mainnet.domain_limbs(0)),
                   "v2/v3 seeds must differ");
    }
}

/// The 133 WOTS chain digits (128 message plus 5 checksum) for a digest seed.
pub fn message_digits(c: &Consts24, seed_word: &Word12) -> [u32; 133] {
    digits_from_message(&expand_seed_to_message(c, seed_word))
}

/// Base-4 message digits, least significant first, followed by the 5 checksum digits.
pub fn digits_from_message(msg: &[F; MSG_WORDS]) -> [u32; 133] {
    const NMSG: usize = 128;
    const NCS: usize = 5;
    let bits = message_bits(msg);
    let mut digits = [0u32; 133];
    for i in 0..NMSG { digits[i] = bits[2 * i] as u32 + 2 * bits[2 * i + 1] as u32; }
    let sum: u32 = digits[..NMSG].iter().sum();
    let mut cs = NMSG as u32 * 3 - sum;
    for j in 0..NCS { digits[NMSG + j] = cs % 4; cs /= 4; }
    digits
}

#[cfg(test)]
mod digit_kats {
    // spec: def:digest, def:wots
    use super::{digits_from_message, F, MSG_WORDS};
    use p3_field::AbstractField;

    #[test]
    fn checksum_max_all_message_digits_zero() {
        let d = digits_from_message(&[F::zero(); MSG_WORDS]);
        assert!(d[..128].iter().all(|&x| x == 0));
        assert_eq!(&d[128..133], &[0, 0, 0, 2, 1]);
    }

    #[test]
    fn checksum_min_all_message_digits_three() {
        let d = digits_from_message(&core::array::from_fn(|_| F::new(0xFFFF)));
        assert!(d[..128].iter().all(|&x| x == 3));
        assert_eq!(&d[128..133], &[0, 0, 0, 0, 0]);
    }

    #[test]
    fn lane_major_ordering_crosses_boundary() {
        let msg: [F; MSG_WORDS] = core::array::from_fn(|w| F::new((w as u32 + 1) & 0xFFFF));
        let d = digits_from_message(&msg);
        for w in 0..MSG_WORDS {
            let v = w as u32 + 1;
            for k in 0..8 {
                assert_eq!(d[8 * w + k], (v >> (2 * k)) & 3, "digit {} (lane {}, k {})", 8 * w + k, w, k);
            }
        }
        assert_eq!(d[0], 1); assert_eq!(&d[1..8], &[0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(d[8], 2); assert_eq!(d[9], 0);
    }
}

/// The 256-bit message as the bit array the WOTS AIR expects.
pub fn message_bits(msg: &[F; MSG_WORDS]) -> [bool; 256] {
    let mut bits = [false; 256];
    for (w, mw) in msg.iter().enumerate() {
        let v = mw.as_canonical_u32();
        for b in 0..16 { bits[w * 16 + b] = (v >> b) & 1 == 1; }
    }
    bits
}

/// Per-tx effect summary: counts and fee limbs, then the input and output commitments.
pub fn eff(c_in: &[Word12], c_out: &[Word12], fee: u64) -> Vec<F> {
    let mut v = vec![
        F::new(c_in.len() as u32), F::new(c_out.len() as u32),
        F::new(fee_lo(fee)), F::new(fee_hi(fee)),
    ];
    for w in c_in { v.extend_from_slice(w); }
    for w in c_out { v.extend_from_slice(w); }
    v
}
