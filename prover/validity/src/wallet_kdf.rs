//! Wallet key derivation (not consensus): how a wallet derives addresses and secrets from a seed.
//! The verifier sees only the resulting owner and the public randomizer carried in a signature. The
//! derivation is a wallet-interop convention pinned by conformance/wallet_kats.json, and it is
//! byte-frozen: every wallet restoring the same BIP39 seed MUST reproduce the same keys.
//! Two stages over the width-24 Poseidon2 hash h2:
//!   BIP39 seed (+ account, change, index)  --DOM_DRV-->  address_seed (48 B, canonical Word12)
//!   address_seed  --DOM_WSK/DOM_WKP-->  (sk_seed, kp_tree)  -->  owner (the XMSS tree root)
//! Per-leaf WOTS randomizers come from the tree (xmss_w24::wots_kp_for_leaf), not from this module.
//! Also derives vault key, output salts, bridge nonces, the replay blob, and bech32m addresses.
//! Domain tags are distinct from the consensus tags.

use crate::poseidon2::F;
use crate::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};
use crate::wots_w24::{self, Keypair, KpSeed, Signature, CHAINS};

/// Domain tag for deriving sk_seed from an address seed.
pub const DOM_WSK: u32 = 0x57_53_4b_30;
/// Domain tag for deriving the public randomizer from an address seed.
pub const DOM_WKP: u32 = 0x57_4b_50_30;
/// Domain tag for deriving an address seed from the master seed and HD path.
pub const DOM_DRV: u32 = 0x53_44_52_56;
/// Domain tag for salts of the wallet's own outputs.
pub const DOM_SALT: u32 = 0x57_53_4c_30;
/// Domain tag for bridge-lock nonces.
pub const DOM_BNCE: u32 = 0x42_4e_43_45;
/// Domain tag for salts of recipient outputs.
pub const DOM_RSALT: u32 = 0x52_53_4c_30;
/// Domain tag for the vault key.
pub const DOM_VLT: u32 = 0x56_4c_54_30;

/// HD change branch for receive addresses.
pub const CHANGE_RECEIVE: u32 = 0;
/// HD change branch for internal (change) addresses.
pub const CHANGE_INTERNAL: u32 = 1;

fn dom_word(tag: u32) -> Word12 {
    let mut w = ZERO12;
    w[0] = F::new(tag);
    w
}

fn bytes_to_field_word(b: &[u8; 48]) -> Word12 {
    core::array::from_fn(|i| {
        F::new(u32::from_le_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]]))
    })
}

fn bip39_half_to_field_word(b: &[u8; 32]) -> Word12 {
    let mut w = ZERO12;
    for i in 0..8 {
        w[i] = F::new(u32::from_le_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]]));
    }
    w
}

/// Derives the wallet-global vault key word from the second half of the BIP39 seed.
pub fn derive_vault_key(c: &Consts24, bip39: &[u8; 64]) -> Word12 {
    let mut half = [0u8; 32];
    half.copy_from_slice(&bip39[32..64]);
    hash_two_n12(c, &bip39_half_to_field_word(&half), &dom_word(DOM_VLT))
}

/// Encodes the material needed to rebuild a signed wire beyond the on-chain input openings.
pub fn encode_replay_blob(
    network_id: u32,
    fork_id: u32,
    fee_max: u64,
    expiry_height: u64,
    lock: Option<&crate::tx_wire::LockFields>,
    c_in: &[Word12],
    outputs: &[(Word12, Word12)],
    signed_amounts: &[u64],
) -> Vec<u8> {
    assert_eq!(signed_amounts.len() + 1, outputs.len(), "every output but the float carries an amount");
    use crate::hash::A_MAX;
    assert!(fee_max <= A_MAX, "fee_max {fee_max} exceeds A_MAX; the digest could not have signed it");
    assert!(
        signed_amounts.iter().all(|&a| a <= A_MAX),
        "a signed amount exceeds A_MAX; the digest could not have signed it"
    );
    let ser = |w: &Word12, o: &mut Vec<u8>| {
        use p3_field::PrimeField64;
        for l in w.iter() { o.extend_from_slice(&(l.as_canonical_u64() as u32).to_le_bytes()); }
    };
    let mut o = vec![if lock.is_some() { 2u8 } else { 1u8 }];
    o.extend_from_slice(&network_id.to_le_bytes());
    o.extend_from_slice(&fork_id.to_le_bytes());
    o.extend_from_slice(&fee_max.to_le_bytes());
    o.extend_from_slice(&expiry_height.to_le_bytes());
    if let Some(l) = lock {
        assert!(l.a_lock <= A_MAX, "a_lock {} exceeds A_MAX; the digest could not have signed it", l.a_lock);
        ser(&l.chain_id, &mut o);
        o.extend_from_slice(&l.a_lock.to_le_bytes());
        o.extend_from_slice(&l.mint_selector.to_le_bytes());
        ser(&l.dest, &mut o);
        ser(&l.nonce, &mut o);
    }
    o.push(c_in.len() as u8);
    for cw in c_in { ser(cw, &mut o); }
    o.push(outputs.len() as u8);
    for (j, (owner, salt)) in outputs.iter().enumerate() {
        ser(owner, &mut o);
        ser(salt, &mut o);
        if j + 1 < outputs.len() { o.extend_from_slice(&signed_amounts[j].to_le_bytes()); }
    }
    o
}

/// Expands an address seed into one-time WOTS+ secret chains and the public randomizer.
pub fn expand_seed(c: &Consts24, address_seed: &[u8; 48]) -> ([Word12; CHAINS], KpSeed) {
    let base = bytes_to_field_word(address_seed);
    let sk_seed = hash_two_n12(c, &base, &dom_word(DOM_WSK));
    let sk: [Word12; CHAINS] = core::array::from_fn(|i| {
        let mut idx = ZERO12;
        idx[0] = F::new(i as u32);
        hash_two_n12(c, &sk_seed, &idx)
    });
    let kpw = hash_two_n12(c, &base, &dom_word(DOM_WKP));
    let kp: KpSeed = core::array::from_fn(|i| kpw[i]);
    (sk, kp)
}

/// Returns the XMSS tree's secret seed and its public per-address randomizer.
pub fn expand_seed_xmss(c: &Consts24, address_seed: &[u8; 48]) -> (Word12, crate::xmss_w24::KpSeed) {
    let base = bytes_to_field_word(address_seed);
    let sk_seed = hash_two_n12(c, &base, &dom_word(DOM_WSK));
    let kpw = hash_two_n12(c, &base, &dom_word(DOM_WKP));
    let kp_tree: crate::xmss_w24::KpSeed = core::array::from_fn(|i| kpw[i]);
    (sk_seed, kp_tree)
}

/// Builds the XMSS signer at leaf 0; slow, and its saved state is secret.
pub fn xmss_signer_from_seed(c: &Consts24, address_seed: &[u8; 48]) -> crate::xmss_w24::Bds {
    let (sk_seed, kp_tree) = expand_seed_xmss(c, address_seed);
    crate::xmss_w24::Bds::new(c, crate::xmss_w24::H, 2, sk_seed, kp_tree)
}

/// Returns the address (XMSS root) for an address seed; builds the whole tree.
pub fn xmss_root_from_seed(c: &Consts24, address_seed: &[u8; 48]) -> Word12 {
    xmss_signer_from_seed(c, address_seed).root
}

/// Derives an address seed from a BIP39 seed and the path (account, change, index).
pub fn derive_address_seed(
    c: &Consts24,
    bip39_seed: &[u8; 64],
    account: u32,
    change: u32,
    address_index: u32,
) -> [u8; 48] {
    const KB_P: u32 = 0x7f00_0001;
    assert!(account < KB_P, "account must be < p (field modulus); [p, 2^31) aliases lower accounts");
    assert!(address_index < KB_P, "address_index must be < p; [p, 2^31) aliases lower indices");
    assert!(change <= 1, "change must be 0 (receive) or 1 (internal); change=2 names a non-standard branch");
    let lo: [u8; 32] = bip39_seed[..32].try_into().unwrap();
    let hi: [u8; 32] = bip39_seed[32..].try_into().unwrap();
    let master = hash_two_n12(c, &bip39_half_to_field_word(&lo), &bip39_half_to_field_word(&hi));
    let mut path = ZERO12;
    path[0] = F::new(DOM_DRV);
    path[1] = F::new(account);
    path[2] = F::new(change);
    path[3] = F::new(address_index);
    let seed = hash_two_n12(c, &master, &path);
    crate::tx_wire::word_to_bytes_12(&seed)
}

/// Deterministic commitment salt for an output sent to one of the wallet's own addresses.
pub fn derive_salt(c: &Consts24, address_seed: &[u8; 48], leaf: u32) -> Word12 {
    let base = hash_two_n12(c, &bytes_to_field_word(address_seed), &dom_word(DOM_SALT));
    let mut idx = ZERO12;
    idx[0] = F::new(leaf);
    hash_two_n12(c, &base, &idx)
}

// The leaf is part of the derivation: addresses are reused across leaves, and a repeated nonce
// would give two locks the same mint commitment, stranding the second lock's value.
/// Deterministic bridge-lock nonce, fresh per spent leaf and recoverable from the seed.
pub fn derive_bridge_nonce(c: &Consts24, address_seed: &[u8; 48], leaf: u32) -> Word12 {
    let base = hash_two_n12(c, &bytes_to_field_word(address_seed), &dom_word(DOM_BNCE));
    let mut idx = ZERO12;
    idx[0] = F::new(leaf);
    hash_two_n12(c, &base, &idx)
}

/// Deterministic salt for an output paid to another party's address.
pub fn derive_recipient_salt(c: &Consts24, address_seed_0: &[u8; 48], leaf_0: u32, output_index: u32) -> Word12 {
    let seed = hash_two_n12(c, &bytes_to_field_word(address_seed_0), &dom_word(DOM_RSALT));
    let mut idx = ZERO12;
    idx[0] = F::new(output_index);
    idx[1] = F::new(leaf_0);
    hash_two_n12(c, &seed, &idx)
}

/// Builds the bare WOTS+ keypair for an address seed.
pub fn keypair_from_seed(c: &Consts24, address_seed: &[u8; 48]) -> Keypair {
    let (sk, kp) = expand_seed(c, address_seed);
    wots_w24::keygen(c, sk, kp)
}

/// Signs a digest with the bare WOTS+ key derived from an address seed.
pub fn sign_from_seed(c: &Consts24, address_seed: &[u8; 48], dig: &Word12) -> Signature {
    let kpr = keypair_from_seed(c, address_seed);
    let digits = crate::digest_w24::message_digits(c, dig);
    wots_w24::sign(c, &kpr, &digits)
}


const BECH32M_CHARSET: &[u8; 32] = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";
const BECH32M_CONST: u32 = 0x2bc8_30a3;

/// Bech32m human-readable prefix for mainnet addresses.
pub const HRP_MAINNET: &str = "spc";
/// Bech32m human-readable prefix for testnet addresses.
pub const HRP_TESTNET: &str = "tspc";
/// Bech32m human-readable prefix for regtest addresses.
pub const HRP_REGTEST: &str = "rspc";

fn bech32_polymod(values: &[u8]) -> u32 {
    const GEN: [u32; 5] = [0x3b6a_57b2, 0x2650_8e6d, 0x1ea1_19fa, 0x3d42_33dd, 0x2a14_62b3];
    let mut chk: u32 = 1;
    for &v in values {
        let top = chk >> 25;
        chk = ((chk & 0x01ff_ffff) << 5) ^ (v as u32);
        for (i, g) in GEN.iter().enumerate() {
            if (top >> i) & 1 == 1 {
                chk ^= g;
            }
        }
    }
    chk
}

fn hrp_expand(hrp: &str) -> Vec<u8> {
    let mut v: Vec<u8> = hrp.bytes().map(|c| c >> 5).collect();
    v.push(0);
    v.extend(hrp.bytes().map(|c| c & 31));
    v
}

fn convertbits(data: &[u8], from: u32, to: u32, pad: bool) -> Option<Vec<u8>> {
    let (mut acc, mut bits) = (0u32, 0u32);
    let maxv = (1u32 << to) - 1;
    let mut out = Vec::new();
    for &value in data {
        if (value as u32) >> from != 0 {
            return None;
        }
        acc = (acc << from) | (value as u32);
        bits += from;
        while bits >= to {
            bits -= to;
            out.push(((acc >> bits) & maxv) as u8);
        }
    }
    if pad {
        if bits > 0 {
            out.push(((acc << (to - bits)) & maxv) as u8);
        }
    } else if bits >= from || ((acc << (to - bits)) & maxv) != 0 {
        return None;
    }
    Some(out)
}

/// Encodes an owner word as a bech32m address with the given prefix.
pub fn encode_address(owner: &Word12, hrp: &str) -> String {
    let payload = crate::tx_wire::word_to_bytes_12(owner);
    let data = convertbits(&payload, 8, 5, true).expect("8->5 with pad never fails");
    let mut values = hrp_expand(hrp);
    values.extend_from_slice(&data);
    values.extend_from_slice(&[0u8; 6]);
    let pm = bech32_polymod(&values) ^ BECH32M_CONST;
    let checksum: Vec<u8> = (0..6).map(|i| ((pm >> (5 * (5 - i))) & 31) as u8).collect();
    let mut s = String::with_capacity(hrp.len() + 1 + data.len() + 6);
    s.push_str(hrp);
    s.push('1');
    for &b in data.iter().chain(checksum.iter()) {
        s.push(BECH32M_CHARSET[b as usize] as char);
    }
    s
}

/// Decodes a bech32m address into its prefix and owner word; None if invalid.
pub fn decode_address(addr: &str) -> Option<(String, Word12)> {
    if addr.bytes().any(|c| c < 33 || c > 126) {
        return None;
    }
    let lower = addr.to_ascii_lowercase();
    if addr != lower && addr != addr.to_ascii_uppercase() {
        return None;
    }
    let pos = lower.rfind('1')?;
    if pos == 0 || pos + 7 > lower.len() {
        return None;
    }
    let hrp = &lower[..pos];
    let mut data = Vec::new();
    for c in lower[pos + 1..].bytes() {
        let v = BECH32M_CHARSET.iter().position(|&x| x == c)? as u8;
        data.push(v);
    }
    let mut values = hrp_expand(hrp);
    values.extend_from_slice(&data);
    if bech32_polymod(&values) != BECH32M_CONST {
        return None;
    }
    let payload = convertbits(&data[..data.len() - 6], 5, 8, false)?;
    let bytes: [u8; 48] = payload.try_into().ok()?;
    let owner = crate::tx_wire::word_from_bytes_checked_12(&bytes)?;
    Some((hrp.to_string(), owner))
}

#[cfg(test)]
mod bech32_tests {
    use super::*;

    fn encode_bech32m(hrp: &str, data: &[u8]) -> String {
        let mut values = hrp_expand(hrp);
        values.extend_from_slice(data);
        values.extend_from_slice(&[0u8; 6]);
        let pm = bech32_polymod(&values) ^ BECH32M_CONST;
        let checksum: Vec<u8> = (0..6).map(|i| ((pm >> (5 * (5 - i))) & 31) as u8).collect();
        let mut s = String::from(hrp);
        s.push('1');
        for &b in data.iter().chain(checksum.iter()) {
            s.push(BECH32M_CHARSET[b as usize] as char);
        }
        s
    }

    #[test]
    fn bip350_canonical_vectors() {
        assert_eq!(encode_bech32m("a", &[]), "a1lqfn3a");
        assert_eq!(encode_bech32m("?", &[]), "?1v759aa");
    }

    #[test]
    fn address_roundtrip_and_canonicalization() {
        let c = Consts24::frozen();
        let addr_seed = derive_address_seed(&c, &[0x11u8; 64], 0, 0, 0);
        let owner = keypair_from_seed(&c, &addr_seed).owner;
        let a = encode_address(&owner, HRP_MAINNET);
        assert!(a.starts_with("spc1"));
        let (hrp, back) = decode_address(&a).expect("decodes");
        assert_eq!(hrp, "spc");
        assert_eq!(back, owner, "round-trip preserves the owner");
        let mut bad: Vec<char> = a.chars().collect();
        let i = a.len() - 8;
        bad[i] = if bad[i] == 'q' { 'p' } else { 'q' };
        assert!(decode_address(&bad.into_iter().collect::<String>()).is_none(), "bad checksum rejected");
    }

    #[test]
    fn seed_to_sign_verify_roundtrip_w24() {
        let c = Consts24::frozen();
        let addr_seed = derive_address_seed(&c, &[0x11u8; 64], 0, 0, 0);
        assert_eq!(addr_seed.len(), 48, "address_seed is a 48-byte (12-limb) Word12");
        let kpr = keypair_from_seed(&c, &addr_seed);
        let owner = decode_address(&encode_address(&kpr.owner, HRP_MAINNET)).unwrap().1;
        assert_eq!(owner, kpr.owner);
        let dig: Word12 = core::array::from_fn(|i| F::new((i as u32) * 13 + 7));
        let sig = sign_from_seed(&c, &addr_seed, &dig);
        let digits = crate::digest_w24::message_digits(&c, &dig);
        assert!(wots_w24::verify(&c, &owner, &sig, &digits), "wallet signature verifies at 12-limb");
    }
}
