//! Data model over the frozen Poseidon2 hash: amount packing and consensus commitments.
//! An amount below 2^32 is carried as two 16-bit limbs of a Word, because a KoalaBear element is
//! 31 bits and cannot hold it. A coin commitment is h2(h2(amount, owner), salt). The file also
//! holds the domain tags and derivations for bridge roots, mint commitments, released coins and
//! coinbase salts, in both the 8-limb and the 12-limb (width-24) forms.

use p3_field::AbstractField;
use crate::poseidon2::{hash_two, Consts, Word, F, N};

pub const AMOUNT_LIMB_BITS: usize = 16;
pub const A_MAX: u64 = (1u64 << 32) - 1;

/// Packs an amount into limbs 0 and 1 as 16-bit halves; panics above A_MAX instead of truncating.
pub fn amount_word(amount: u64) -> Word {
    assert!(amount <= A_MAX, "amount exceeds A_MAX (2^32-1)");
    let lo = amount & ((1 << AMOUNT_LIMB_BITS) - 1);
    let hi = (amount >> AMOUNT_LIMB_BITS) & ((1 << AMOUNT_LIMB_BITS) - 1);
    let mut w = [F::zero(); N];
    w[0] = F::new(lo as u32);
    w[1] = F::new(hi as u32);
    w
}

/// Coin commitment h2(h2(amount_word(a), owner), salt) over 8-limb Words.
pub fn commitment_of(c: &Consts, amount: u64, owner: &Word, salt: &Word) -> Word {
    let inner = hash_two(c, &amount_word(amount), owner);
    hash_two(c, &inner, salt)
}


/// Same 2-limb amount packing as amount_word, into a 12-limb Word.
pub fn amount_word_12(amount: u64) -> crate::poseidon2_w24::Word12 {
    assert!(amount <= A_MAX, "amount exceeds A_MAX (2^32-1)");
    let lo = amount & ((1 << AMOUNT_LIMB_BITS) - 1);
    let hi = (amount >> AMOUNT_LIMB_BITS) & ((1 << AMOUNT_LIMB_BITS) - 1);
    let mut w = [F::zero(); crate::poseidon2_w24::N2];
    w[0] = F::new(lo as u32);
    w[1] = F::new(hi as u32);
    w
}

const _: () = assert!(
    crate::state_machine::MAX_RELEASE_AMOUNT <= A_MAX,
    "MAX_RELEASE_AMOUNT must fit in amount_word_12 (<= A_MAX)"
);

/// Coin commitment h2(h2(amount, owner), salt) over 12-limb Words.
pub fn commitment_of_12(
    c: &crate::poseidon2_w24::Consts24,
    amount: u64,
    owner: &crate::poseidon2_w24::Word12,
    salt: &crate::poseidon2_w24::Word12,
) -> crate::poseidon2_w24::Word12 {
    let inner = crate::poseidon2_w24::hash_two_n12(c, &amount_word_12(amount), owner);
    crate::poseidon2_w24::hash_two_n12(c, &inner, salt)
}


pub const DOM_BRIDGE_ROOT: u32 = 0x4252_4F54;
// spec: def:mintcommit
pub const DOM_BRIDGE_MINT: u32 = 0x424D_4E54;

// spec: def:bridgeroot
/// Bridge root: registry and nullifier roots hashed, domain-tagged, then bound to the op digest.
pub fn bridge_root_12(
    c: &crate::poseidon2_w24::Consts24,
    registry_root: &crate::poseidon2_w24::Word12,
    nullifier_root: &crate::poseidon2_w24::Word12,
    bridge_op_digest: &crate::poseidon2_w24::Word12,
) -> crate::poseidon2_w24::Word12 {
    let inner = crate::poseidon2_w24::hash_two_n12(c, registry_root, nullifier_root);
    let mut dom = [F::zero(); crate::poseidon2_w24::N2];
    dom[0] = F::new(DOM_BRIDGE_ROOT);
    let state = crate::poseidon2_w24::hash_two_n12(c, &inner, &dom);
    crate::poseidon2_w24::hash_two_n12(c, &state, bridge_op_digest)
}


// spec: def:mintcommit, def:registry

/// Word [DOM_BRIDGE_MINT, mint_selector, 0...]; the selector must be a canonical field element.
pub fn token_struct_12(mint_selector: u32) -> crate::poseidon2_w24::Word12 {
    // spec: def:word
    assert!(mint_selector < crate::tx_wire::P, "mint_selector must be < p (a mint_selector >= p is a non-canonical Word, spec-rejected)");
    let mut w = [F::zero(); crate::poseidon2_w24::N2];
    w[0] = F::new(DOM_BRIDGE_MINT);
    w[1] = F::new(mint_selector);
    w
}
// spec: def:registry
/// Token identity: hash of the mint-selector word with the source chain id.
pub fn token_word_12(
    c: &crate::poseidon2_w24::Consts24,
    mint_selector: u32,
    chain_id: &crate::poseidon2_w24::Word12,
) -> crate::poseidon2_w24::Word12 {
    crate::poseidon2_w24::hash_two_n12(c, &token_struct_12(mint_selector), chain_id)
}
/// Mint commitment over token word, destination and nonce.
pub fn mint_commitment_12(
    c: &crate::poseidon2_w24::Consts24,
    mint_selector: u32,
    chain_id: &crate::poseidon2_w24::Word12,
    dest: &crate::poseidon2_w24::Word12,
    nonce: &crate::poseidon2_w24::Word12,
) -> crate::poseidon2_w24::Word12 {
    let inner = crate::poseidon2_w24::hash_two_n12(c, &token_word_12(c, mint_selector, chain_id), dest);
    crate::poseidon2_w24::hash_two_n12(c, &inner, nonce)
}

// spec: def:register

// spec: def:register
pub const DOM_BRIDGE_SALT: u32 = 0x4253_4C54;
// spec: def:register
pub const DOM_BRIDGE_COIN: u32 = 0x4243_4F4E;
pub const DOM_HIST_LEAF: u32 = 0x484C_4546;
pub const DOM_HIST_NODE: u32 = 0x484E_4F44;
pub const DOM_HIST_BAG: u32 = 0x4842_4147;

// spec: def:release
#[inline]
fn dom_word_12(tag: u32) -> crate::poseidon2_w24::Word12 {
    let mut w = [F::zero(); crate::poseidon2_w24::N2];
    w[0] = F::new(tag);
    w
}
/// Salt of a bridge-released coin, derived from the nullifier and a domain tag.
pub fn bridge_derived_salt_12(c: &crate::poseidon2_w24::Consts24, nf: &crate::poseidon2_w24::Word12) -> crate::poseidon2_w24::Word12 {
    crate::poseidon2_w24::hash_two_n12(c, nf, &dom_word_12(DOM_BRIDGE_SALT))
}
// spec: def:release
/// Commitment of the coin a bridge release creates for the destination owner.
pub fn bridge_released_coin_12(
    c: &crate::poseidon2_w24::Consts24,
    net_amount: u64,
    dest_owner: &crate::poseidon2_w24::Word12,
    nf: &crate::poseidon2_w24::Word12,
) -> crate::poseidon2_w24::Word12 {
    let s = bridge_derived_salt_12(c, nf);
    commitment_of_12(c, net_amount, dest_owner, &s)
}


/// Coinbase output salt: hash of the block height and the output index.
pub fn coinbase_salt_12(c: &crate::poseidon2_w24::Consts24, height: u64, index: u64) -> crate::poseidon2_w24::Word12 {
    let mut hw = crate::poseidon2_w24::ZERO12; hw[0] = F::new(height as u32);
    let mut iw = crate::poseidon2_w24::ZERO12; iw[0] = F::new(index as u32);
    crate::poseidon2_w24::hash_two_n12(c, &hw, &iw)
}
