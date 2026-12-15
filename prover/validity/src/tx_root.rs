//! txRoot: a Poseidon2 Merkle root over a block's per-transaction digests dig(tx), in block order.
//! dig(tx) folds the transaction's version, input and output counts, fee, expiry and every input and
//! output commitment, so txRoot commits to the transaction set including its boundaries and amounts.
//! Node: h2(h2(left, right), [DOM_TXROOT, height, index, 0^9]). The leaves are padded to a power of two
//! with h2(0, 0); an empty block roots to that pad leaf.
//! Reference construction only: no consensus path uses it, since the payload binding is a SHA-256 root.

use crate::poseidon2::F;
use crate::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};

/// Domain tag (ASCII TXRO) mixed into every txRoot internal node.
pub const DOM_TXROOT: u32 = 0x5458_524F;

/// Internal node; height is the children's level (0 = leaves), index the parent's position.
pub fn node_12(c: &Consts24, left: &Word12, right: &Word12, height: u32, index: u32) -> Word12 {
    let inner = hash_two_n12(c, left, right);
    let mut tweak = ZERO12;
    tweak[0] = F::new(DOM_TXROOT);
    tweak[1] = F::new(height);
    tweak[2] = F::new(index);
    hash_two_n12(c, &inner, &tweak)
}

/// Returns the padding leaf h2(0, 0), distinct from the empty-tree sentinel.
pub fn pad_leaf_12(c: &Consts24) -> Word12 {
    hash_two_n12(c, &ZERO12, &ZERO12)
}

/// Computes txRoot over the per-transaction digests, padding with the standard pad leaf.
pub fn tx_root_12(c: &Consts24, digs: &[Word12]) -> Word12 {
    tx_root_12_with_pad(c, digs, pad_leaf_12(c))
}

/// Like tx_root_12 but with an explicit padding leaf, for pinning the pad in tests.
pub fn tx_root_12_with_pad(c: &Consts24, digs: &[Word12], pad: Word12) -> Word12 {
    let mut level: Vec<Word12> = digs.to_vec();
    if level.is_empty() {
        return pad;
    }
    let mut n = 1usize;
    while n < level.len() {
        n <<= 1;
    }
    level.resize(n, pad);
    let mut height = 0u32;
    while level.len() > 1 {
        level = (0..level.len() / 2)
            .map(|j| node_12(c, &level[2 * j], &level[2 * j + 1], height, j as u32))
            .collect();
        height += 1;
    }
    level[0]
}
