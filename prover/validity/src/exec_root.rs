//! `executionRoot` (spec def:execroot): the value the block proof binds to the header's
//! executionRoot field, so the proof commits to exactly the state operations it performed.
//! The node recomputes it from the decoded payload and rejects a mismatch.
//!
//! It is a boundary-aware Merkle-Damgard fold, not a Merkle tree:
//!   d := ZERO12; for each op in canonical order: d := h2(d, leaf_i); executionRoot := d
//! A_i is [op_type, tx_index, idx_lo, idx_hi, 0^8], except op-4 which stores gross in limbs 4-5.
//! Canonical order is matured coinbase inserts, then each transaction's deletes, inserts and
//! lock or register at that tx, then the block's releases. The block's own coinbase is excluded.
//! The Merkle helpers below are legacy and are not the executionRoot.

/// Domain tag ("EXEC") for the legacy Merkle node tweak.
pub const DOM_EXEC: u32 = 0x4558_4543;

/// Op type: delete a spent input.
pub const OP_INPUT_DELETE: u32 = 0;
/// Op type: insert a transaction output.
pub const OP_OUTPUT_INSERT: u32 = 1;
/// Op type: insert a matured coinbase.
pub const OP_COINBASE_INSERT: u32 = 2;
/// Op type: bridge lock; credits the chain's reserve and inserts no state leaf.
pub const OP_BRIDGE_LOCK_RESERVE: u32 = 3;
/// Op type: bridge release; its leaf wraps the released coin and the burn nullifier.
pub const OP_BRIDGE_RELEASE_INSERT: u32 = 4;
// spec: def:registry
/// Op type: bridge registration; its leaf wraps the chain id twice and inserts no state leaf.
pub const OP_BRIDGE_REGISTER_INSERT: u32 = 5;

pub mod exec_root_w24 {
    use super::DOM_EXEC;
    use crate::poseidon2::F;
    use crate::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};

    pub fn op_word_12(op_type: u32) -> Word12 {
        let mut a = ZERO12;
        a[0] = F::new(op_type);
        a
    }

    pub fn exec_leaf_12(c: &Consts24, op_type: u32, commitment: &Word12) -> Word12 {
        hash_two_n12(c, &op_word_12(op_type), commitment)
    }

    /// Legacy pair leaf without tx index; not for consensus paths.
    pub fn exec_leaf_pair_12(c: &Consts24, op_type: u32, a: &Word12, b: &Word12) -> Word12 {
        let pair = hash_two_n12(c, a, b);
        hash_two_n12(c, &op_word_12(op_type), &pair)
    }

    pub fn node_12(c: &Consts24, left: &Word12, right: &Word12, height: u32, index: u32) -> Word12 {
        let inner = hash_two_n12(c, left, right);
        let mut tweak = ZERO12;
        tweak[0] = F::new(DOM_EXEC);
        tweak[1] = F::new(height);
        tweak[2] = F::new(index);
        hash_two_n12(c, &inner, &tweak)
    }

    pub fn pad_leaf_12(c: &Consts24) -> Word12 { hash_two_n12(c, &ZERO12, &ZERO12) }

    pub fn exec_root_12(c: &Consts24, ops: &[(u32, Word12)]) -> Word12 {
        exec_root_12_with_pad(c, ops, pad_leaf_12(c))
    }

    pub fn exec_root_12_with_pad(c: &Consts24, ops: &[(u32, Word12)], pad: Word12) -> Word12 {
        let mut level: Vec<Word12> = ops.iter().map(|(t, com)| exec_leaf_12(c, *t, com)).collect();
        if level.is_empty() { return pad; }
        let mut n = 1usize;
        while n < level.len() { n <<= 1; }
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


    // spec: def:execroot
    /// Op structure word: op type, tx index and the 32-bit state slot split into two limbs.
    pub fn op_word_12_txbound(op_type: u32, tx_index: u32, idx: u32) -> Word12 {
        debug_assert!(matches!(op_type, 3 | 5) || idx < (1 << 30), "slot index must be < 2^30");
        debug_assert!(!matches!(op_type, 3 | 5) || idx == 0, "op-3/op-5 carry a zero slot");
        let mut a = ZERO12;
        a[0] = F::new(op_type);
        a[1] = F::new(tx_index);
        a[2] = F::new(idx & 0xFFFF);
        a[3] = F::new(idx >> 16);
        a
    }

    /// Boundary-aware op leaf: hash of the structure word and the commitment.
    pub fn exec_leaf_12_txbound(c: &Consts24, op_type: u32, tx_index: u32, idx: u32, commitment: &Word12) -> Word12 {
        hash_two_n12(c, &op_word_12_txbound(op_type, tx_index, idx), commitment)
    }

    // spec: def:execroot, sec:bridgeinexec
    /// Op-4 structure word: type, tx index, slot, and gross in two 16-bit limbs.
    pub fn op_word_12_release(tx_index: u32, idx: u32, gross: u64) -> Word12 {
        debug_assert!(idx < (1 << 30), "slot index must be < 2^30");
        debug_assert!(gross <= crate::hash::A_MAX, "gross must fit two 16-bit limbs");
        let mut a = ZERO12;
        a[0] = F::new(super::OP_BRIDGE_RELEASE_INSERT);
        a[1] = F::new(tx_index);
        a[2] = F::new(idx & 0xFFFF);
        a[3] = F::new(idx >> 16);
        a[4] = F::new((gross & 0xFFFF) as u32);
        a[5] = F::new((gross >> 16) as u32);
        a
    }

    /// Op-4 execution leaf: hash of the gross-binding structure word and the (coin, nf) pair.
    pub fn exec_leaf_12_release(c: &Consts24, tx_index: u32, idx: u32, gross: u64, pair: &Word12) -> Word12 {
        hash_two_n12(c, &op_word_12_release(tx_index, idx, gross), pair)
    }

    // Must mirror block_tx24's op-digest accumulator exactly; an empty op set is ZERO12, not the pad.
    /// The consensus executionRoot: boundary-aware op fold; empty gives ZERO12.
    pub fn exec_digest_12_txbound(c: &Consts24, ops: &[(u32, u32, u32, Word12)]) -> Word12 {
        let mut d = ZERO12;
        for (t, ti, idx, com) in ops {
            d = hash_two_n12(c, &d, &exec_leaf_12_txbound(c, *t, *ti, *idx, com));
        }
        d
    }

    /// Legacy Merkle op-table root; not the executionRoot.
    pub fn exec_root_12_txbound(c: &Consts24, ops: &[(u32, u32, u32, Word12)]) -> Word12 {
        exec_root_12_txbound_with_pad(c, ops, pad_leaf_12(c))
    }

    pub fn exec_root_12_txbound_with_pad(c: &Consts24, ops: &[(u32, u32, u32, Word12)], pad: Word12) -> Word12 {
        let mut level: Vec<Word12> = ops.iter().map(|(t, ti, idx, com)| exec_leaf_12_txbound(c, *t, *ti, *idx, com)).collect();
        if level.is_empty() { return pad; }
        let mut n = 1usize;
        while n < level.len() { n <<= 1; }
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
}
