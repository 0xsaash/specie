//! Width-24 coinbase maturity ring: a per-network Merkle tree of 2^depth slots with root Q.
//! A block's coinbase commitments enter the ring, not the state tree, and mature into the state tree
//! 2^depth blocks later when their slot is popped. Slot i = height mod 2^depth.
//! A slot leaf is h2(c0, c1) over its (at most two) commitments, padding missing ones with zero, so
//! the leaf determines the number of coinbase outputs. Mainnet depth is 7 (128 slots); regtest uses 3.
//! Every hash is the width-24 Poseidon2 two-to-one hash over 12-limb words (372-bit digests).
//! Test/oracle implementation of the ring rules (spec def:ring).

use crate::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};

/// Mainnet ring depth: 7, giving 128 slots and a coinbase maturity of 128 blocks.
pub const RING_DEPTH: usize = 7;
pub const RING_SLOTS: usize = 1 << RING_DEPTH;

#[derive(Clone)]
pub struct CoinbaseRing {
    c: Consts24,
    depth: usize,
    data: Vec<Vec<Word12>>,
}

impl CoinbaseRing {
    /// Creates an empty ring at the mainnet depth.
    pub fn new(c: Consts24) -> Self {
        Self::new_with_depth(c, RING_DEPTH)
    }
    /// Creates an empty ring with 2^depth slots; depth must be in [1, 32].
    pub fn new_with_depth(c: Consts24, depth: usize) -> Self {
        // spec: def:ring
        assert!((1..=32).contains(&depth), "coinbase-ring depth {depth} outside the consensus range [1, 32] (spec def:ring)");
        Self { c, depth, data: vec![Vec::new(); 1 << depth] }
    }

    /// Returns the ring's Merkle depth.
    pub fn depth(&self) -> usize { self.depth }
    /// Returns the slot count, equal to the coinbase maturity in blocks.
    pub fn slots(&self) -> usize { 1 << self.depth }
    /// Returns the slot a block at this height occupies: height mod slots.
    pub fn slot_of(&self, height: u64) -> usize { (height % self.slots() as u64) as usize }

    /// Slot leaf h2(c0, c1) with missing commitments as zero; panics above MAXCB commitments.
    pub fn leaf_of(c: &Consts24, items: &[Word12]) -> Word12 {
        assert!(
            items.len() <= crate::state_machine::MAXCB,
            "ring slot holds at most MAXCB = {} coinbase commitments, got {}",
            crate::state_machine::MAXCB,
            items.len()
        );
        let c0 = items.first().copied().unwrap_or(ZERO12);
        let c1 = items.get(1).copied().unwrap_or(ZERO12);
        hash_two_n12(c, &c0, &c1)
    }
    pub fn leaf(&self, i: usize) -> Word12 { Self::leaf_of(&self.c, &self.data[i]) }
    pub fn slot(&self, i: usize) -> &[Word12] { &self.data[i] }

    /// Stores this block's coinbase commitments in slot i.
    pub fn push(&mut self, i: usize, coins: &[Word12]) { self.data[i] = coins.to_vec(); }
    /// Removes and returns the matured commitments in slot i, leaving it empty.
    pub fn pop(&mut self, i: usize) -> Vec<Word12> { std::mem::take(&mut self.data[i]) }

    /// Returns the ring root Q, a balanced fold over all slot leaves.
    pub fn root(&self) -> Word12 {
        let mut level: Vec<Word12> = (0..self.slots()).map(|i| self.leaf(i)).collect();
        while level.len() > 1 {
            level = level.chunks(2).map(|p| hash_two_n12(&self.c, &p[0], &p[1])).collect();
        }
        level[0]
    }

    /// Returns the sibling path for slot i, ordered from leaf to root.
    pub fn path(&self, i: usize) -> Vec<Word12> {
        let mut level: Vec<Word12> = (0..self.slots()).map(|j| self.leaf(j)).collect();
        let (mut idx, mut sibs) = (i, Vec::with_capacity(self.depth));
        while level.len() > 1 {
            sibs.push(level[idx ^ 1]);
            level = level.chunks(2).map(|p| hash_two_n12(&self.c, &p[0], &p[1])).collect();
            idx >>= 1;
        }
        sibs
    }

    /// Returns the path bits of slot index i, least significant first.
    pub fn key_bits(&self, i: usize) -> Vec<bool> { (0..self.depth).map(|l| (i >> l) & 1 == 1).collect() }
}

/// Returns the root of the empty ring at mainnet depth.
pub fn q_genesis(c: &Consts24) -> Word12 { CoinbaseRing::new(c.clone()).root() }
/// Returns the root of the empty ring at the given depth.
pub fn q_genesis_at(c: &Consts24, depth: usize) -> Word12 { CoinbaseRing::new_with_depth(c.clone(), depth).root() }
