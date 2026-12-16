//! Reference (test/oracle) width-24 bridge registry (def:registry): a depth-30 sorted indexed Merkle
//! tree keyed by `chain_id`, committed as `registryRoot`. Every hash is `hash_two_n12` over 12-limb
//! `Word12` digests. A leaf binds the immutable key `chain_id` to a mutable payload:
//!
//!   aux     = [DOM_REGISTRY, mono_lo, mono_hi, bal0, bal1, bal2, bal3, 0,0,0,0,0]
//!   mutable = h2_12(anchor_state, aux)
//!   leaf    = h2_12( h2_12(chain_id, mutable), h2_12(next_value, [next_index, 0^11]) )
//!
//! `mono` is two 16-bit limbs and `balance` four 16-bit limbs. The tree has a sentinel seed, low-leaf
//! non-membership, a +inf successor, in-place update ops and a reversible per-block journal.

use std::collections::BTreeMap;

use p3_field::AbstractField;

use crate::nullifier_w24::{is_infinity_12, limb0_12, word_eq_12, word_lt_12};
use crate::poseidon2::F;
use crate::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};


/// Tree depth: 2^30 leaf slots.
pub const DEPTH: usize = 30;
/// Domain tag (ASCII "REGI") in the mutable-state word.
pub const DOM_REGISTRY: u32 = 0x5245_4749;


/// Maximum bridge operations (lock, register, or release) in one block.
pub const MAX_BRIDGE_PROOFS: u32 = 32;

// spec: def:relayedextra
/// Maximum independent batch release proofs (Pi_meta) in one block.
pub const MAX_RELEASE_BATCHES: u32 = 4;

/// Total bridge operations in a block: locks + registers + releases.
pub fn bridge_op_count(locks: usize, registers: usize, releases: usize) -> usize {
    locks + registers + releases
}

/// True iff the op counts are within the per-block ceiling K.
pub fn within_bridge_op_ceiling(locks: usize, registers: usize, releases: usize) -> bool {
    bridge_op_count(locks, registers, releases) <= MAX_BRIDGE_PROOFS as usize
}

/// True iff the batch-proof count is within MAX_RELEASE_BATCHES.
pub fn within_release_batch_ceiling(n_batches: usize) -> bool {
    n_batches <= MAX_RELEASE_BATCHES as usize
}

/// Number of committed anchor heads a release may be accepted against; 1 means strict equality.
pub const ANCHOR_WINDOW_LAUNCH: u32 = 1;

#[inline]
fn zero() -> Word12 {
    ZERO12
}

/// A registered chain: sorted key, mutable state, and forward pointer to the next key.
#[derive(Clone, Debug)]
pub struct Entry {
    pub chain_id: Word12,
    pub anchor_state: Word12,
    pub mono: u32,
    pub balance: u64,
    pub next_index: u64,
    pub next_value: Word12,
}

// spec: def:amounts, def:registry
/// Mutable-state tail word: DOM_REGISTRY, 2 limbs of mono, 4 limbs of balance, 5 zeros.
pub fn aux_word(mono: u32, balance: u64) -> Word12 {
    let mut w = zero();
    w[0] = F::from_canonical_u32(DOM_REGISTRY);
    w[1] = F::from_canonical_u32(mono & 0xFFFF);
    w[2] = F::from_canonical_u32((mono >> 16) & 0xFFFF);
    for i in 0..4 {
        w[3 + i] = F::from_canonical_u32(((balance >> (16 * i)) & 0xFFFF) as u32);
    }
    w
}

/// Mutable-state hash h2_12(anchor_state, aux).
pub fn mutable(c: &Consts24, anchor_state: &Word12, mono: u32, balance: u64) -> Word12 {
    hash_two_n12(c, anchor_state, &aux_word(mono, balance))
}

/// Full leaf hash of a registry entry.
pub fn leaf_hash(c: &Consts24, e: &Entry) -> Word12 {
    let vslot = hash_two_n12(c, &e.chain_id, &mutable(c, &e.anchor_state, e.mono, e.balance));
    let ptr = hash_two_n12(c, &e.next_value, &limb0_12(e.next_index as u32));
    hash_two_n12(c, &vslot, &ptr)
}

/// Empty-subtree roots: z[0] is the empty leaf, z[k+1] = h2_12(z[k], z[k]).
pub fn zero_ladder(c: &Consts24) -> [Word12; DEPTH + 1] {
    let mut z = [zero(); DEPTH + 1];
    for k in 0..DEPTH {
        z[k + 1] = hash_two_n12(c, &z[k], &z[k]);
    }
    z
}

fn subtree_root(c: &Consts24, occ: &[(u64, Word12)], level: usize, z: &[Word12; DEPTH + 1]) -> Word12 {
    if occ.is_empty() {
        return z[level];
    }
    if level == 0 {
        return occ[0].1;
    }
    let bit = level - 1;
    let mut left = Vec::new();
    let mut right = Vec::new();
    for &(idx, val) in occ {
        if (idx >> bit) & 1 == 0 {
            left.push((idx, val));
        } else {
            right.push((idx, val));
        }
    }
    hash_two_n12(c, &subtree_root(c, &left, level - 1, z), &subtree_root(c, &right, level - 1, z))
}

// spec: rule:reorg
/// One reversible mutation, the unit of the per-block journal (rule:reorg).
#[derive(Clone, Debug)]
pub enum Undo {
    Register { new_index: u64, low_index: u64, low_prev_next_index: u64, low_prev_next_value: Word12 },
    Update { index: u64, prev_anchor_state: Word12, prev_mono: u32, prev_balance: u64 },
}

/// Reasons a registry mutation is rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegistryError {
    DuplicateRegistration,
    NotRegistered,
    ReserveUnderflow,
    NonMonotone,
    RegistryFull,
}

/// The reference registry: sentinel plus registered leaves, high-water mark and journal.
#[derive(Clone)]
pub struct Registry {
    pub leaves: BTreeMap<u64, Entry>,
    pub h: u64,
    pub journal: Vec<Undo>,
}

impl Default for Registry {
    fn default() -> Self {
        Self::seeded()
    }
}

impl Registry {
    /// Genesis state: index 0 holds the sentinel covering [0, inf); high-water mark 1.
    pub fn seeded() -> Self {
        let mut leaves = BTreeMap::new();
        leaves.insert(
            0,
            Entry { chain_id: zero(), anchor_state: zero(), mono: 0, balance: 0, next_index: 0, next_value: zero() },
        );
        Registry { leaves, h: 1, journal: Vec::new() }
    }

    fn occupied(&self, c: &Consts24) -> Vec<(u64, Word12)> {
        self.leaves.iter().map(|(&i, e)| (i, leaf_hash(c, e))).collect()
    }

    pub fn root(&self, c: &Consts24) -> Word12 {
        let z = zero_ladder(c);
        subtree_root(c, &self.occupied(c), DEPTH, &z)
    }

    /// Bottom-up authentication path (30 siblings) for `index`.
    pub fn path(&self, c: &Consts24, index: u64) -> Vec<Word12> {
        let z = zero_ladder(c);
        let occ = self.occupied(c);
        let mut sibs = Vec::with_capacity(DEPTH);
        for level in 0..DEPTH {
            let want_hi = index >> (level + 1);
            let ibit = (index >> level) & 1;
            let sib: Vec<(u64, Word12)> = occ
                .iter()
                .cloned()
                .filter(|(j, _)| (j >> (level + 1)) == want_hi && ((j >> level) & 1) != ibit)
                .collect();
            sibs.push(subtree_root(c, &sib, level, &z));
        }
        sibs
    }

    /// Index of the low leaf covering `chain_id`, i.e. key_low < chain_id < key_next.
    pub fn low_leaf(&self, chain_id: &Word12) -> u64 {
        for (&i, e) in &self.leaves {
            let below = word_lt_12(&e.chain_id, chain_id);
            let above = is_infinity_12(&e.next_value) || word_lt_12(chain_id, &e.next_value);
            if below && above {
                return i;
            }
        }
        unreachable!("indexed MT invariant: the sorted list always covers every key")
    }

    /// Index of the leaf storing `chain_id`, if registered (skips sentinel leaf 0).
    pub fn index_of(&self, chain_id: &Word12) -> Option<u64> {
        self.leaves.iter().find(|(i, e)| **i != 0 && word_eq_12(&e.chain_id, chain_id)).map(|(&i, _)| i)
    }

    /// True iff `chain_id` is registered.
    pub fn contains(&self, chain_id: &Word12) -> bool {
        self.index_of(chain_id).is_some()
    }

    /// The committed `(anchor_state, mono)` of a registered chain, if any.
    pub fn anchor(&self, chain_id: &Word12) -> Option<(Word12, u32)> {
        self.index_of(chain_id).map(|i| (self.leaves[&i].anchor_state, self.leaves[&i].mono))
    }

    /// The reserve balance of a chain; 0 if unregistered.
    pub fn balance(&self, chain_id: &Word12) -> u64 {
        self.index_of(chain_id).map_or(0, |i| self.leaves[&i].balance)
    }

    /// Splices in a new chain with mono 0 and balance 0; Err if zero, already registered or full.
    pub fn register(&mut self, chain_id: &Word12, anchor_genesis: &Word12) -> Result<u64, RegistryError> {
        if word_eq_12(chain_id, &ZERO12) || self.contains(chain_id) {
            return Err(RegistryError::DuplicateRegistration);
        }
        if self.h >= (1u64 << DEPTH) {
            return Err(RegistryError::RegistryFull);
        }
        let low = self.low_leaf(chain_id);
        let low_leaf = self.leaves[&low].clone();
        let j = self.h;
        self.h += 1;
        self.leaves.insert(
            j,
            Entry {
                chain_id: *chain_id,
                anchor_state: *anchor_genesis,
                mono: 0,
                balance: 0,
                next_index: low_leaf.next_index,
                next_value: low_leaf.next_value,
            },
        );
        let lm = self.leaves.get_mut(&low).unwrap();
        lm.next_index = j;
        lm.next_value = *chain_id;
        self.journal.push(Undo::Register {
            new_index: j,
            low_index: low,
            low_prev_next_index: low_leaf.next_index,
            low_prev_next_value: low_leaf.next_value,
        });
        Ok(j)
    }

    fn update<Fm>(&mut self, chain_id: &Word12, f: Fm) -> Result<(), RegistryError>
    where
        Fm: FnOnce(&mut Entry) -> Result<(), RegistryError>,
    {
        let i = self.index_of(chain_id).ok_or(RegistryError::NotRegistered)?;
        let e = &self.leaves[&i];
        let undo = Undo::Update { index: i, prev_anchor_state: e.anchor_state, prev_mono: e.mono, prev_balance: e.balance };
        let mut scratch = e.clone();
        f(&mut scratch)?;
        *self.leaves.get_mut(&i).unwrap() = scratch;
        self.journal.push(undo);
        Ok(())
    }

    // Primitive only: block-level releases and registrations must go through the block applicators
    // (`bridge_release::apply_releases_12`), which enforce aggregate balance, ordering and atomicity.
    /// Adds `amount` to a registered chain's reserve (bridge lock).
    pub fn credit(&mut self, chain_id: &Word12, amount: u64) -> Result<(), RegistryError> {
        self.update(chain_id, |e| {
            e.balance = e.balance.checked_add(amount).expect("registry balance overflows u64");
            Ok(())
        })
    }

    /// Subtracts `amount` from a chain's reserve (bridge release); Err on underflow.
    pub fn debit(&mut self, chain_id: &Word12, amount: u64) -> Result<(), RegistryError> {
        self.update(chain_id, |e| {
            if amount > e.balance {
                return Err(RegistryError::ReserveUnderflow);
            }
            e.balance -= amount;
            Ok(())
        })
    }

    /// Sets the anchor state and mono; requires new_mono strictly greater than the current.
    pub fn advance(&mut self, chain_id: &Word12, new_anchor_state: &Word12, new_mono: u32) -> Result<(), RegistryError> {
        self.update(chain_id, |e| {
            if new_mono <= e.mono {
                return Err(RegistryError::NonMonotone);
            }
            e.anchor_state = *new_anchor_state;
            e.mono = new_mono;
            Ok(())
        })
    }

    /// Journal position to pass to `revert_to` to disconnect later mutations.
    pub fn checkpoint(&self) -> usize {
        self.journal.len()
    }

    /// Undoes the most recent mutation exactly; false if the journal is empty.
    pub fn revert_last(&mut self) -> bool {
        let Some(u) = self.journal.pop() else { return false };
        match u {
            Undo::Register { new_index, low_index, low_prev_next_index, low_prev_next_value } => {
                self.leaves.remove(&new_index);
                let lm = self.leaves.get_mut(&low_index).expect("low leaf present");
                lm.next_index = low_prev_next_index;
                lm.next_value = low_prev_next_value;
                self.h = new_index;
            }
            Undo::Update { index, prev_anchor_state, prev_mono, prev_balance } => {
                let e = self.leaves.get_mut(&index).expect("updated leaf present");
                e.anchor_state = prev_anchor_state;
                e.mono = prev_mono;
                e.balance = prev_balance;
            }
        }
        true
    }

    // spec: rule:reorg
    pub fn revert_to(&mut self, checkpoint: usize) {
        while self.journal.len() > checkpoint {
            self.revert_last();
        }
    }
}

pub use crate::poseidon2_w24::hexw;

pub fn word_of(x: u32) -> Word12 {
    limb0_12(x)
}

pub fn kat_json(c: &Consts24, spec_version: &str, chain_id_kat: &str) -> String {
    let quote = |w: &Word12| format!("\"{}\"", hexw(w));
    let path_json = |p: &[Word12]| -> String {
        let items: Vec<String> = p.iter().map(quote).collect();
        format!("[{}]", items.join(","))
    };

    let mut t = Registry::seeded();
    let genesis_root = t.root(c);
    let sentinel_leaf = leaf_hash(c, &t.leaves[&0]);

    let reg_seq: [(&str, u32, u32); 3] = [
        ("register_first_low_is_sentinel", 10, 0xA0),
        ("register_tail_append", 30, 0xB0),
        ("register_interior_splice", 20, 0xC0),
    ];
    let mut regs: Vec<String> = Vec::new();
    for (name, cid, ag) in reg_seq {
        let chain_id = word_of(cid);
        let anchor_genesis = word_of(ag);
        let pre_root = t.root(c);
        let low = t.low_leaf(&chain_id);
        let low_leaf = t.leaves[&low].clone();
        let low_path = t.path(c, low);
        let new_index = t.register(&chain_id, &anchor_genesis).expect("valid registration");
        let post_root = t.root(c);
        regs.push(format!(
            "    {{ \"name\": \"{name}\", \"chain_id\": {cid}, \"anchor_genesis\": {ag}, \"pre_root\": {pre}, \"low_leaf\": {{ \"index\": {low}, \"chain_id\": {lcid}, \"next_index\": {lni}, \"next_value\": {lnv} }}, \"low_leaf_path\": {path}, \"new_index\": {ni}, \"post_root\": {post} }}",
            cid = quote(&chain_id), ag = quote(&anchor_genesis), pre = quote(&pre_root),
            low = low, lcid = quote(&low_leaf.chain_id), lni = low_leaf.next_index, lnv = quote(&low_leaf.next_value),
            path = path_json(&low_path),
            ni = new_index, post = quote(&post_root),
        ));
    }

    let pre_dup_root = t.root(c);
    let dup_chain = word_of(10);
    let dup_rejects = t.register(&dup_chain, &word_of(0xFF)).is_err();
    let dup_root_unchanged = word_eq_12(&pre_dup_root, &t.root(c));

    let lock_pre = t.root(c);
    t.credit(&word_of(20), 5000).expect("registered chain lock");
    let lock_post = t.root(c);
    let bal20 = t.balance(&word_of(20));

    let adv_pre = t.root(c);
    t.advance(&word_of(30), &word_of(0xD0), 7).expect("monotone advance");
    let adv_post = t.root(c);
    let (anchor30, mono30) = t.anchor(&word_of(30)).unwrap();

    let nonmono_rejects = t.advance(&word_of(30), &word_of(0xD1), 7).is_err();

    let trip_tip = t.root(c);
    let cp = t.checkpoint();
    t.register(&word_of(25), &word_of(0xE0)).unwrap();
    t.credit(&word_of(10), 999).unwrap();
    t.advance(&word_of(20), &word_of(0xE1), 3).unwrap();
    let trip_mid = t.root(c);
    t.revert_to(cp);
    let trip_back = t.root(c);
    let trip_root_exact = word_eq_12(&trip_back, &trip_tip);

    format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"depth\": {depth},\n  \"digest_width\": 24,\n  \"digest_limbs\": 12,\n  \"dom_registry\": \"0x52454749\",\n  \"empty_leaf\": \"{empty}\",\n  \"r_genesis\": \"{rgen}\",\n  \"sentinel_leaf\": {sentinel},\n  \"genesis_root\": {genesis},\n  \"genesis_root_is_not_r_genesis\": true,\n  \"registrations\": [\n{regs}\n  ],\n  \"duplicate\": {{ \"name\": \"duplicate_rejects\", \"chain_id\": {dcid}, \"rejects\": {drej}, \"root_unchanged\": {druc} }},\n  \"lock\": {{ \"name\": \"in_place_lock\", \"chain_id\": 20, \"amount\": 5000, \"balance_after\": {bal}, \"pre_root\": {lpre}, \"post_root\": {lpost} }},\n  \"advance\": {{ \"name\": \"in_place_advance\", \"chain_id\": 30, \"anchor_state\": {a30}, \"mono_after\": {m30}, \"pre_root\": {apre}, \"post_root\": {apost}, \"non_monotone_rejects\": {nmr} }},\n  \"root_trip\": {{ \"tip\": {tip}, \"mid\": {mid}, \"after_revert\": {back}, \"root_exact\": {exact} }},\n  \"chain_id_derivation\": {cidkat}\n}}\n",
        spec = spec_version,
        depth = DEPTH,
        cidkat = chain_id_kat,
        empty = hexw(&zero()),
        rgen = hexw(&zero_ladder(c)[DEPTH]),
        sentinel = quote(&sentinel_leaf),
        genesis = quote(&genesis_root),
        regs = regs.join(",\n"),
        dcid = quote(&dup_chain), drej = dup_rejects, druc = dup_root_unchanged,
        bal = bal20, lpre = quote(&lock_pre), lpost = quote(&lock_post),
        a30 = quote(&anchor30), m30 = mono30, apre = quote(&adv_pre), apost = quote(&adv_post), nmr = nonmono_rejects,
        tip = quote(&trip_tip), mid = quote(&trip_mid), back = quote(&trip_back), exact = trip_root_exact,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn genesis_root_is_not_r_genesis() {
        let c = Consts24::frozen();
        let t = Registry::seeded();
        let z = zero_ladder(&c);
        assert_ne!(t.root(&c), z[DEPTH], "sentinel-seeded registry != empty-tree R_genesis");
    }

    #[test]
    fn register_dup_and_membership() {
        let c = Consts24::frozen();
        let mut t = Registry::seeded();
        t.register(&word_of(10), &word_of(0xA0)).unwrap();
        t.register(&word_of(30), &word_of(0xB0)).unwrap();
        t.register(&word_of(20), &word_of(0xC0)).unwrap();
        assert!(t.contains(&word_of(20)));
        assert!(!t.contains(&word_of(99)));
        let r = t.root(&c);
        assert_eq!(t.register(&word_of(10), &word_of(0xFF)), Err(RegistryError::DuplicateRegistration));
        assert_eq!(t.root(&c), r);
    }

    #[test]
    fn register_at_depth_capacity_rejects_full_root_unchanged() {
        let c = Consts24::frozen();
        let mut t = Registry::seeded();
        t.register(&word_of(10), &word_of(0xA0)).unwrap();
        let r = t.root(&c);
        t.h = 1u64 << DEPTH;
        assert_eq!(t.register(&word_of(30), &word_of(0xB0)), Err(RegistryError::RegistryFull));
        assert_eq!(t.root(&c), r, "root UNCHANGED — capacity guard rejects before any splice");
    }

    #[test]
    fn balance_lock_release_underflow_and_unregistered() {
        let c = Consts24::frozen();
        let _ = c;
        let mut t = Registry::seeded();
        t.register(&word_of(7), &word_of(0)).unwrap();
        t.credit(&word_of(7), 1000).unwrap();
        assert_eq!(t.balance(&word_of(7)), 1000);
        t.credit(&word_of(7), 500).unwrap();
        t.debit(&word_of(7), 300).unwrap();
        assert_eq!(t.balance(&word_of(7)), 1200);
        assert_eq!(t.balance(&word_of(9)), 0);
        assert_eq!(t.debit(&word_of(7), 5000), Err(RegistryError::ReserveUnderflow));
        assert_eq!(t.balance(&word_of(7)), 1200);
        assert_eq!(t.credit(&word_of(9), 1), Err(RegistryError::NotRegistered));
        assert_eq!(t.debit(&word_of(9), 1), Err(RegistryError::NotRegistered));
    }

    #[test]
    fn advance_monotone_and_unregistered() {
        let c = Consts24::frozen();
        let _ = c;
        let mut t = Registry::seeded();
        t.register(&word_of(5), &word_of(0x10)).unwrap();
        assert_eq!(t.anchor(&word_of(5)), Some((word_of(0x10), 0)));
        t.advance(&word_of(5), &word_of(0x11), 3).unwrap();
        assert_eq!(t.anchor(&word_of(5)), Some((word_of(0x11), 3)));
        assert_eq!(t.advance(&word_of(5), &word_of(0x12), 3), Err(RegistryError::NonMonotone));
        assert_eq!(t.advance(&word_of(5), &word_of(0x12), 2), Err(RegistryError::NonMonotone));
        assert_eq!(t.anchor(&word_of(5)), Some((word_of(0x11), 3)));
        assert_eq!(t.advance(&word_of(8), &word_of(1), 1), Err(RegistryError::NotRegistered));
    }

    #[test]
    fn reorg_revert_is_root_exact() {
        let c = Consts24::frozen();
        let mut t = Registry::seeded();
        t.register(&word_of(10), &word_of(0xA0)).unwrap();
        t.register(&word_of(30), &word_of(0xB0)).unwrap();
        t.credit(&word_of(10), 1000).unwrap();
        let tip = t.root(&c);
        let cp = t.checkpoint();
        t.register(&word_of(20), &word_of(0xC0)).unwrap();
        t.credit(&word_of(30), 555).unwrap();
        t.advance(&word_of(10), &word_of(0xD0), 4).unwrap();
        assert_ne!(t.root(&c), tip);
        t.revert_to(cp);
        assert_eq!(t.root(&c), tip, "disconnect restores the exact prior registryRoot");
        assert!(!t.contains(&word_of(20)));
        assert_eq!(t.balance(&word_of(30)), 0);
        assert_eq!(t.anchor(&word_of(10)), Some((word_of(0xA0), 0)));
    }

    #[test]
    fn sentinel_zero_chain_is_not_registered_and_rejected() {
        let c = Consts24::frozen();
        let mut t = Registry::seeded();
        let root0 = t.root(&c);
        assert!(!t.contains(&ZERO12));
        assert_eq!(t.index_of(&ZERO12), None);
        assert_eq!(t.anchor(&ZERO12), None);
        assert_eq!(t.balance(&ZERO12), 0);
        assert_eq!(t.register(&ZERO12, &word_of(1)), Err(RegistryError::DuplicateRegistration));
        assert_eq!(t.credit(&ZERO12, 100), Err(RegistryError::NotRegistered));
        assert_eq!(t.debit(&ZERO12, 1), Err(RegistryError::NotRegistered));
        assert_eq!(t.advance(&ZERO12, &word_of(2), 1), Err(RegistryError::NotRegistered));
        assert_eq!(t.root(&c), root0, "rejected sentinel operations must leave registry root unchanged");
    }
}
