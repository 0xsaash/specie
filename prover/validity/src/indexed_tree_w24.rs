//! Reference oracle for the index-keyed state tree (spec: State Tree chapter of the data
//! structures spec). It is the differential oracle that the C++ tree and the in-circuit AIRs are
//! checked against, not the production incremental tree; correctness and determinism come before
//! speed. The tree has DEPTH 30; leaves are Word12 commitments addressed by slot index.
//! Covers smallest-free-slot allocation with a high-water mark, deferred frees, sparse explicit
//! placement, a journal with strict-LIFO revert that moves tree, allocator and commitment map
//! together, the canonical block order (deletes first, then matured coinbase, then tx outputs),
//! and the keying-relevant rejects.

use std::collections::{BTreeMap, BTreeSet};

use p3_field::PrimeField32;

use crate::poseidon2_w24::{hash_two_n12, Consts24, Word12, N2, ZERO12};

/// Tree depth; capacity is 2^DEPTH slots.
pub const DEPTH: usize = 30;
/// Maximum number of concurrently live coins.
pub const CAPACITY: u64 = 1u64 << DEPTH;
/// Sentinel for an empty slot or leaf: the zero Word12.
pub const EMPTY: Word12 = ZERO12;

pub type CKey = [u32; N2];
/// Canonical map key of a commitment from its canonical limb residues.
pub fn ckey(w: &Word12) -> CKey {
    core::array::from_fn(|i| w[i].as_canonical_u32())
}

/// Consensus rejects relevant to keying, allocation and recorded placement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Reject {
    CommitmentIsEmpty,
    InputNotInState,
    CapacityExhausted,
    // spec: def:placement
    IndexOutOfRange,
    InputSlotMismatch,
    InputSlotConsumed,
    OutputSlotOccupied,
}


const NONE: usize = usize::MAX;

fn get_bit(index: u64, l: usize) -> bool {
    (index >> l) & 1 == 1
}

#[derive(Clone, Copy)]
struct Node {
    leaf: bool,
    height: usize,
    key: u64,
    hash: Word12,
    lo: usize,
    hi: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Case {
    NewLeaf,
    Update,
    BranchSplit,
    RemoveLast,
    SiblingLift,
    Noop,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OpStats {
    pub case: Case,
    pub puts: usize,
    pub deletes: usize,
}

/// Index-keyed sparse Merkle tree with an incremental compact arena and a naive leaf map.
#[derive(Clone)]
pub struct IndexedTree {
    c: Consts24,
    depth: usize,
    zero: Vec<Word12>,
    leaves: BTreeMap<u64, Word12>,
    arena: Vec<Node>,
    freelist: Vec<usize>,
    root_idx: usize,
}

impl IndexedTree {
    pub fn new(c: Consts24) -> Self {
        Self::with_depth(c, DEPTH)
    }
    /// Tree of a chosen depth, for differential tests at depth boundaries.
    pub fn with_depth(c: Consts24, depth: usize) -> Self {
        assert!(depth <= 63);
        let mut zero = vec![ZERO12; depth + 1];
        for k in 1..=depth {
            zero[k] = hash_two_n12(&c, &zero[k - 1], &zero[k - 1]);
        }
        Self { c, depth, zero, leaves: BTreeMap::new(), arena: Vec::new(), freelist: Vec::new(), root_idx: NONE }
    }
    pub fn depth(&self) -> usize {
        self.depth
    }

    pub fn get(&self, index: u64) -> Word12 {
        self.leaves.get(&index).copied().unwrap_or(EMPTY)
    }

    pub fn live_count(&self) -> usize {
        self.leaves.len()
    }

    fn set(&mut self, index: u64, leaf: Word12) {
        if leaf == EMPTY {
            self.remove_at(index);
        } else {
            self.insert_at(index, leaf);
        }
    }


    fn alloc(&mut self, n: Node) -> usize {
        if let Some(i) = self.freelist.pop() {
            self.arena[i] = n;
            i
        } else {
            self.arena.push(n);
            self.arena.len() - 1
        }
    }
    fn release(&mut self, i: usize) {
        self.freelist.push(i);
    }

    fn first_diff_bit(&self, a: u64, b: u64) -> i64 {
        for l in (0..self.depth).rev() {
            if get_bit(a, l) != get_bit(b, l) {
                return l as i64;
            }
        }
        -1
    }

    fn extend(&self, idx: usize, to_level: usize) -> Word12 {
        let mut h = self.arena[idx].hash;
        for l in (self.arena[idx].height + 1)..=to_level {
            let bit = l - 1;
            h = if get_bit(self.arena[idx].key, bit) {
                hash_two_n12(&self.c, &self.zero[l - 1], &h)
            } else {
                hash_two_n12(&self.c, &h, &self.zero[l - 1])
            };
        }
        h
    }
    fn rehash(&mut self, idx: usize) {
        if self.arena[idx].leaf {
            return;
        }
        let h = self.arena[idx].height;
        let (lo, hi) = (self.arena[idx].lo, self.arena[idx].hi);
        let lh = self.extend(lo, h - 1);
        let rh = self.extend(hi, h - 1);
        self.arena[idx].hash = hash_two_n12(&self.c, &lh, &rh);
    }

    /// Inserts or updates the leaf at index and returns the structural case and node delta.
    pub fn insert_at(&mut self, index: u64, commitment: Word12) -> OpStats {
        debug_assert!(commitment != EMPTY, "insert_at EMPTY — use remove_at");
        debug_assert!(index < (1u64 << self.depth), "index out of range");
        self.leaves.insert(index, commitment);

        if self.root_idx == NONE {
            self.root_idx = self.alloc(Node { leaf: true, height: 0, key: index, hash: commitment, lo: NONE, hi: NONE });
            return OpStats { case: Case::NewLeaf, puts: 1, deletes: 0 };
        }
        let mut path: Vec<usize> = Vec::new();
        let mut parent = NONE;
        let mut pside = false;
        let mut cur = self.root_idx;
        let stats = loop {
            let d = self.first_diff_bit(index, self.arena[cur].key);
            let isleaf = self.arena[cur].leaf;
            let h = self.arena[cur].height;
            if isleaf && d < 0 {
                self.arena[cur].hash = commitment;
                break OpStats { case: Case::Update, puts: 0, deletes: 0 };
            }
            if !isleaf && d < h as i64 {
                path.push(cur);
                parent = cur;
                pside = get_bit(index, h - 1);
                cur = if pside { self.arena[cur].hi } else { self.arena[cur].lo };
                continue;
            }
            let dd = d as usize;
            let nl = self.alloc(Node { leaf: true, height: 0, key: index, hash: commitment, lo: NONE, hi: NONE });
            let kside = get_bit(index, dd);
            let (lo, hi) = if kside { (cur, nl) } else { (nl, cur) };
            let bi = self.alloc(Node { leaf: false, height: dd + 1, key: index, hash: ZERO12, lo, hi });
            if parent == NONE {
                self.root_idx = bi;
            } else if pside {
                self.arena[parent].hi = bi;
            } else {
                self.arena[parent].lo = bi;
            }
            self.rehash(bi);
            break OpStats { case: Case::BranchSplit, puts: 2, deletes: 0 };
        };
        for &i in path.iter().rev() {
            self.rehash(i);
        }
        stats
    }

    /// Removes the leaf at index if present and returns the structural case and node delta.
    pub fn remove_at(&mut self, index: u64) -> OpStats {
        let was_present = self.leaves.remove(&index).is_some();
        if self.root_idx == NONE {
            return OpStats { case: Case::Noop, puts: 0, deletes: 0 };
        }
        let mut path: Vec<usize> = Vec::new();
        let mut parent = NONE;
        let mut pside = false;
        let mut cur = self.root_idx;
        while !self.arena[cur].leaf {
            path.push(cur);
            parent = cur;
            pside = get_bit(index, self.arena[cur].height - 1);
            cur = if pside { self.arena[cur].hi } else { self.arena[cur].lo };
        }
        if self.arena[cur].key != index {
            debug_assert!(!was_present, "leaves/arena disagree on index {index}");
            return OpStats { case: Case::Noop, puts: 0, deletes: 0 };
        }
        self.release(cur);
        if parent == NONE {
            self.root_idx = NONE;
            return OpStats { case: Case::RemoveLast, puts: 0, deletes: 1 };
        }
        let sib = if pside { self.arena[parent].lo } else { self.arena[parent].hi };
        path.pop();
        let gp = if path.is_empty() { NONE } else { *path.last().unwrap() };
        if gp == NONE {
            self.root_idx = sib;
        } else if get_bit(index, self.arena[gp].height - 1) {
            self.arena[gp].hi = sib;
        } else {
            self.arena[gp].lo = sib;
        }
        self.release(parent);
        for &i in path.iter().rev() {
            self.rehash(i);
        }
        OpStats { case: Case::SiblingLift, puts: 0, deletes: 2 }
    }

    pub fn root(&self) -> Word12 {
        if self.root_idx == NONE {
            self.zero[self.depth]
        } else {
            self.extend(self.root_idx, self.depth)
        }
    }


    /// Root by naive rebuild from the leaf map; the reference that root() must match.
    pub fn root_full(&self) -> Word12 {
        if self.leaves.is_empty() {
            self.zero[self.depth]
        } else {
            self.root_rec(self.depth, 0)
        }
    }
    fn root_rec(&self, level: usize, prefix: u64) -> Word12 {
        let start = prefix << level;
        let end = start + ((1u64 << level) - 1);
        if self.leaves.range(start..=end).next().is_none() {
            return self.zero[level];
        }
        if level == 0 {
            return self.get(prefix);
        }
        let lo = self.root_rec(level - 1, prefix << 1);
        let hi = self.root_rec(level - 1, (prefix << 1) | 1);
        hash_two_n12(&self.c, &lo, &hi)
    }

    /// Sibling path at index, LSB-first, computed naively from the leaves.
    pub fn path(&self, index: u64) -> Vec<Word12> {
        let mut sibs = Vec::with_capacity(self.depth);
        for level in (1..=self.depth).rev() {
            let bit = (index >> (level - 1)) & 1;
            let prefix_above = index >> level;
            let sib_prefix = (prefix_above << 1) | (1 - bit);
            sibs.push(self.root_rec(level - 1, sib_prefix));
        }
        sibs.reverse();
        sibs
    }

    pub fn path_at(&self, index: u64) -> Vec<Word12> {
        let mut sibs: Vec<Word12> = (0..self.depth).map(|l| self.zero[l]).collect();
        if self.root_idx == NONE {
            return sibs;
        }
        let mut cur = self.root_idx;
        loop {
            let node = self.arena[cur];
            let d = self.first_diff_bit(index, node.key);
            if d >= node.height as i64 {
                sibs[d as usize] = self.extend(cur, d as usize);
                break;
            }
            if node.leaf {
                break;
            }
            let h = node.height;
            let bit = get_bit(index, h - 1);
            let sib = if bit { node.lo } else { node.hi };
            sibs[h - 1] = self.extend(sib, h - 1);
            cur = if bit { node.hi } else { node.lo };
        }
        sibs
    }


    /// Checks that arena nodes reachable from the root are exactly the allocated nodes.
    pub fn check_no_orphans(&self) -> bool {
        let mut reachable = BTreeSet::new();
        let mut stack = if self.root_idx == NONE { vec![] } else { vec![self.root_idx] };
        while let Some(i) = stack.pop() {
            if !reachable.insert(i) {
                continue;
            }
            if !self.arena[i].leaf {
                stack.push(self.arena[i].lo);
                stack.push(self.arena[i].hi);
            }
        }
        let free: BTreeSet<usize> = self.freelist.iter().copied().collect();
        let live: BTreeSet<usize> = (0..self.arena.len()).filter(|i| !free.contains(i)).collect();
        reachable == live
    }
}

/// LSB-first path bits of an index, as consumed by the membership AIR.
pub fn index_bits(index: u64, depth: usize) -> Vec<bool> {
    (0..depth).map(|l| (index >> l) & 1 == 1).collect()
}

/// Verifies that leaf sits at index under root along an LSB-first sibling path.
pub fn verify_membership(c: &Consts24, leaf: &Word12, index: u64, sibs: &[Word12], root: &Word12) -> bool {
    let mut node = *leaf;
    for (l, sib) in sibs.iter().enumerate() {
        let bit = (index >> l) & 1;
        node = if bit == 0 { hash_two_n12(c, &node, sib) } else { hash_two_n12(c, sib, &node) };
    }
    &node == root
}


/// Slot allocator: free set, high-water mark, skipped holes and deferred frees.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Allocator {
    pub h: u64,
    pub free: BTreeSet<u64>,
    pub holes: BTreeMap<u64, u64>,
    pub pending: BTreeSet<u64>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Event {
    Fresh(u64),
    Recycled(u64),
    Freed(u64),
}

impl Allocator {
    /// Takes the lowest free slot, else the lowest hole, else the high-water slot.
    pub fn allocate(&mut self) -> Result<Event, Reject> {
        let f = self.free.iter().next().copied();
        let hole = self.holes.iter().next().map(|(s, e)| (*s, *e));
        let take_free = match (f, hole) { (Some(a), Some((s, _))) => a < s, (Some(_), None) => true, _ => false };
        if take_free {
            let i = f.unwrap();
            self.free.remove(&i);
            Ok(Event::Recycled(i))
        } else if let Some((s, e)) = hole {
            self.holes.remove(&s);
            if s + 1 < e { self.holes.insert(s + 1, e); }
            Ok(Event::Recycled(s))
        } else if self.h < CAPACITY {
            let i = self.h;
            self.h += 1;
            Ok(Event::Fresh(i))
        } else {
            Err(Reject::CapacityExhausted)
        }
    }
    /// The slot allocate would hand out next; None when exhausted.
    pub fn next_free(&self) -> Option<u64> {
        let f = self.free.iter().next().copied();
        let s = self.holes.keys().next().copied();
        match (f, s) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => if self.h < CAPACITY { Some(self.h) } else { None },
        }
    }
    /// Bookkeeping for a recorded write at slot i, splitting holes or moving the high-water mark.
    pub fn place_at(&mut self, i: u64) {
        assert!(i < CAPACITY, "place_at({i}): index >= CAPACITY");
        assert!(!self.pending.contains(&i), "place_at({i}): slot is pending-free (occupied in the parent state)");
        if i >= self.h {
            if i > self.h { self.holes.insert(self.h, i); }
            self.h = i + 1;
            return;
        }
        if self.free.remove(&i) { return; }
        let (s, e) = self.holes.range(..=i).next_back().map(|(s, e)| (*s, *e)).expect("place_at: slot below H is neither free nor in a hole (occupied per the policy bookkeeping)");
        assert!(i < e, "place_at({i}): slot below H is occupied per the policy bookkeeping");
        self.holes.remove(&s);
        if s < i { self.holes.insert(s, i); }
        if i + 1 < e { self.holes.insert(i + 1, e); }
    }
    /// Rebuilds allocator state from the sorted live index set, as after a revert.
    pub fn rebuilt_from(live: impl IntoIterator<Item = u64>) -> Self {
        let mut a = Allocator::default();
        let mut expect = 0u64;
        for i in live {
            assert!(i >= expect, "rebuilt_from: live indices must be sorted and unique");
            if i > expect { a.holes.insert(expect, i); }
            expect = i + 1;
        }
        a.h = expect;
        a
    }


    /// Returns a deleted slot to the free set; a double free is a hard error.
    pub fn free(&mut self, i: u64) {
        assert!(i < self.h, "free({i}): index >= H ({}) — not a handed-out slot", self.h);
        assert!(self.free.insert(i), "free({i}): already free — double-free");
    }

    /// Records a spent slot that becomes allocatable only after commit_frees.
    pub fn defer_free(&mut self, i: u64) {
        assert!(i < self.h, "defer_free({i}): index >= H ({}) — not a handed-out slot", self.h);
        assert!(!self.free.contains(&i), "defer_free({i}): already free — double-free");
        assert!(self.pending.insert(i), "defer_free({i}): already pending — double-free within a block");
    }

    /// Block boundary: deferred slots join the free set for the next block.
    pub fn commit_frees(&mut self) {
        let pend: Vec<u64> = self.pending.iter().copied().collect();
        self.pending.clear();
        for i in pend {
            self.free(i);
        }
    }

    /// Undoes a free during revert; true iff the slot had been committed.
    pub fn unfree(&mut self, i: u64) -> bool {
        if self.pending.remove(&i) {
            return false;
        }
        assert!(self.free.remove(&i), "unfree({i}): not free (neither pending nor committed)");
        true
    }

    /// Logical free set, committed plus deferred, independent of timing.
    pub fn effective_free(&self) -> BTreeSet<u64> {
        self.free.union(&self.pending).copied().collect()
    }

    pub fn occupied_count(&self) -> u64 {
        self.h
            - self.free.len() as u64
            - self.pending.len() as u64
            - self.holes.iter().map(|(s, e)| e - s).sum::<u64>()
    }
}


#[derive(Clone, PartialEq, Eq, Debug)]
pub struct JournalEntry {
    pub event: Event,
    pub commitment: Word12,
}

/// Ledger state: tree, allocator and a commitment-to-indices multimap.
#[derive(Clone)]
pub struct State {
    pub c: Consts24,
    pub tree: IndexedTree,
    pub alloc: Allocator,
    pub map: BTreeMap<CKey, BTreeSet<u64>>,
}

impl State {
    pub fn new(c: Consts24) -> Self {
        Self { tree: IndexedTree::new(c.clone()), alloc: Allocator::default(), map: BTreeMap::new(), c }
    }

    pub fn root(&self) -> Word12 {
        self.tree.root()
    }

    /// Block boundary: applies this block's deferred frees.
    pub fn commit(&mut self) {
        self.alloc.commit_frees();
    }

    /// Creates an output at the smallest free index; duplicate values are allowed.
    pub fn create(&mut self, commitment: Word12) -> Result<JournalEntry, Reject> {
        if commitment == EMPTY {
            return Err(Reject::CommitmentIsEmpty);
        }
        let event = self.alloc.allocate()?;
        let i = match event {
            Event::Fresh(i) | Event::Recycled(i) => i,
            Event::Freed(_) => unreachable!(),
        };
        self.tree.set(i, commitment);
        self.map.entry(ckey(&commitment)).or_default().insert(i);
        Ok(JournalEntry { event, commitment })
    }

    /// Spends a live commitment, taking its smallest-index coin.
    pub fn spend(&mut self, commitment: Word12) -> Result<JournalEntry, Reject> {
        let key = ckey(&commitment);
        let set = self.map.get_mut(&key).filter(|s| !s.is_empty()).ok_or(Reject::InputNotInState)?;
        let i = *set.iter().next().unwrap();
        set.remove(&i);
        if set.is_empty() {
            self.map.remove(&key);
        }
        debug_assert_eq!(self.tree.get(i), commitment, "map/tree disagree at index {i}");
        self.tree.set(i, EMPTY);
        self.alloc.defer_free(i);
        Ok(JournalEntry { event: Event::Freed(i), commitment })
    }
}

fn map_del(map: &mut BTreeMap<CKey, BTreeSet<u64>>, key: &CKey, idx: u64) {
    if let Some(s) = map.get_mut(key) {
        s.remove(&idx);
        if s.is_empty() {
            map.remove(key);
        }
    }
}

/// A block's effect on state: matured coinbase outputs and regular transactions.
#[derive(Clone, Default)]
pub struct Block {
    pub coinbase_matured: Vec<Word12>,
    pub txs: Vec<Tx>,
}

#[derive(Clone, Default)]
pub struct Tx {
    pub inputs: Vec<Word12>,
    pub outputs: Vec<Word12>,
}

/// Applies a block in canonical order and returns the revert journal; rolls back on reject.
pub fn apply_block(st: &mut State, block: &Block) -> Result<Vec<JournalEntry>, Reject> {
    let mut journal = Vec::new();
    let mut freed: Vec<u64> = Vec::new();
    let result = (|| -> Result<(), Reject> {
        for tx in &block.txs {
            for input in &tx.inputs {
                let key = ckey(input);
                let set = st.map.get_mut(&key).filter(|s| !s.is_empty()).ok_or(Reject::InputNotInState)?;
                let i = *set.iter().next().unwrap();
                set.remove(&i);
                if set.is_empty() { st.map.remove(&key); }
                st.tree.set(i, EMPTY);
                freed.push(i);
                journal.push(JournalEntry { event: Event::Freed(i), commitment: *input });
            }
        }
        for cm in &block.coinbase_matured { journal.push(st.create(*cm)?); }
        for tx in &block.txs { for out in &tx.outputs { journal.push(st.create(*out)?); } }
        Ok(())
    })();
    match result {
        Ok(()) => {
            for &i in &freed { assert!(st.alloc.free.insert(i), "deferred free of an already-free slot"); }
            Ok(journal)
        }
        Err(e) => {
            for entry in journal.iter().rev() {
                let key = ckey(&entry.commitment);
                match entry.event {
                    Event::Fresh(j) => { map_del(&mut st.map, &key, j); st.tree.set(j, EMPTY); st.alloc.h = j; }
                    Event::Recycled(j) => { map_del(&mut st.map, &key, j); st.tree.set(j, EMPTY); st.alloc.free.insert(j); }
                    Event::Freed(i) => { st.tree.set(i, entry.commitment); st.map.entry(key).or_default().insert(i); }
                }
            }
            Err(e)
        }
    }
}

/// Undoes a block's journal in strict LIFO order.
pub fn revert_block(st: &mut State, journal: &[JournalEntry]) {
    for entry in journal {
        if let Event::Freed(i) = entry.event {
            st.alloc.unfree(i);
        }
    }
    for entry in journal.iter().rev() {
        let key = ckey(&entry.commitment);
        match entry.event {
            Event::Fresh(j) => {
                map_del(&mut st.map, &key, j);
                st.tree.set(j, EMPTY);
                assert_eq!(st.alloc.h, j + 1, "undo Fresh: H must be j+1");
                st.alloc.h = j;
            }
            Event::Recycled(j) => {
                map_del(&mut st.map, &key, j);
                st.tree.set(j, EMPTY);
                assert!(st.alloc.free.insert(j), "undo Recycled: j must re-enter free-set");
            }
            Event::Freed(i) => {
                st.tree.set(i, entry.commitment);
                st.map.entry(key).or_default().insert(i);
            }
        }
    }
}

// spec: def:placement
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct PlacedBlock {
    pub coinbase_matured: Vec<(Word12, u64)>,
    pub txs: Vec<PlacedTx>,
}
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct PlacedTx {
    pub inputs: Vec<(Word12, u64)>,
    pub outputs: Vec<(Word12, u64)>,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PlacedEvent {
    Created(u64),
    Freed(u64),
}
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PlacedJournalEntry {
    pub event: PlacedEvent,
    pub commitment: Word12,
}

pub fn apply_block_placed(st: &mut State, block: &PlacedBlock) -> Result<Vec<PlacedJournalEntry>, Reject> {
    let mut journal: Vec<PlacedJournalEntry> = Vec::new();
    let mut consumed: BTreeSet<u64> = BTreeSet::new();
    let mut created: BTreeSet<u64> = BTreeSet::new();
    let result = (|| -> Result<(), Reject> {
        for (c, i) in &block.coinbase_matured {
            create_at_placed(st, c, *i, &consumed, &mut created, &mut journal)?;
        }
        for tx in &block.txs {
            for (c, i) in &tx.inputs { spend_at_placed(st, c, *i, &mut consumed, &created, &mut journal)?; }
            for (c, i) in &tx.outputs { create_at_placed(st, c, *i, &consumed, &mut created, &mut journal)?; }
        }
        Ok(())
    })();
    match result {
        Ok(()) => { st.alloc.commit_frees(); Ok(journal) }
        Err(e) => { revert_block_placed(st, &journal); Err(e) }
    }
}
fn spend_at_placed(st: &mut State, c: &Word12, i: u64, consumed: &mut BTreeSet<u64>, created: &BTreeSet<u64>, journal: &mut Vec<PlacedJournalEntry>) -> Result<(), Reject> {
    if i >= CAPACITY { return Err(Reject::IndexOutOfRange); }
    if consumed.contains(&i) { return Err(Reject::InputSlotConsumed); }
    if created.contains(&i) { return Err(Reject::InputSlotMismatch); }
    if *c == EMPTY || st.tree.get(i) != *c { return Err(Reject::InputSlotMismatch); }
    st.tree.set(i, EMPTY);
    map_del(&mut st.map, &ckey(c), i);
    consumed.insert(i);
    st.alloc.defer_free(i);
    journal.push(PlacedJournalEntry { event: PlacedEvent::Freed(i), commitment: *c });
    Ok(())
}
fn create_at_placed(st: &mut State, c: &Word12, i: u64, consumed: &BTreeSet<u64>, created: &mut BTreeSet<u64>, journal: &mut Vec<PlacedJournalEntry>) -> Result<(), Reject> {
    if *c == EMPTY { return Err(Reject::CommitmentIsEmpty); }
    if i >= CAPACITY { return Err(Reject::IndexOutOfRange); }
    if consumed.contains(&i) { return Err(Reject::OutputSlotOccupied); }
    if st.tree.get(i) != EMPTY { return Err(Reject::OutputSlotOccupied); }
    st.tree.set(i, *c);
    st.map.entry(ckey(c)).or_default().insert(i);
    created.insert(i);
    st.alloc.place_at(i);
    journal.push(PlacedJournalEntry { event: PlacedEvent::Created(i), commitment: *c });
    Ok(())
}
pub fn revert_block_placed(st: &mut State, journal: &[PlacedJournalEntry]) {
    for entry in journal.iter().rev() {
        let key = ckey(&entry.commitment);
        match entry.event {
            PlacedEvent::Created(i) => { map_del(&mut st.map, &key, i); st.tree.set(i, EMPTY); }
            PlacedEvent::Freed(i) => { st.tree.set(i, entry.commitment); st.map.entry(key).or_default().insert(i); }
        }
    }
    let mut live: Vec<u64> = st.map.values().flat_map(|s| s.iter().copied()).collect();
    live.sort_unstable();
    st.alloc = Allocator::rebuilt_from(live);
}
pub fn assign_placement(st: &State, block: &Block) -> Result<PlacedBlock, Reject> {
    let mut map = st.map.clone();
    let mut alloc = st.alloc.clone();
    let mut resolve_input = |c: &Word12| -> Result<u64, Reject> {
        let key = ckey(c);
        let set = map.get_mut(&key).filter(|s| !s.is_empty()).ok_or(Reject::InputNotInState)?;
        let i = *set.iter().next().unwrap();
        set.remove(&i);
        if set.is_empty() { map.remove(&key); }
        Ok(i)
    };
    let mut place_output = |c: &Word12| -> Result<u64, Reject> {
        if *c == EMPTY { return Err(Reject::CommitmentIsEmpty); }
        match alloc.allocate()? { Event::Fresh(i) | Event::Recycled(i) => Ok(i), Event::Freed(_) => unreachable!() }
    };
    let mut placed_txs: Vec<PlacedTx> = block.txs.iter().map(|_| PlacedTx::default()).collect();
    for (k, tx) in block.txs.iter().enumerate() {
        for c in &tx.inputs { placed_txs[k].inputs.push((*c, resolve_input(c)?)); }
    }
    let mut matured = Vec::with_capacity(block.coinbase_matured.len());
    for c in &block.coinbase_matured { matured.push((*c, place_output(c)?)); }
    for (k, tx) in block.txs.iter().enumerate() {
        for c in &tx.outputs { placed_txs[k].outputs.push((*c, place_output(c)?)); }
    }
    Ok(PlacedBlock { coinbase_matured: matured, txs: placed_txs })
}


#[derive(Clone)]
pub struct BlockStateTree {
    tree: IndexedTree,
    map: BTreeMap<CKey, BTreeSet<u64>>,
    h: u64,
    free: BTreeSet<u64>,
    pending: Vec<u64>,
    holes: BTreeMap<u64, u64>,
}

impl BlockStateTree {
    pub fn new(c: Consts24, depth: usize) -> Self {
        Self { tree: IndexedTree::with_depth(c, depth), map: BTreeMap::new(), h: 0, free: BTreeSet::new(), pending: Vec::new(), holes: BTreeMap::new() }
    }
    pub fn root(&self) -> Word12 {
        self.tree.root()
    }
    pub fn depth(&self) -> usize {
        self.tree.depth()
    }
    pub fn next_index(&self) -> u64 {
        let f = self.free.iter().next().copied();
        let s = self.holes.keys().next().copied();
        let i = match (f, s) { (Some(a), Some(b)) => a.min(b), (Some(a), None) | (None, Some(a)) => a, (None, None) => self.h };
        debug_assert!(i < CAPACITY, "BlockStateTree::next_index: capacity exhausted (index >= CAPACITY)");
        i
    }
    pub fn index_of(&self, commitment: &Word12) -> u64 {
        *self.map.get(&ckey(commitment)).and_then(|s| s.iter().next())
            .expect("index_of: commitment not live in the state")
    }
    pub fn contains(&self, commitment: &Word12) -> bool {
        self.map.get(&ckey(commitment)).is_some_and(|s| !s.is_empty())
    }
    pub fn path_at(&self, index: u64) -> Vec<Word12> {
        self.tree.path_at(index)
    }
    pub fn insert(&mut self, commitment: Word12) -> u64 {
        let f = self.free.iter().next().copied();
        let hole = self.holes.iter().next().map(|(s, e)| (*s, *e));
        let i = match (f, hole) {
            (Some(j), h) if h.map(|(s, _)| j < s).unwrap_or(true) => { self.free.remove(&j); j }
            (_, Some((s, e))) => {
                self.holes.remove(&s);
                if s + 1 < e { self.holes.insert(s + 1, e); }
                s
            }
            _ => {
                debug_assert!(self.h < CAPACITY, "BlockStateTree::insert: capacity exhausted (index >= CAPACITY)");
                let j = self.h; self.h += 1; j
            }
        };
        self.tree.insert_at(i, commitment);
        self.map.entry(ckey(&commitment)).or_default().insert(i);
        i
    }
    pub fn remove(&mut self, commitment: &Word12) {
        let key = ckey(commitment);
        let set = self.map.get_mut(&key).filter(|s| !s.is_empty()).expect("remove: commitment not live in the state");
        let i = *set.iter().next().unwrap();
        set.remove(&i);
        if set.is_empty() { self.map.remove(&key); }
        self.tree.remove_at(i);
        self.pending.push(i);
    }
    pub fn insert_at(&mut self, i: u64, commitment: Word12) {
        assert!(i < CAPACITY, "insert_at: slot {i} >= CAPACITY");
        assert_eq!(self.tree.get(i), EMPTY, "insert_at: recorded slot {i} is not EMPTY in the live tree");
        if i >= self.h {
            if i > self.h { self.holes.insert(self.h, i); }
            self.h = i + 1;
        } else if !self.free.remove(&i) {
            let (s, e) = self.holes.range(..=i).next_back().map(|(s, e)| (*s, *e)).expect("insert_at: EMPTY slot below h is neither free nor in a hole");
            assert!(i < e, "insert_at: EMPTY slot below h is not in the hole that should contain it");
            self.holes.remove(&s);
            if s < i { self.holes.insert(s, i); }
            if i + 1 < e { self.holes.insert(i + 1, e); }
        }
        self.tree.insert_at(i, commitment);
        self.map.entry(ckey(&commitment)).or_default().insert(i);
    }
    pub fn remove_at(&mut self, i: u64, commitment: &Word12) {
        assert_eq!(self.tree.get(i), *commitment, "remove_at: recorded slot {i} does not hold the commitment");
        if let Some(set) = self.map.get_mut(&ckey(commitment)) { set.remove(&i); if set.is_empty() { self.map.remove(&ckey(commitment)); } }
        self.tree.remove_at(i);
        self.pending.push(i);
    }
    pub fn leaf_at(&self, i: u64) -> Word12 { self.tree.get(i) }
    #[doc(hidden)]
    pub fn forge_write_at(&mut self, i: u64, leaf: Word12) {
        let old = self.tree.get(i);
        if old != EMPTY { if let Some(set) = self.map.get_mut(&ckey(&old)) { set.remove(&i); if set.is_empty() { self.map.remove(&ckey(&old)); } } }
        if leaf == EMPTY { self.tree.remove_at(i); } else { self.tree.insert_at(i, leaf); self.map.entry(ckey(&leaf)).or_default().insert(i); }
    }
    pub fn commit_block(&mut self) {
        for i in self.pending.drain(..) {
            assert!(self.free.insert(i), "commit_block: deferred slot already free");
        }
    }
}


use std::fmt::Write as _;

use crate::poseidon2::F;

use crate::poseidon2_w24::hexw as word_hex;
fn corpus_cm(c: &Consts24, seed: u64) -> Word12 {
    let a: Word12 = core::array::from_fn(|j| F::new((seed as u32).wrapping_add(j as u32).wrapping_add(1)));
    hash_two_n12(c, &a, &a)
}
fn xorshift(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}

pub fn tree_corpus_string() -> String {
    let c = Consts24::frozen();
    let mut out = String::new();
    for &depth in &[1usize, 2, 8, 16, DEPTH, 40, 63] {
        let mut t = IndexedTree::with_depth(c.clone(), depth);
        let mut alloc = Allocator::default();
        let mut live: Vec<(u64, Word12)> = Vec::new();
        let cap = if depth >= 7 { 96 } else { (1u64 << depth) as usize };
        let _ = writeln!(out, "depth {depth}");
        let mut s = 0x0BAD_F00D_DEAD_BEEFu64 ^ (depth as u64).wrapping_mul(0x9E37_79B9);
        let mut seed = depth as u64 * 1_000_000;
        for step in 0..2000u64 {
            let do_ins = live.is_empty() || (xorshift(&mut s) & 3 != 0 && live.len() < cap);
            if do_ins {
                seed += 1;
                let commitment = corpus_cm(&c, seed);
                let i = match alloc.allocate().expect("capacity") {
                    Event::Fresh(i) | Event::Recycled(i) => i,
                    Event::Freed(_) => unreachable!(),
                };
                if i >= (1u64 << depth) {
                    alloc.free(i);
                    continue;
                }
                t.insert_at(i, commitment);
                live.push((i, commitment));
                let _ = writeln!(out, "op insert {} {}", i, word_hex(&commitment));
            } else {
                let k = (xorshift(&mut s) as usize) % live.len();
                let (i, _) = live.swap_remove(k);
                t.remove_at(i);
                alloc.free(i);
                let _ = writeln!(out, "op remove {}", i);
            }
            if step % 25 == 0 {
                let _ = writeln!(out, "root {}", word_hex(&t.root()));
            }
        }
        let _ = writeln!(out, "root {}", word_hex(&t.root()));
        for (i, commitment) in live.iter().take(20) {
            let bits: String = (0..depth).map(|l| if (i >> l) & 1 == 1 { '1' } else { '0' }).collect();
            let path: Vec<String> = t.path(*i).iter().map(word_hex).collect();
            let _ = writeln!(out, "mem {} {} {} {}", i, word_hex(commitment), bits, path.join(" "));
        }
    }
    out
}

pub fn ledger_corpus_string() -> String {
    let c = Consts24::frozen();
    let mut st = State::new(c.clone());
    let mut live: Vec<Word12> = Vec::new();
    let mut out = String::new();
    let _ = writeln!(out, "depth {DEPTH}");
    let mut seed = 0u64;
    let mut s = 0xD15EA5E_5EED_1234u64;

    let emit_block = |out: &mut String, b: &Block| {
        let _ = writeln!(out, "B {} {}", b.coinbase_matured.len(), b.txs.len());
        for m in &b.coinbase_matured {
            let _ = writeln!(out, "M {}", word_hex(m));
        }
        for tx in &b.txs {
            let _ = writeln!(out, "T {} {}", tx.inputs.len(), tx.outputs.len());
            for i in &tx.inputs {
                let _ = writeln!(out, "I {}", word_hex(i));
            }
            for o in &tx.outputs {
                let _ = writeln!(out, "O {}", word_hex(o));
            }
        }
    };
    let emit_state = |out: &mut String, st: &State| {
        let free: Vec<String> = st.alloc.free.iter().map(|i| i.to_string()).collect();
        let free = if free.is_empty() { "--".to_string() } else { free.join(",") };
        let _ = writeln!(out, "S {} {} {}", word_hex(&st.root()), st.alloc.h, free);
    };
    let tag = |e: Reject| match e {
        Reject::CommitmentIsEmpty => "empty",
        Reject::InputNotInState => "absent",
        Reject::CapacityExhausted => "exhausted",
        Reject::IndexOutOfRange => "range",
        Reject::InputSlotMismatch => "slot_mismatch",
        Reject::InputSlotConsumed => "slot_consumed",
        Reject::OutputSlotOccupied => "slot_occupied",
    };
    let empty: Word12 = ZERO12;

    for round in 0..1200u64 {
        let n_in = if live.len() >= 2 && xorshift(&mut s) & 1 == 0 { (xorshift(&mut s) % 3) as usize } else { 0 };
        let n_in = n_in.min(live.len());
        let n_out = 1 + (xorshift(&mut s) % 3) as usize;
        let n_mat = if round % 7 == 0 { 1 + (xorshift(&mut s) % 2) as usize } else { 0 };

        let mut chosen: Vec<usize> = Vec::new();
        let mut pool: Vec<usize> = (0..live.len()).collect();
        for _ in 0..n_in {
            if pool.is_empty() {
                break;
            }
            let k = (xorshift(&mut s) as usize) % pool.len();
            chosen.push(pool.swap_remove(k));
        }
        chosen.sort_unstable_by(|a, b| b.cmp(a));
        let inputs: Vec<Word12> = chosen.iter().map(|&k| live[k]).collect();
        let outputs: Vec<Word12> = (0..n_out).map(|_| { seed += 1; corpus_cm(&c, seed) }).collect();
        let matured: Vec<Word12> = (0..n_mat).map(|_| { seed += 1; corpus_cm(&c, seed) }).collect();
        let block = Block { coinbase_matured: matured.clone(), txs: vec![Tx { inputs: inputs.clone(), outputs: outputs.clone() }] };

        let do_revert = round % 11 == 5 && !block.txs[0].outputs.is_empty();
        emit_block(&mut out, &block);
        match apply_block(&mut st, &block) {
            Ok(journal) => {
                let _ = writeln!(out, "E ok");
                emit_state(&mut out, &st);
                if do_revert {
                    let _ = writeln!(out, "R");
                    revert_block(&mut st, &journal);
                    emit_state(&mut out, &st);
                } else {
                    for &k in &chosen {
                        live.swap_remove(k);
                    }
                    live.extend(outputs);
                    live.extend(matured);
                }
            }
            Err(e) => {
                let _ = writeln!(out, "E {}", tag(e));
            }
        }

        if round % 13 == 7 {
            let bad = Block { coinbase_matured: vec![], txs: vec![Tx { inputs: vec![corpus_cm(&c, 9_000_000 + round)], outputs: vec![] }] };
            emit_block(&mut out, &bad);
            let r = apply_block(&mut st, &bad).err().expect("must reject absent");
            let _ = writeln!(out, "E {}", tag(r));
        }
        if round % 13 == 11 {
            let bad = Block { coinbase_matured: vec![], txs: vec![Tx { inputs: vec![], outputs: vec![empty] }] };
            emit_block(&mut out, &bad);
            let r = apply_block(&mut st, &bad).err().expect("must reject empty");
            let _ = writeln!(out, "E {}", tag(r));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spend_at_placed_rejects_empty_commitment_on_hole_and_unallocated_slot() {
        let c = Consts24::frozen();
        let mut st = State::new(c.clone());
        let coin = corpus_cm(&c, 1);

        // Place a real coin at slot 2 so slots 0..2 are holes and slot 3 is unallocated.
        let setup = PlacedBlock {
            coinbase_matured: vec![(coin, 2)],
            txs: vec![],
        };
        apply_block_placed(&mut st, &setup).expect("seed slot 2");
        let root_before = st.root();
        let alloc_before = st.alloc.clone();

        for slot in [0u64, 1, 3] {
            let bad = PlacedBlock {
                coinbase_matured: vec![],
                txs: vec![PlacedTx { inputs: vec![(EMPTY, slot)], outputs: vec![] }],
            };
            assert_eq!(
                apply_block_placed(&mut st, &bad),
                Err(Reject::InputSlotMismatch),
                "spending EMPTY at empty slot {slot} must reject"
            );
            assert_eq!(st.root(), root_before);
            assert_eq!(st.alloc, alloc_before);
        }
    }

    #[test]
    fn allocator_occupied_count_excludes_pending_frees() {
        let mut a = Allocator::default();
        assert_eq!(a.occupied_count(), 0);
        let e0 = a.allocate().unwrap();
        let e1 = a.allocate().unwrap();
        assert_eq!((e0, e1), (Event::Fresh(0), Event::Fresh(1)));
        assert_eq!(a.occupied_count(), 2);

        a.defer_free(0);
        assert_eq!(a.occupied_count(), 1, "pending-free slot is no longer occupied");
        a.commit_frees();
        assert_eq!(a.occupied_count(), 1, "committed free keeps occupied count unchanged");
        assert!(a.unfree(0));
        assert_eq!(a.occupied_count(), 2);
        a.defer_free(1);
        assert_eq!(a.occupied_count(), 1);
        assert!(!a.unfree(1));
        assert_eq!(a.occupied_count(), 2);
    }
}
