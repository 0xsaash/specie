//! Pressure test for the deferred-free ("frees at end of block") slot allocator, the production rule.
//! Recycling a slot freed earlier in the same block would force the block prover to order deletes
//! before inserts, which collides with the interleaved per-tx layout of `block_tx24.rs`. Instead a
//! spend's free is deferred to the end of the block, so creates draw only from the pre-block free set.
//! Allocation then does not depend on how spends and creates interleave, and the prover matches the
//! node with no reordering. This test pins three properties:
//!   (1) revert is an exact LIFO inverse (reorg-safe), and a fully reverted chain equals genesis;
//!   (2) a block's final root and map are identical for any spend/create interleaving;
//!   (3) slot reuse keeps the high-water mark near the live set.
//! Run with `cargo test --release --test defer_free_proto`.

use std::collections::{BTreeMap, BTreeSet};

use specie_prover::indexed_tree_w24::{ckey, CKey, IndexedTree};
use specie_prover::poseidon2_w24::{hash_two_n12 as hash_two, Consts24 as Consts, Word12 as Word, F};
use p3_field::AbstractField;

const DEPTH: usize = 30;

fn cm(c: &Consts, seed: u64) -> Word {
    let a: Word = core::array::from_fn(|j| F::new((seed as u32).wrapping_add(j as u32).wrapping_add(1)));
    hash_two(c, &a, &a)
}


#[derive(Clone, PartialEq, Eq, Debug)]
struct DeferAlloc {
    h: u64,
    free: BTreeSet<u64>,
}
impl DeferAlloc {
    fn allocate(&mut self) -> (u64, bool) {
        if let Some(&i) = self.free.iter().next() {
            self.free.remove(&i);
            (i, false)
        } else {
            let i = self.h;
            self.h += 1;
            (i, true)
        }
    }
}

#[derive(Clone)]
struct DeferState {
    tree: IndexedTree,
    alloc: DeferAlloc,
    map: BTreeMap<CKey, u64>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ev {
    Fresh(u64),
    Recycled(u64),
    Spend(u64),
}
#[derive(Clone)]
struct JE {
    ev: Ev,
    cm: Word,
}

impl DeferState {
    fn new(c: Consts) -> Self {
        Self { tree: IndexedTree::with_depth(c, DEPTH), alloc: DeferAlloc { h: 0, free: BTreeSet::new() }, map: BTreeMap::new() }
    }

    fn apply(&mut self, spends: &[Word], creates: &[Word], ops: &[bool]) -> (Vec<JE>, Vec<u64>) {
        let mut journal = Vec::new();
        let mut freed = Vec::new();
        let (mut si, mut ci) = (0usize, 0usize);
        for &is_create in ops {
            if is_create {
                let cmv = creates[ci];
                ci += 1;
                let (i, fresh) = self.alloc.allocate();
                self.tree.insert_at(i, cmv);
                self.map.insert(ckey(&cmv), i);
                journal.push(JE { ev: if fresh { Ev::Fresh(i) } else { Ev::Recycled(i) }, cm: cmv });
            } else {
                let cmv = spends[si];
                si += 1;
                let i = *self.map.get(&ckey(&cmv)).expect("spend of a live coin");
                self.tree.remove_at(i);
                self.map.remove(&ckey(&cmv));
                freed.push(i);
                journal.push(JE { ev: Ev::Spend(i), cm: cmv });
            }
        }
        for &i in &freed {
            assert!(self.alloc.free.insert(i), "deferred free of an already-free slot");
        }
        (journal, freed)
    }

    fn revert(&mut self, journal: &[JE], freed: &[u64]) {
        for &i in freed {
            assert!(self.alloc.free.remove(&i), "revert: deferred slot must be free");
        }
        for je in journal.iter().rev() {
            match je.ev {
                Ev::Fresh(i) => {
                    self.tree.remove_at(i);
                    self.map.remove(&ckey(&je.cm));
                    assert_eq!(self.alloc.h, i + 1, "revert Fresh: H must be i+1");
                    self.alloc.h = i;
                }
                Ev::Recycled(i) => {
                    self.tree.remove_at(i);
                    self.map.remove(&ckey(&je.cm));
                    assert!(self.alloc.free.insert(i), "revert Recycled: slot must re-enter free");
                }
                Ev::Spend(i) => {
                    self.tree.insert_at(i, je.cm);
                    self.map.insert(ckey(&je.cm), i);
                }
            }
        }
    }

    fn snapshot(&self) -> (Word, u64, BTreeSet<u64>, BTreeMap<CKey, u64>) {
        (self.tree.root(), self.alloc.h, self.alloc.free.clone(), self.map.clone())
    }
}

fn xorshift(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}


/// Apply then revert restores tree, allocator and map exactly; a full revert returns to genesis.
#[test]
fn defer_free_revert_is_exact_inverse() {
    let c = Consts::frozen();
    for seed in [0x1111_2222_3333_4444u64, 0xAAAA_BBBB_CCCC_DDDD, 0x0F0F_0F0F_1234_5678] {
        let mut st = DeferState::new(c.clone());
        let mut s = seed;
        let mut live: Vec<Word> = Vec::new();
        let mut cm_ctr = 1u64;
        let mut recycles = 0usize;
        let mut history: Vec<(Vec<JE>, Vec<u64>, (Word, u64, BTreeSet<u64>, BTreeMap<CKey, u64>))> = Vec::new();

        for _ in 0..60 {
            let pre = st.snapshot();
            let n_spend = if live.is_empty() { 0 } else { (xorshift(&mut s) % 6.min(live.len() as u64 + 1)) as usize };
            let n_create = (xorshift(&mut s) % 9) as usize;
            let mut spends = Vec::new();
            for _ in 0..n_spend {
                let k = (xorshift(&mut s) as usize) % live.len();
                spends.push(live.swap_remove(k));
            }
            let creates: Vec<Word> = (0..n_create).map(|_| { cm_ctr += 1; cm(&c, cm_ctr) }).collect();
            let mut ops = vec![true; n_create];
            ops.extend(vec![false; n_spend]);
            for i in (1..ops.len()).rev() {
                let j = (xorshift(&mut s) as usize) % (i + 1);
                ops.swap(i, j);
            }
            let (j, freed) = st.apply(&spends, &creates, &ops);

            let post = st.snapshot();
            st.revert(&j, &freed);
            assert_eq!(st.snapshot(), pre, "seed {seed:#x}: apply→revert must restore the exact pre-block state");
            let (j2, freed2) = st.apply(&spends, &creates, &ops);
            assert_eq!(st.snapshot(), post, "re-apply must be deterministic");
            recycles += j2.iter().filter(|e| matches!(e.ev, Ev::Recycled(_))).count();
            live.extend(creates.iter().copied());
            history.push((j2, freed2, pre));
        }
        assert!(recycles > 0, "seed {seed:#x}: recycling must be exercised (else round-trip is trivial)");
        while let Some((j, freed, pre)) = history.pop() {
            st.revert(&j, &freed);
            assert_eq!(st.snapshot(), pre, "chain revert step must restore its pre-state");
        }
        let genesis = DeferState::new(c.clone());
        assert_eq!(st.snapshot(), genesis.snapshot(), "fully reverted chain == genesis");
    }
}


/// A block's root and commitment-to-index map do not depend on spend/create interleaving.
#[test]
fn defer_free_order_independence() {
    let c = Consts::frozen();
    let mut s = 0xDEFE_2FEE_0000_0001u64;
    for _ in 0..200 {
        let mut base = DeferState::new(c.clone());
        let mut live: Vec<Word> = Vec::new();
        let mut ctr = 1u64;
        for _ in 0..(3 + xorshift(&mut s) % 4) {
            let nc = 1 + (xorshift(&mut s) % 5) as usize;
            let creates: Vec<Word> = (0..nc).map(|_| { ctr += 1; cm(&c, ctr) }).collect();
            let ns = (xorshift(&mut s) as usize) % (live.len() + 1);
            let mut spends = Vec::new();
            for _ in 0..ns { let k = (xorshift(&mut s) as usize) % live.len().max(1); if k < live.len() { spends.push(live.swap_remove(k)); } }
            let mut ops = vec![true; creates.len()]; ops.extend(vec![false; spends.len()]);
            for i in (1..ops.len()).rev() { let j = (xorshift(&mut s) as usize) % (i + 1); ops.swap(i, j); }
            base.apply(&spends, &creates, &ops);
            live.extend(creates.iter().copied());
        }

        let n_spend = (xorshift(&mut s) as usize) % (live.len() + 1);
        let mut spends = Vec::new();
        let mut pool = live.clone();
        for _ in 0..n_spend { let k = (xorshift(&mut s) as usize) % pool.len().max(1); if k < pool.len() { spends.push(pool.swap_remove(k)); } }
        let n_create = 1 + (xorshift(&mut s) % 6) as usize;
        let creates: Vec<Word> = (0..n_create).map(|_| { ctr += 1; cm(&c, ctr) }).collect();

        let order_a = { let mut o = vec![false; spends.len()]; o.extend(vec![true; creates.len()]); o };
        let order_b = { let mut o = vec![true; creates.len()]; o.extend(vec![false; spends.len()]); o };
        let order_c = {
            let mut o = Vec::new();
            let (mut sc, mut cc) = (spends.len(), creates.len());
            let mut want_create = true;
            while sc + cc > 0 {
                if want_create && cc > 0 { o.push(true); cc -= 1; }
                else if sc > 0 { o.push(false); sc -= 1; }
                else { o.push(true); cc -= 1; }
                want_create = !want_create;
            }
            o
        };

        let run = |ops: &[bool]| -> (Word, BTreeMap<CKey, u64>) {
            let mut st = base.clone();
            st.apply(&spends, &creates, ops);
            (st.tree.root(), st.map.clone())
        };
        let (ra, ma) = run(&order_a);
        let (rb, mb) = run(&order_b);
        let (rc, mc) = run(&order_c);
        assert_eq!(ra, rb, "root must be independent of spend/create interleaving (a vs b)");
        assert_eq!(ra, rc, "root must be independent of spend/create interleaving (a vs c)");
        assert_eq!(ma, mb, "commitment→index map must be interleaving-independent (a vs b)");
        assert_eq!(ma, mc, "commitment→index map must be interleaving-independent (a vs c)");
    }
}


/// Under balanced churn the high-water mark stays within a small bound of the live set.
#[test]
fn defer_free_reuse_bounds_high_water() {
    let c = Consts::frozen();
    let mut s = 0xB0DE_D00D_0000_0007u64;
    let mut st = DeferState::new(c.clone());
    let mut live: Vec<Word> = Vec::new();
    let mut ctr = 1u64;
    let mut max_over = 0i64;
    for _ in 0..400 {
        let k = 1 + (xorshift(&mut s) % 8) as usize;
        let n_spend = k.min(live.len());
        let mut spends = Vec::new();
        for _ in 0..n_spend { let idx = (xorshift(&mut s) as usize) % live.len(); spends.push(live.swap_remove(idx)); }
        let creates: Vec<Word> = (0..k).map(|_| { ctr += 1; cm(&c, ctr) }).collect();
        let mut ops = vec![true; creates.len()]; ops.extend(vec![false; spends.len()]);
        for i in (1..ops.len()).rev() { let j = (xorshift(&mut s) as usize) % (i + 1); ops.swap(i, j); }
        st.apply(&spends, &creates, &ops);
        live.extend(creates.iter().copied());
        let over = st.alloc.h as i64 - live.len() as i64;
        max_over = max_over.max(over);
    }
    assert!(max_over < 64, "H must stay near the live set (reuse works); overshoot was {max_over}");
    assert_eq!(st.map.len(), live.len(), "map size == live count");
}
