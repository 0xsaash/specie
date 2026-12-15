//! Property-based fuzzing (proptest) of the indexed tree, the index allocator and the ledger state.
//! Unlike seeded tests, proptest generates random op sequences and shrinks any failure to a minimal
//! case. The properties are the consensus invariants that must hold for any input: incremental root
//! equals naive rebuild, free-set and high-water consistency, map/tree agreement, apply/revert identity
//! and determinism across independent instances.
//!
//! Run: `cargo test --release --test fuzz` (256 cases per property; PROPTEST_CASES=N to scale).

use std::collections::{BTreeMap, BTreeSet};

use proptest::prelude::*;

use specie_prover::indexed_tree_w24::*;
use specie_prover::poseidon2_w24::{hash_two_n12 as hash_two, Consts24 as Consts, Word12 as Word, F};

fn cm(c: &Consts, seed: u64) -> Word {
    let a: Word = core::array::from_fn(|j| F::new((seed as u32).wrapping_add(j as u32).wrapping_add(1)));
    hash_two(c, &a, &a)
}

#[derive(Debug, Clone)]
enum TreeOp {
    Insert(u64),
    Remove(u64),
}

fn tree_op_strategy(depth: usize) -> impl Strategy<Value = TreeOp> {
    let max = 1u64 << depth;
    prop_oneof![
        (0..max).prop_map(TreeOp::Insert),
        (0..max).prop_map(TreeOp::Remove),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 256, ..ProptestConfig::default() })]

    /// After every op the incremental root equals the naive rebuild and every live leaf proves membership.
    #[test]
    fn fuzz_tree_invariants(ops in prop::collection::vec(tree_op_strategy(8), 0..120)) {
        let c = Consts::frozen();
        let depth = 8;
        let mut t = IndexedTree::with_depth(c.clone(), depth);
        let mut live: BTreeMap<u64, Word> = BTreeMap::new();
        for op in ops {
            match op {
                TreeOp::Insert(i) => { let v = cm(&c, i); t.insert_at(i, v); live.insert(i, v); }
                TreeOp::Remove(i) => { t.remove_at(i); live.remove(&i); }
            }
            prop_assert_eq!(t.root(), t.root_full(), "incremental == naive");
            prop_assert!(t.check_no_orphans(), "no orphan/dangling nodes");
            prop_assert_eq!(t.live_count(), live.len());
        }
        let root = t.root();
        for (&i, v) in &live {
            let bits: Vec<bool> = (0..depth).map(|l| (i >> l) & 1 == 1).collect();
            prop_assert!(verify_membership(&c, v, i, &t.path(i), &root));
        }
    }
}

fn run_script(c: &Consts, script: &[u8]) -> (State, Vec<Word>) {
    let mut st = State::new(c.clone());
    let mut live: Vec<Word> = Vec::new();
    let mut seed = 1u64;
    let mut i = 0usize;
    while i < script.len() {
        let b = script[i] as usize;
        i += 1;
        let n_spend = (b & 0b11).min(live.len());
        let n_create = 1 + ((b >> 2) & 0b11);
        let mut chosen: Vec<usize> = Vec::new();
        let mut pool: Vec<usize> = (0..live.len()).collect();
        for _ in 0..n_spend {
            if pool.is_empty() { break; }
            let sel = if i < script.len() { script[i] as usize } else { 0 };
            i += 1;
            chosen.push(pool.swap_remove(sel % pool.len()));
        }
        chosen.sort_unstable_by(|a, b| b.cmp(a));
        let inputs: Vec<Word> = chosen.iter().map(|&k| live[k]).collect();
        let outputs: Vec<Word> = (0..n_create).map(|_| { seed += 1; cm(c, seed) }).collect();
        let block = Block { coinbase_matured: vec![], txs: vec![Tx { inputs, outputs: outputs.clone() }] };
        if apply_block(&mut st, &block).is_ok() {
            for &k in &chosen { live.swap_remove(k); }
            live.extend(outputs);
        }
    }
    (st, live)
}

/// Checks root, free-set, high-water and map-versus-tree invariants of a state.
fn check_state_invariants(st: &State) -> Result<(), String> {
    if st.root() != st.tree.root_full() {
        return Err("incremental root != naive rebuild".into());
    }
    let mut occupied: BTreeSet<u64> = BTreeSet::new();
    for (ckey_v, set) in &st.map {
        for &i in set {
            if !occupied.insert(i) {
                return Err("an index appears in two commitments' sets".into());
            }
            if i >= st.alloc.h {
                return Err("a map index is >= H".into());
            }
            if ckey(&st.tree.get(i)) != *ckey_v {
                return Err("map[C] contains i but leaf(i) != C".into());
            }
        }
    }
    if st.alloc.h != occupied.len() as u64 + st.alloc.free.len() as u64 {
        return Err("H != occupied + |free|".into());
    }
    for &f in &st.alloc.free {
        if f >= st.alloc.h {
            return Err("a freed index is >= H".into());
        }
        if occupied.contains(&f) {
            return Err("an occupied index is in the free-set".into());
        }
    }
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 256, ..ProptestConfig::default() })]

    #[test]
    fn fuzz_state_invariants(script in prop::collection::vec(any::<u8>(), 0..200)) {
        let c = Consts::frozen();
        let (st, live) = run_script(&c, &script);
        prop_assert!(check_state_invariants(&st).is_ok(), "{}", check_state_invariants(&st).unwrap_err());
        let live_slots: usize = st.map.values().map(|s| s.len()).sum();
        prop_assert_eq!(live_slots, live.len());
    }

    /// apply_block then revert_block restores root, high-water, free set and map exactly.
    #[test]
    fn fuzz_apply_revert_identity(
        warmup in prop::collection::vec(any::<u8>(), 0..120),
        n_spend in 0u8..4,
        n_create in 1u8..4,
        sel in prop::collection::vec(any::<u8>(), 0..4),
    ) {
        let c = Consts::frozen();
        let (mut st, live) = run_script(&c, &warmup);
        let root0 = st.root();
        let h0 = st.alloc.h;
        let free0 = st.alloc.free.clone();
        let map0 = st.map.clone();

        let n_spend = (n_spend as usize).min(live.len());
        let mut pool: Vec<Word> = live.clone();
        let mut inputs = Vec::new();
        for k in 0..n_spend {
            if pool.is_empty() { break; }
            let idx = *sel.get(k).unwrap_or(&0) as usize % pool.len();
            inputs.push(pool.swap_remove(idx));
        }
        let mut seed = 10_000u64;
        let outputs: Vec<Word> = (0..n_create).map(|_| { seed += 1; cm(&c, seed) }).collect();
        let block = Block { coinbase_matured: vec![], txs: vec![Tx { inputs, outputs }] };

        if let Ok(journal) = apply_block(&mut st, &block) {
            prop_assert_ne!(st.root(), root0, "a non-empty valid block changes the root");
            revert_block(&mut st, &journal);
            prop_assert_eq!(st.root(), root0, "revert restores the root");
            prop_assert_eq!(st.alloc.h, h0, "revert restores H");
            prop_assert_eq!(st.alloc.free.clone(), free0, "revert restores the free-set");
            prop_assert_eq!(st.map.clone(), map0, "revert restores the map");
        }
    }

    /// Two independent states fed the same block stream reach byte-identical results.
    #[test]
    fn fuzz_determinism(script in prop::collection::vec(any::<u8>(), 0..200)) {
        let c = Consts::frozen();
        let (a, _) = run_script(&c, &script);
        let (b, _) = run_script(&c, &script);
        prop_assert_eq!(a.root(), b.root());
        prop_assert_eq!(a.alloc.h, b.alloc.h);
        prop_assert_eq!(a.alloc.free.clone(), b.alloc.free.clone());
        prop_assert_eq!(a.map.clone(), b.map.clone());
    }
}
