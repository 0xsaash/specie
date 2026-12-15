//! Native gate suite for the Rust reference oracle of the state model (indexed commitment tree).
//! It needs no proving system. It covers incremental-versus-naive tree roots and paths, freshness
//! of the committed C++ corpora against the oracle, cross-node determinism, matured-coinbase-first
//! ordering, reorg revert round trips, slot reuse and capacity bounds, double-free panics, leaf
//! binding to its index, double-spend rejection, and the duplicate-value multimap rules.
//! The C++ node replays the committed corpora, so a stale corpus must fail here.
//! Run with `cargo test --release`.

use specie_prover::indexed_tree_w24::*;
use specie_prover::poseidon2_w24::{Consts24 as Consts, Word12 as Word, F};

fn cm(c: &Consts, seed: u64) -> Word {
    let a: Word = core::array::from_fn(|j| F::new((seed as u32).wrapping_add(j as u32).wrapping_add(1)));
    specie_prover::poseidon2_w24::hash_two_n12(c, &a, &a)
}

fn tx(inputs: &[Word], outputs: &[Word]) -> Tx {
    Tx { inputs: inputs.to_vec(), outputs: outputs.to_vec() }
}

fn cm_idx(c: &Consts, idx: u64) -> Word {
    cm(c, 0xC0FFEE_0000 + idx)
}

fn mi(st: &State, c: &Word) -> u64 {
    *st.map[&ckey(c)].iter().next().expect("commitment live in the multimap")
}


#[test]
fn corpus_freshness() {
    let tree = std::fs::read_to_string("../../node/consensus/indexed_tree_corpus.txt").expect("tree corpus");
    assert_eq!(
        specie_prover::indexed_tree_w24::tree_corpus_string(),
        tree,
        "indexed_tree_corpus.txt is STALE — regenerate: cargo run --release --bin gen_indexed_corpus"
    );
    let ledger = std::fs::read_to_string("../../node/consensus/indexed_ledger_corpus.txt").expect("ledger corpus");
    assert_eq!(
        specie_prover::indexed_tree_w24::ledger_corpus_string(),
        ledger,
        "indexed_ledger_corpus.txt is STALE — regenerate: cargo run --release --bin gen_indexed_ledger_corpus"
    );
}


#[test]
fn incremental_matches_naive() {
    let c = Consts::frozen();
    let mut next = |s: &mut u64| {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    };
    for &depth in &[1usize, 2, 8, 16, DEPTH, 40, 63] {
        let cap = if depth >= 13 { 1u64 << 13 } else { 1u64 << depth };
        for seed in [0x1234_5678_9abc_def0u64, 0xDEAD_BEEF_CAFE_F00D, 0x0123_4567_89AB_CDEF] {
            let mut t = IndexedTree::with_depth(c.clone(), depth);
            let mut s = seed ^ (depth as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            let mut live: Vec<u64> = Vec::new();
            assert_eq!(t.root(), t.root_full(), "empty tree depth {depth}");
            let ops: u64 = match depth {
                0..=2 => 150,
                3..=16 => 1_500,
                17..=32 => 1_000,
                _ => 400,
            };
            for _ in 0..ops {
                let do_ins = live.is_empty() || (next(&mut s) & 3 != 0 && (live.len() as u64) < cap.min(64));
                if do_ins {
                    let idx = next(&mut s) % (1u64 << depth);
                    t.insert_at(idx, cm_idx(&c, idx));
                    if !live.contains(&idx) {
                        live.push(idx);
                    }
                } else {
                    let k = (next(&mut s) as usize) % live.len();
                    let idx = live.swap_remove(k);
                    t.remove_at(idx);
                }
                assert_eq!(t.root(), t.root_full(), "depth {depth} seed {seed:#x}: incremental == naive");
                assert!(t.check_no_orphans(), "depth {depth}: no orphan/dangling");
            }
            while let Some(idx) = live.pop() {
                t.remove_at(idx);
                assert_eq!(t.root(), t.root_full(), "drain depth {depth}");
                assert!(t.check_no_orphans());
            }
            assert_eq!(t.root(), IndexedTree::with_depth(c.clone(), depth).root(), "drained == empty, depth {depth}");
        }
    }
}


#[test]
fn path_at_matches_naive() {
    let c = Consts::frozen();
    let mut next = |s: &mut u64| { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; *s };
    for &depth in &[1usize, 2, 8, 16, DEPTH, 40, 63] {
        let cap = if depth >= 13 { 1u64 << 13 } else { 1u64 << depth };
        for seed in [0x1234_5678_9abc_def0u64, 0xDEAD_BEEF_CAFE_F00D, 0x0123_4567_89AB_CDEF] {
            let mut t = IndexedTree::with_depth(c.clone(), depth);
            let mut s = seed ^ (depth as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            let mut live: Vec<u64> = Vec::new();
            let span = 1u64 << depth;
            let probe = |t: &IndexedTree, idx: u64, is_live: bool| {
                let (inc, naive) = (t.path_at(idx), t.path(idx));
                assert_eq!(inc, naive, "path_at != path @ depth {depth} seed {seed:#x} idx {idx} live {is_live}");
                if is_live {
                    assert!(verify_membership(&c, &cm_idx(&c, idx), idx, &inc, &t.root()),
                        "incremental path fails membership @ depth {depth} idx {idx}");
                }
            };
            probe(&t, 0, false);
            probe(&t, span - 1, false);
            for _ in 0..(if depth <= 16 { 800u64 } else if depth <= 32 { 500 } else { 250 }) {
                let do_ins = live.is_empty() || (next(&mut s) & 3 != 0 && (live.len() as u64) < cap.min(64));
                if do_ins {
                    let idx = next(&mut s) % span;
                    t.insert_at(idx, cm_idx(&c, idx));
                    if !live.contains(&idx) { live.push(idx); }
                } else {
                    let idx = live.swap_remove((next(&mut s) as usize) % live.len());
                    t.remove_at(idx);
                }
                if let Some(&li) = live.first() { probe(&t, li, true); }
                let ai = next(&mut s) % span;
                probe(&t, ai, live.contains(&ai));
                probe(&t, 0, live.contains(&0));
                probe(&t, span - 1, live.contains(&(span - 1)));
            }
        }
    }
}

#[test]
fn crafted_shared_prefix() {
    let c = Consts::frozen();
    let mut t = IndexedTree::new(c.clone());
    let base = 0b1010 << (DEPTH - 5);
    let idxs: Vec<u64> = (0..40u64).map(|i| base | i).collect();
    for &idx in &idxs {
        t.insert_at(idx, cm_idx(&c, idx));
        assert_eq!(t.root(), t.root_full());
        assert!(t.check_no_orphans());
    }
    for &idx in idxs.iter().step_by(2) {
        t.remove_at(idx);
        assert_eq!(t.root(), t.root_full());
        assert!(t.check_no_orphans());
    }
}


#[test]
fn compaction_case_signatures() {
    let c = Consts::frozen();
    let mut t = IndexedTree::new(c.clone());
    assert_eq!(t.insert_at(5, cm_idx(&c, 5)), OpStats { case: Case::NewLeaf, puts: 1, deletes: 0 });
    assert_eq!(t.insert_at(5, cm_idx(&c, 99)), OpStats { case: Case::Update, puts: 0, deletes: 0 });
    assert_eq!(t.insert_at(7, cm_idx(&c, 7)), OpStats { case: Case::BranchSplit, puts: 2, deletes: 0 });
    assert!(t.check_no_orphans());
    assert_eq!(t.remove_at(7), OpStats { case: Case::SiblingLift, puts: 0, deletes: 2 });
    assert!(t.check_no_orphans());
    assert_eq!(t.remove_at(5), OpStats { case: Case::RemoveLast, puts: 0, deletes: 1 });
    assert_eq!(t.root(), t.root_full());
    assert_eq!(t.remove_at(9), OpStats { case: Case::Noop, puts: 0, deletes: 0 });
}


#[test]
fn cross_node_determinism() {
    let c = Consts::frozen();
    let blocks = sample_stream(&c);
    let run = |c: &Consts| {
        let mut st = State::new(c.clone());
        let mut roots = Vec::new();
        for b in &blocks {
            apply_block(&mut st, b).expect("valid block");
            roots.push((st.root(), st.alloc.h, st.alloc.free.clone()));
        }
        roots
    };
    let a = run(&c);
    let b = run(&c);
    assert_eq!(a, b, "two independent nodes, same stream -> identical (root, H, free) after every block");
}


#[test]
fn matured_coinbase_first_ordering() {
    let c = Consts::frozen();
    let mut st = State::new(c.clone());
    let cb0 = cm(&c, 900);
    let cb1 = cm(&c, 901);
    let out0 = cm(&c, 1);
    let out1 = cm(&c, 2);
    let block = Block { coinbase_matured: vec![cb0, cb1], txs: vec![tx(&[], &[out0, out1])] };
    apply_block(&mut st, &block).unwrap();
    assert_eq!(mi(&st, &cb0), 0);
    assert_eq!(mi(&st, &cb1), 1);
    assert_eq!(mi(&st, &out0), 2);
    assert_eq!(mi(&st, &out1), 3);
}


#[test]
fn reorg_revert_roundtrip() {
    let c = Consts::frozen();
    let mut st = State::new(c.clone());
    let seeds: Vec<Word> = (0..3).map(|s| cm(&c, 100 + s)).collect();
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &seeds)] }).unwrap();
    let root_p = st.root();
    let h_p = st.alloc.h;
    let free_p = st.alloc.free.clone();
    let map_p = st.map.clone();

    let new0 = cm(&c, 200);
    let new1 = cm(&c, 201);
    let q = Block { coinbase_matured: vec![], txs: vec![tx(&[seeds[1]], &[new0, new1])] };
    let journal = apply_block(&mut st, &q).unwrap();
    let root_q = st.root();
    assert_ne!(root_q, root_p);
    assert_eq!(mi(&st, &new0), 3, "deferred-free: same-block create takes a FRESH slot, not the freed 1");
    assert_eq!(mi(&st, &new1), 4, "then the next fresh high-water slot");
    assert!(st.alloc.free.contains(&1), "the spend's slot 1 is now committed-free (recyclable next block)");

    revert_block(&mut st, &journal);
    assert_eq!(st.root(), root_p, "revert restores the exact prior root");
    assert_eq!(st.alloc.h, h_p, "revert restores H (Fresh decrement)");
    assert_eq!(st.alloc.free, free_p, "revert restores the free-set");
    assert_eq!(st.map, map_p, "revert restores the map");

    apply_block(&mut st, &q).unwrap();
    assert_eq!(st.root(), root_q, "re-applying the reverted block reproduces the same root");
}


#[test]
fn reuse_keeps_depth_bounded() {
    let c = Consts::frozen();
    let mut st = State::new(c.clone());
    let mut prev = vec![cm(&c, 0), cm(&c, 1)];
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &prev)] }).unwrap();
    let mut peak_h = st.alloc.h;
    for k in 1..500u64 {
        let outs = vec![cm(&c, 1000 + 2 * k), cm(&c, 1000 + 2 * k + 1)];
        apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&prev, &outs)] }).unwrap();
        peak_h = peak_h.max(st.alloc.h);
        prev = outs;
    }
    assert_eq!(st.tree.live_count(), 2);
    assert_eq!(st.alloc.occupied_count(), 2);
    assert!(peak_h <= 4, "H bounded by peak-live (~2), not by total churn; got peak H = {peak_h}");
}


#[test]
fn deferred_free_next_block_reuse() {
    let c = Consts::frozen();
    let mut st = State::new(c.clone());
    let a = cm(&c, 10);
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &[a])] }).unwrap();
    assert_eq!(mi(&st, &a), 0);
    let b = cm(&c, 11);
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[a], &[b])] }).unwrap();
    assert_eq!(mi(&st, &b), 1, "same-block create takes a FRESH slot, NOT the just-freed 0 (deferred)");
    assert_eq!(st.alloc.h, 2, "H grew — a fresh slot was used, the freed slot 0 is deferred");
    assert!(st.alloc.free.contains(&0), "slot 0 is committed-free (recyclable from the next block)");
    let d = cm(&c, 12);
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &[d])] }).unwrap();
    assert_eq!(mi(&st, &d), 0, "the slot freed a PRIOR block is recycled (smallest free)");
    assert_eq!(st.alloc.h, 2, "H did not grow — slot 0 was recycled");
}


#[test]
fn capacity_boundary() {
    let mut a = Allocator { h: CAPACITY - 1, free: Default::default(), pending: Default::default(), holes: Default::default() };
    assert_eq!(a.allocate().unwrap(), Event::Fresh(CAPACITY - 1));
    assert_eq!(a.h, CAPACITY);
    assert_eq!(a.allocate(), Err(Reject::CapacityExhausted));
    a.free(5);
    assert_eq!(a.allocate().unwrap(), Event::Recycled(5));
    assert_eq!(a.allocate(), Err(Reject::CapacityExhausted));
}


#[test]
#[should_panic(expected = "double-free")]
fn double_free_panics() {
    let mut a = Allocator { h: 4, free: Default::default(), pending: Default::default(), holes: Default::default() };
    a.free(2);
    a.free(2);
}

#[test]
#[should_panic(expected = "not a handed-out slot")]
fn free_above_high_water_panics() {
    let mut a = Allocator { h: 4, free: Default::default(), pending: Default::default(), holes: Default::default() };
    a.free(9);
}


#[test]
fn c1_leaf_binds_index() {
    let c = Consts::frozen();
    let mut st = State::new(c.clone());
    let coins: Vec<Word> = (0..5).map(|s| cm(&c, s)).collect();
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &coins)] }).unwrap();
    let root = st.root();
    for (k, cmt) in coins.iter().enumerate() {
        let i = mi(&st, cmt);
        assert_eq!(i, k as u64);
        assert!(verify_membership(&c, cmt, i, &st.tree.path(i), &root), "membership at the right index");
    }
    let i0 = mi(&st, &coins[0]);
    let i1 = mi(&st, &coins[1]);
    assert!(!verify_membership(&c, &coins[0], i1, &st.tree.path(i1), &root), "wrong index must fail");
    assert!(verify_membership(&c, &coins[0], i0, &st.tree.path(i0), &root));
}


#[test]
fn c1e_freed_slot_reads_empty_not_ghost() {
    let c = Consts::frozen();
    let mut st = State::new(c.clone());
    let cc = cm(&c, 1);
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &[cc])] }).unwrap();
    let i = mi(&st, &cc);
    let other = cm(&c, 2);
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &[other])] }).unwrap();
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[cc], &[])] }).unwrap();
    let root = st.root();
    assert!(
        !verify_membership(&c, &cc, i, &st.tree.path(i), &root),
        "ghost-leaf: a slot freed in a prior committed block must read empty in R_pre"
    );
    let never = st.alloc.h + 5;
    assert!(!verify_membership(&c, &cc, never, &st.tree.path(never), &root));
    let cprime = cm(&c, 3);
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &[cprime])] }).unwrap();
    assert_eq!(mi(&st, &cprime), i, "the freed slot i is reused");
    let root2 = st.root();
    assert!(verify_membership(&c, &cprime, i, &st.tree.path(i), &root2), "new C′ at the reused slot verifies");
    assert!(!verify_membership(&c, &cc, i, &st.tree.path(i), &root2), "old C never re-proves at the reused slot");
}


#[test]
fn c2_double_spend_cross_block() {
    let c = Consts::frozen();
    let mut st = State::new(c.clone());
    let a = cm(&c, 1);
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &[a])] }).unwrap();
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[a], &[])] }).unwrap();
    let err = apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[a], &[])] });
    assert_eq!(err, Err(Reject::InputNotInState));
}

#[test]
fn c2_double_spend_same_block() {
    let c = Consts::frozen();
    let mut st = State::new(c.clone());
    let a = cm(&c, 1);
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &[a])] }).unwrap();
    let root_before = st.root();
    let block = Block { coinbase_matured: vec![], txs: vec![tx(&[a], &[]), tx(&[a], &[])] };
    assert_eq!(apply_block(&mut st, &block), Err(Reject::InputNotInState));
    assert_eq!(st.root(), root_before, "rejected block leaves state unchanged");
    assert_eq!(mi(&st, &a), 0, "the coin is still live after the rejected double-spend");
}


#[test]
fn c4_no_intra_block_spend() {
    let c = Consts::frozen();
    let mut st = State::new(c.clone());
    let child = cm(&c, 7);
    let block = Block { coinbase_matured: vec![], txs: vec![tx(&[], &[child]), tx(&[child], &[])] };
    assert_eq!(apply_block(&mut st, &block), Err(Reject::InputNotInState));
    assert_eq!(st.tree.live_count(), 0, "rejected block created nothing");
}


#[test]
fn c5_duplicate_value_is_allowed_multimap() {
    let c = Consts::frozen();
    let mut st = State::new(c.clone());
    let a = cm(&c, 1);
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &[a])] }).unwrap();
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &[a])] }).unwrap();
    assert_eq!(st.map[&ckey(&a)].len(), 2, "two coins of value a, at distinct indices");
    assert_eq!(st.map[&ckey(&a)], std::collections::BTreeSet::from([0u64, 1u64]));
    assert_eq!(st.tree.live_count(), 2);
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[a], &[])] }).unwrap();
    assert_eq!(st.map[&ckey(&a)], std::collections::BTreeSet::from([1u64]), "smallest-index coin consumed");
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[a], &[])] }).unwrap();
    assert!(!st.map.contains_key(&ckey(&a)), "no coins of value a remain");
    assert_eq!(apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[a], &[])] }),
        Err(Reject::InputNotInState), "spending an absent value rejects");
}

#[test]
fn c6_commitment_is_empty() {
    let c = Consts::frozen();
    let mut st = State::new(c.clone());
    let err = apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &[EMPTY])] });
    assert_eq!(err, Err(Reject::CommitmentIsEmpty));
}


#[test]
fn lite_h_tracks_peak_live() {
    let c = Consts::frozen();
    let mut st = State::new(c.clone());
    let live: Vec<Word> = (0..10).map(|s| cm(&c, s)).collect();
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &live)] }).unwrap();
    assert_eq!(st.alloc.h, 10);
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&live[2..], &[])] }).unwrap();
    assert_eq!(st.tree.live_count(), 2);
    let refill: Vec<Word> = (20..24).map(|s| cm(&c, s)).collect();
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &refill)] }).unwrap();
    assert_eq!(st.alloc.h, 10, "H plateaus at the peak-live (10), reusing freed slots — never ratchets");
    assert_eq!(st.alloc.occupied_count(), st.tree.live_count() as u64);
}


fn sample_stream(c: &Consts) -> Vec<Block> {
    let g = |s: u64| cm(c, s);
    vec![
        Block { coinbase_matured: vec![], txs: vec![tx(&[], &[g(1), g(2), g(3)])] },
        Block { coinbase_matured: vec![g(50), g(51)], txs: vec![tx(&[g(2)], &[g(4)])] },
        Block { coinbase_matured: vec![], txs: vec![tx(&[g(1), g(4)], &[g(5), g(6)])] },
    ]
}
