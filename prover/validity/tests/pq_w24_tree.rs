//! Tests the width-24 state-tree oracle (indexed_tree_w24), the state layer under block_tx24.
//! Checks that the incremental root equals a naive rebuild after every operation, across depths;
//! that a path from path_at verifies with verify_membership (and a wrong leaf does not);
//! and that block-state apply/commit defers slot reuse until commit_block().
//! Run with `--release`.

use specie_prover::indexed_tree_w24::*;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12};

fn cm_idx(c: &Consts24, idx: u64) -> Word12 {
    let a: Word12 = core::array::from_fn(|j| F::new((0xC0FFEE00u32).wrapping_add(idx as u32).wrapping_add(j as u32).wrapping_add(1)));
    hash_two_n12(c, &a, &a)
}

#[test]
fn w24_a1_incremental_matches_naive() {
    let c = Consts24::frozen();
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
            }
            assert_eq!(t.root(), IndexedTree::with_depth(c.clone(), depth).root(), "drained == empty, depth {depth}");
        }
    }
}

#[test]
fn w24_membership_path_verifies() {
    let c = Consts24::frozen();
    let mut t = IndexedTree::with_depth(c.clone(), DEPTH);
    let idxs = [0u64, 1, 5, 100, 999, (1 << 20) - 1];
    for &i in &idxs {
        t.insert_at(i, cm_idx(&c, i));
    }
    let root = t.root();
    for &i in &idxs {
        let sibs = t.path_at(i);
        assert!(verify_membership(&c, &cm_idx(&c, i), i, &sibs, &root), "path_at ⊢ membership at {i}");
        assert!(!verify_membership(&c, &cm_idx(&c, i + 7), i, &sibs, &root), "forged leaf rejected at {i}");
    }
}

#[test]
fn w24_block_state_deferred_free() {
    let c = Consts24::frozen();
    let mut bst = BlockStateTree::new(c.clone(), DEPTH);
    let a = cm_idx(&c, 1);
    let b = cm_idx(&c, 2);
    let ia = bst.insert(a);
    let ib = bst.insert(b);
    assert_ne!(ia, ib, "distinct slots");
    bst.remove(&a);
    let cc = cm_idx(&c, 3);
    let ic = bst.insert(cc);
    assert_ne!(ic, ia, "freed slot NOT reused within the block (deferred-free)");
    bst.commit_block();
    let d = cm_idx(&c, 4);
    let id = bst.insert(d);
    assert_eq!(id, ia, "after commit, the freed slot is recycled (smallest-free)");
}
