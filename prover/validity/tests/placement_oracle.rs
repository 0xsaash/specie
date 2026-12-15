//! Tests the index-keyed oracle's consensus placement applicator `apply_block_placed`
//! against the reference producer policy `assign_placement` (the smallest-free-slot allocator).
//! It pins that:
//! - the policy's placement applied through the placed path gives exactly the legacy root;
//! - two different valid placements of the same transactions are different valid blocks;
//! - every placement rule (range, input slot, output slot, empty commitment) has an isolating negative;
//! - equal commitments at distinct slots are each consumable, since inputs are keyed by slot;
//! - sparse placement at the last index does not exhaust the policy, and revert is the exact inverse.
use specie_prover::indexed_tree_w24::*;
use specie_prover::poseidon2_w24::{Consts24 as Consts, Word12 as Word, F};

fn c() -> Consts { Consts::frozen() }
fn cm(seed: u64) -> Word { core::array::from_fn(|j| F::new((seed as u32).wrapping_mul(2654435761).wrapping_add(j as u32).wrapping_add(1))) }
fn tx(inputs: &[Word], outputs: &[Word]) -> Tx { Tx { inputs: inputs.to_vec(), outputs: outputs.to_vec() } }
fn ptx(inputs: &[(Word, u64)], outputs: &[(Word, u64)]) -> PlacedTx { PlacedTx { inputs: inputs.to_vec(), outputs: outputs.to_vec() } }
fn blk(txs: Vec<PlacedTx>) -> PlacedBlock { PlacedBlock { coinbase_matured: vec![], txs } }

fn seeded() -> (State, Word, Word, Word) {
    let mut st = State::new(c());
    let (a, b, d) = (cm(1), cm(2), cm(3));
    apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![tx(&[], &[a, b, d])] }).unwrap();
    assert_eq!(st.tree.get(0), a); assert_eq!(st.tree.get(1), b); assert_eq!(st.tree.get(2), d);
    (st, a, b, d)
}

#[test]
fn policy_placement_matches_legacy_apply() {
    let mut legacy = State::new(c());
    let mut placed = State::new(c());
    let mut live: Vec<Word> = Vec::new();
    let mut seed = 100u64;
    let mut x = 0x9E37_79B9_7F4A_7C15u64;
    let mut rnd = || { x ^= x << 13; x ^= x >> 7; x ^= x << 17; x };
    for round in 0..60u64 {
        let n_in = if live.len() >= 2 { (rnd() % 3) as usize } else { 0 };
        let mut inputs = Vec::new();
        for _ in 0..n_in { let k = (rnd() as usize) % live.len(); inputs.push(live.remove(k)); }
        let n_out = 1 + (rnd() % 3) as usize;
        let outputs: Vec<Word> = (0..n_out).map(|_| { seed += 1; cm(seed) }).collect();
        let matured: Vec<Word> = if round % 5 == 0 { seed += 1; vec![cm(seed)] } else { vec![] };
        let block = Block { coinbase_matured: matured.clone(), txs: vec![tx(&inputs, &outputs)] };
        let pb = assign_placement(&placed, &block).expect("policy places a valid block");
        let jl = apply_block(&mut legacy, &block).expect("legacy applies");
        let jp = apply_block_placed(&mut placed, &pb).expect("placed applies");
        assert_eq!(legacy.root(), placed.root(), "round {round}: policy placement reproduces the legacy root");
        assert_eq!(placed.alloc.h, legacy.alloc.h, "round {round}: high-water mark agrees");
        assert_eq!(placed.alloc.next_free(), legacy.alloc.next_free(), "round {round}: the next policy slot agrees");
        assert!(placed.alloc.holes.is_empty(), "round {round}: the policy's own placement never skips a slot");
        assert_eq!(jl.len(), jp.len(), "one journal entry per op");
        live.extend(outputs); live.extend(matured);
    }
}

#[test]
fn sparse_placement_keeps_the_producer_policy_live() {
    let mut st = State::new(c());
    let top = CAPACITY - 1;
    apply_block_placed(&mut st, &blk(vec![ptx(&[], &[(cm(1), top)])])).expect("a coin at the last index is a valid placement");
    assert_eq!(st.alloc.h, CAPACITY, "the high-water mark moved past the last index");
    assert_eq!(st.alloc.holes.iter().next(), Some((&0, &top)), "the skipped range is ONE hole");
    assert_eq!(st.alloc.next_free(), Some(0), "the policy still sees slot 0 as empty");
    let block = Block { coinbase_matured: vec![], txs: vec![tx(&[], &[cm(2), cm(3)])] };
    let p2 = assign_placement(&st, &block).expect("the policy places despite the sparse high write (not CapacityExhausted)");
    assert_eq!(p2.txs[0].outputs.iter().map(|(_, i)| *i).collect::<Vec<_>>(), vec![0, 1], "lowest empty slots first");
    let j2 = apply_block_placed(&mut st, &p2).expect("applies");
    assert_eq!(st.alloc.holes.iter().next(), Some((&2, &top)), "the hole shrank from the bottom");
    let j3 = apply_block_placed(&mut st, &blk(vec![ptx(&[(cm(1), top)], &[(cm(4), 2)])])).expect("applies");
    assert!(st.alloc.free.contains(&top) && st.alloc.next_free() == Some(3), "freed top slot committed; the minimum empty slot is 3");
    let block = Block { coinbase_matured: vec![], txs: vec![tx(&[], &[cm(5)])] };
    let p4 = assign_placement(&st, &block).expect("places");
    assert_eq!(p4.txs[0].outputs[0].1, 3, "the policy takes the lowest hole slot before the freed top slot");
    revert_block_placed(&mut st, &j3);
    assert_eq!(st.tree.get(top), cm(1));
    assert_eq!(st.alloc.next_free(), Some(2), "rebuilt: slot 2 is the minimum empty slot again");
    assert!(st.alloc.free.is_empty() && st.alloc.pending.is_empty(), "rebuilt: no stale free-set");
    let _ = j2;
    let mut t = BlockStateTree::new(c(), DEPTH);
    t.insert_at(top, cm(10));
    t.commit_block();
    assert_eq!(t.next_index(), 0, "BlockStateTree: a coin at the last index leaves slot 0 as the next policy slot");
    assert_eq!(t.insert(cm(11)), 0);
    t.insert_at(5, cm(12));
    assert_eq!(t.insert(cm(13)), 1, "holes are consumed from the bottom; a recorded write inside a hole splits it");
    assert_eq!(t.next_index(), 2);
}

#[test]
fn two_valid_placements_are_two_different_valid_blocks() {
    let (st0, a, _b, _d) = seeded();
    let e = cm(10);
    let mut s1 = st0.clone();
    apply_block_placed(&mut s1, &blk(vec![ptx(&[(a, 0)], &[(e, 3)])])).unwrap();
    let mut s2 = st0.clone();
    apply_block_placed(&mut s2, &blk(vec![ptx(&[(a, 0)], &[(e, 7)])])).unwrap();
    assert_ne!(s1.root(), s2.root(), "different placements ⇒ different roots");
    assert_eq!(s1.tree.get(3), e); assert_eq!(s2.tree.get(7), e); assert_eq!(s2.tree.get(3), EMPTY);
}

#[test]
fn placement_negatives_each_isolated() {
    let (st0, a, b, _d) = seeded();
    let e = cm(10);
    let run = |block: PlacedBlock| { let mut s = st0.clone(); let r = apply_block_placed(&mut s, &block); assert_eq!(s.root(), st0.root(), "rejected block leaves the state untouched"); r };
    assert_eq!(run(blk(vec![ptx(&[(a, 0)], &[(e, CAPACITY)])])), Err(Reject::IndexOutOfRange));
    assert_eq!(run(blk(vec![ptx(&[(a, CAPACITY)], &[(e, 3)])])), Err(Reject::IndexOutOfRange));
    assert_eq!(run(blk(vec![ptx(&[(a, 1)], &[(e, 3)])])), Err(Reject::InputSlotMismatch));
    assert_eq!(run(blk(vec![ptx(&[(a, 5)], &[(e, 3)])])), Err(Reject::InputSlotMismatch));
    assert_eq!(run(blk(vec![ptx(&[(a, 0), (a, 0)], &[(e, 3)])])), Err(Reject::InputSlotConsumed));
    assert_eq!(run(blk(vec![ptx(&[(a, 0)], &[(e, 3)]), ptx(&[(a, 0)], &[(cm(11), 4)])])), Err(Reject::InputSlotConsumed));
    assert_eq!(run(blk(vec![ptx(&[(a, 0)], &[(e, 3)]), ptx(&[(e, 3)], &[(cm(11), 4)])])), Err(Reject::InputSlotMismatch));
    assert_eq!(run(blk(vec![ptx(&[(a, 0)], &[(e, 1)])])), Err(Reject::OutputSlotOccupied));
    assert_eq!(run(blk(vec![ptx(&[(a, 0)], &[(e, 0)])])), Err(Reject::OutputSlotOccupied));
    assert_eq!(run(blk(vec![ptx(&[(a, 0)], &[(e, 3), (cm(11), 3)])])), Err(Reject::OutputSlotOccupied));
    assert_eq!(run(blk(vec![ptx(&[(a, 0)], &[(EMPTY, 3)])])), Err(Reject::CommitmentIsEmpty));
    let _ = b;
}

#[test]
fn equal_commitments_at_distinct_slots_both_consumable() {
    let mut st = State::new(c());
    let a = cm(1);
    apply_block_placed(&mut st, &blk(vec![ptx(&[], &[(a, 0), (a, 1)])])).unwrap();
    assert_eq!(st.map.get(&ckey(&a)).map(|s| s.len()), Some(2));
    let e = cm(10);
    let mut s1 = st.clone();
    apply_block_placed(&mut s1, &blk(vec![ptx(&[(a, 0), (a, 1)], &[(e, 2)])])).unwrap();
    assert_eq!(s1.tree.get(0), EMPTY); assert_eq!(s1.tree.get(1), EMPTY); assert!(s1.map.get(&ckey(&a)).is_none());
    let mut s2 = st.clone();
    apply_block_placed(&mut s2, &blk(vec![ptx(&[(a, 0)], &[(e, 2)]), ptx(&[(a, 1)], &[(cm(11), 3)])])).unwrap();
    let mut s3 = st.clone();
    assert_eq!(apply_block_placed(&mut s3, &blk(vec![ptx(&[(a, 0), (a, 0)], &[(e, 2)])])), Err(Reject::InputSlotConsumed));
    assert_eq!(apply_block_placed(&mut s3, &blk(vec![ptx(&[(a, 2)], &[(e, 3)])])), Err(Reject::InputSlotMismatch));
}

#[test]
fn placed_revert_is_the_exact_inverse() {
    let (st0, a, _b, d) = seeded();
    let root0 = st0.root();
    let mut st = st0.clone();
    let block = PlacedBlock { coinbase_matured: vec![(cm(20), 9)], txs: vec![ptx(&[(a, 0), (d, 2)], &[(cm(21), 5), (cm(22), 0)])] };
    assert_eq!(apply_block_placed(&mut st, &block), Err(Reject::OutputSlotOccupied));
    assert_eq!(st.root(), root0, "a rejected block rolls back completely");
    let block = PlacedBlock { coinbase_matured: vec![(cm(20), 9)], txs: vec![ptx(&[(a, 0), (d, 2)], &[(cm(21), 5), (cm(22), 6)])] };
    let j = apply_block_placed(&mut st, &block).unwrap();
    assert_ne!(st.root(), root0);
    assert_eq!(j.len(), 5);
    revert_block_placed(&mut st, &j);
    assert_eq!(st.root(), root0, "revert restores the root");
    assert_eq!(st.tree.get(0), a); assert_eq!(st.tree.get(2), d); assert_eq!(st.tree.get(9), EMPTY);
    assert_eq!(st.map.get(&ckey(&a)).map(|s| s.contains(&0)), Some(true));
}
