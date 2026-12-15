//! Checks the block_tx24 AIR's new root against an independent recompute of the final leaf set.
//!
//! At the consensus depth of 30, a block that recycles a slot freed in a prior block is proved and
//! verified. The AIR's r_new must equal the root of a fresh tree with each surviving coin placed at
//! the index the deferred-free allocator assigns in segment order. This pins the composition of
//! recycling and the incremental root transition, which component tests alone would not catch.
//! Run with --release.

use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::config::{make_config, V3Config};
use specie_prover::hash::commitment_of_12;
use specie_prover::indexed_tree_w24::{BlockStateTree, IndexedTree, DEPTH};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};

fn w(tag: u32) -> Word12 {
    core::array::from_fn(|j| F::new(tag.wrapping_mul(0x9E37_79B9).wrapping_add(j as u32).wrapping_add(1)))
}

/// A test coin (amount, owner, salt); its leaf is the commitment of those three.
#[derive(Clone, Copy)]
struct Coin {
    amount: u64,
    owner: Word12,
    salt: Word12,
}
impl Coin {
    fn new(tag: u32, amount: u64) -> Self {
        Coin { amount, owner: w(tag), salt: w(tag ^ 0x5555) }
    }
    fn leaf(&self, c: &Consts24) -> Word12 {
        commitment_of_12(c, self.amount, &self.owner, &self.salt)
    }
    fn seg(&self, op: Op) -> Seg {
        Seg { op, amount: self.amount, owner: self.owner, salt: self.salt }
    }
}

/// Root of a fresh depth-30 tree with each (index, coin) placed directly.
fn reference_root(c: &Consts24, live: &[(u64, Coin)]) -> Word12 {
    let mut t = IndexedTree::with_depth(c.clone(), DEPTH);
    for (i, coin) in live {
        t.insert_at(*i, coin.leaf(c));
    }
    t.root()
}

/// Proves and verifies the block AIR on segs from start; returns the AIR's (r_old, r_new).
fn prove_block(c: &Consts24, emission: u64, segs: &[Seg], start: &BlockStateTree) -> (Word12, Word12) {
    let cfg = make_config();
    let (trace, r_old, r_new) = block::build_trace_on(c, DEPTH, emission, segs, start);
    assert_eq!(r_old, start.root(), "entering root must equal the start tree root");
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };
    let total = (segs.len() * (DEPTH + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs(c, &r_old, &r_new, emission, segs);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "depth-30 block_tx24 transition must verify"
    );
    (r_old, r_new)
}

#[test]
fn v4_block_conformance_hgrowth_depth30() {
    let c = Consts24::frozen();
    let (a, b, cc) = (Coin::new(1, 100), Coin::new(2, 100), Coin::new(3, 100));
    let (cb, z) = (Coin::new(10, 50), Coin::new(11, 40));

    let mut start = BlockStateTree::new(c.clone(), DEPTH);
    assert_eq!(start.insert(a.leaf(&c)), 0);
    assert_eq!(start.insert(b.leaf(&c)), 1);
    assert_eq!(start.insert(cc.leaf(&c)), 2);
    start.commit_block();

    let segs = vec![
        cb.seg(Op::CoinbaseInsert),
        b.seg(Op::InputDelete),
        z.seg(Op::OutputInsert),
    ];
    let (_r_old, r_new) = prove_block(&c, 50, &segs, &start);

    let expected = reference_root(&c, &[(0, a), (2, cc), (3, z)]);
    assert_eq!(r_new, expected, "H-growth: AIR r_new must equal the naive depth-30 reference root");
}

#[test]
fn v4_block_conformance_recycling_depth30() {
    let c = Consts24::frozen();
    let (a, b, cc) = (Coin::new(21, 100), Coin::new(22, 100), Coin::new(23, 100));
    // spec: rule:validtx
    let (z, wc) = (Coin::new(30, 70_000), Coin::new(31, 60_000));
    let cb = Coin::new(32, 50);

    let mut start = BlockStateTree::new(c.clone(), DEPTH);
    assert_eq!(start.insert(a.leaf(&c)), 0);
    assert_eq!(start.insert(b.leaf(&c)), 1);
    assert_eq!(start.insert(cc.leaf(&c)), 2);
    start.remove(&b.leaf(&c));
    start.commit_block();
    assert_eq!(start.next_index(), 1, "smallest free slot is the recycled 1");

    let segs = vec![
        cb.seg(Op::CoinbaseInsert),
        a.seg(Op::InputDelete),
        z.seg(Op::OutputInsert),
        wc.seg(Op::OutputInsert),
    ];
    let (_r_old, r_new) = prove_block(&c, 50, &segs, &start);

    let expected = reference_root(&c, &[(1, z), (2, cc), (3, wc)]);
    assert_eq!(r_new, expected, "recycling: AIR r_new must equal the naive depth-30 reference root");
}
