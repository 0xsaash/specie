//! Positive conformance fixture: a regtest chain (ring depth 3, 8 slots) of 9 blocks.
//! A coinbase deposited at block 1 matures inside the fixture at block 9, which reuses block 1's slot.
//! Pins both bundle paths: deposit (coinbase to ring slot, `ring_slot.leaf_old` and siblings) and
//! maturation (the block-9 bundle carries block 1's coinbase as the matured preimage, and its
//! `ring_slot.leaf_old` equals `leaf_of([block 1's coinbase])`, not the bare matured leaf).
//! The chain advances only through the canonical shared producer primitives, so the derived bytes
//! are the ones the node's `witness_bundle.cpp` must reproduce bit for bit.
//! Run with `--release`.

use specie_fold::bundle::{decode_bundle, encode_bundle};
use specie_fold::prove::derive_witness_bundle;
use specie_prover::air::block_tx24::{apply_seg_to_state, Op, Seg};
use specie_prover::hash::{coinbase_salt_12, commitment_of_12};
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2_w24::{Consts24, Word12, F, ZERO12};
use specie_prover::ring_w24::CoinbaseRing;

fn w0(v: u32) -> Word12 {
    let mut w = ZERO12;
    w[0] = F::new(v);
    w
}

const DEPTH: usize = 30;
const RING_DEPTH: usize = 3;
const RING_SLOTS: usize = 1 << RING_DEPTH;

struct BlockOut {
    bundle: specie_fold::bundle::WitnessBundle,
    coinbase_commitment: Word12,
}

fn step(
    c: &Consts24,
    tree: &mut BlockStateTree,
    ring: &mut CoinbaseRing,
    matured_buf: &mut [Vec<(u64, Word12, Word12)>],
    h: u64,
    cb_amount: u64,
    cb_owner: Word12,
) -> BlockOut {
    let slot = (h as usize) % RING_SLOTS;
    let cb_salt = coinbase_salt_12(c, h, 0);
    let coinbase_leaf = commitment_of_12(c, cb_amount, &cb_owner, &cb_salt);

    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: cb_amount, owner: cb_owner, salt: cb_salt }];
    for (amt, owner, salt) in &matured_buf[slot] {
        segs.push(Seg { op: Op::MaturedCoinbaseInsert, amount: *amt, owner: *owner, salt: *salt });
    }
    let active = vec![true; segs.len()];

    let bundle = derive_witness_bundle(tree, ring, matured_buf, &segs, &active, h);

    for (si, s) in segs.iter().enumerate() {
        apply_seg_to_state(c, tree, s, active[si]);
    }
    tree.commit_block();
    ring.push(slot, core::slice::from_ref(&coinbase_leaf));
    matured_buf[slot] = vec![(cb_amount, cb_owner, cb_salt)];

    BlockOut { bundle, coinbase_commitment: coinbase_leaf }
}

#[test]
fn regtest_chain_matures_a_coinbase_and_pins_the_bundle() {
    let c = Consts24::frozen();
    let mut tree = BlockStateTree::new(c.clone(), DEPTH);
    let mut ring = CoinbaseRing::new_with_depth(c.clone(), RING_DEPTH);
    let mut matured_buf: Vec<Vec<(u64, Word12, Word12)>> = vec![Vec::new(); RING_SLOTS];

    let n_blocks = (RING_SLOTS + 1) as u64;
    let mut blocks: Vec<BlockOut> = Vec::new();
    for h in 1..=n_blocks {
        let out = step(&c, &mut tree, &mut ring, &mut matured_buf, h, 50 + h, w0(h as u32));
        blocks.push(out);
    }

    for h in 1..RING_SLOTS {
        assert!(blocks[h - 1].bundle.matured.is_empty(), "block {h} must not mature anything (first ring cycle)");
    }

    let mat_block = &blocks[RING_SLOTS];
    let dep_block = &blocks[0];
    assert_eq!(mat_block.bundle.matured.len(), 1, "block 9 matures exactly block 1's coinbase");
    let m = &mat_block.bundle.matured[0];
    let m_commit = commitment_of_12(&c, m.amount, &m.owner, &m.salt);
    assert_eq!(m_commit, dep_block.coinbase_commitment, "matured preimage != block 1's deposited coinbase commitment");
    let dep_slot_leaf = CoinbaseRing::leaf_of(&c, core::slice::from_ref(&dep_block.coinbase_commitment));
    assert_ne!(
        dep_slot_leaf.to_vec(), dep_block.coinbase_commitment.to_vec(),
        "a one-output slot leaf is not the bare commitment — without this the assertion below is the 2one"
    );
    assert_eq!(
        mat_block.bundle.ring_slot.leaf_old, dep_slot_leaf,
        "ring_slot.leaf_old != leaf_of([block 1's coinbase]) (deposit→maturation ring weld broken)"
    );
    assert_eq!(mat_block.bundle.ring_slot.index, 1, "block 9 ring slot == 9 % 8 == 1");

    for (i, b) in blocks.iter().enumerate() {
        let bytes = encode_bundle(&b.bundle);
        let back = decode_bundle(&bytes, DEPTH as u8, RING_DEPTH as u8).expect("bundle decodes");
        assert_eq!(back, b.bundle, "block {} bundle encode/decode round-trip", i + 1);
    }

}
