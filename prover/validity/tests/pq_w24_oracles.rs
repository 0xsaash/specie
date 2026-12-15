//! Gates the three width-24 (12-limb) test-oracle modules: the stateful sorted-indexed-tree
//! nullifier set, the 128-slot coinbase ring, and the executionRoot op-table helpers.
//! The tests check structural behaviour (splice, non-membership, push/pop, path-to-root) and pin
//! consensus goldens: the ring genesis root, the nullifier sentinel leaf, and the ring root of a
//! fixed-leaf fixture shared with the C++ gate. Run with
//! cargo test --release --test pq_w24_oracles -- --nocapture.

use specie_prover::exec_root::exec_root_w24::{exec_leaf_12, exec_root_12, op_word_12, pad_leaf_12};
use specie_prover::nullifier_w24::{hexw, word_of, Nullifier};
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};
use specie_prover::ring_w24::{q_genesis, CoinbaseRing, RING_DEPTH};

const RING_Q_GENESIS: &str =
    "7d4c31d106a60a1731fa077e5db28ce02f25ab6d628bcf68354847186281a3160b83cc2f2df9fd613a4b80a54be0d65c";
const RING_SLOT5_FIXED_LEAF_ROOT: &str =
    "792c94dc5206a91f6a3f6bfb12cafffb2d30e0ec5c4020516fca6b3c0eda66e0101619734b6568cd6b209deb3e76f118";
const NF_SENTINEL_LEAF: &str =
    "391386b0473e8bcd0873e002052bc5d008aa3cfb082453997ba48a4c611e50ac6cfc401d083d759106ba31df0d317a58";


#[test]
fn nullifier_seeded_root_sentinel_splice_nonmembership_revert() {
    let c = Consts24::frozen();
    let cid = word_of(0xC0DE);

    let t0 = Nullifier::seeded();
    let genesis_root = t0.root(&c);
    let sentinel_leaf = specie_prover::nullifier_w24::leaf_hash(&c, &t0.leaves[&0]);
    println!("nullifier seeded/genesis root = {}", hexw(&genesis_root));
    println!("nullifier sentinel leaf       = {}", hexw(&sentinel_leaf));

    assert_eq!(hexw(&sentinel_leaf), NF_SENTINEL_LEAF, "nullifier sentinel leaf drift");
    let z = specie_prover::nullifier_w24::zero_ladder(&c);
    assert_ne!(genesis_root, z[30], "sentinel-seeded nullifier != empty-tree R_genesis");

    let mut t = Nullifier::seeded();
    for k in [1u32, 6, 5] {
        let nf = word_of(k);
        let v = specie_prover::nullifier_w24::nf_key(&c, &cid, &nf);
        let pre_root = t.root(&c);
        let low = t.low_leaf(&v);
        let low_leaf = t.leaves[&low].clone();

        assert!(specie_prover::nullifier_w24::word_lt_12(&low_leaf.v, &v), "low.v < v");
        assert!(
            specie_prover::nullifier_w24::is_infinity_12(&low_leaf.next_value)
                || specie_prover::nullifier_w24::word_lt_12(&v, &low_leaf.next_value),
            "v < low.next_value (or +inf)"
        );
        let low_leaf_hash = specie_prover::nullifier_w24::leaf_hash(&c, &low_leaf);
        let low_path = t.path(&c, low);
        assert_eq!(
            Nullifier::root_from_path(&c, low, &low_leaf_hash, &low_path),
            pre_root,
            "low-leaf path recomputes pre-insert root"
        );

        let j = t.insert(&c, &cid, &nf).expect("valid insert");
        let new_leaf_hash = specie_prover::nullifier_w24::leaf_hash(&c, &t.leaves[&j]);
        let post_root = t.root(&c);
        assert_eq!(
            Nullifier::root_from_path(&c, j, &new_leaf_hash, &t.path(&c, j)),
            post_root,
            "new-leaf path recomputes post-insert root"
        );
        assert_ne!(post_root, pre_root, "insert moves the root");
    }
    assert!(t.contains_key(&specie_prover::nullifier_w24::nf_key(&c, &cid, &word_of(5))));
    assert!(!t.contains_key(&specie_prover::nullifier_w24::nf_key(&c, &cid, &word_of(99))));
    let before = t.root(&c);
    assert!(t.insert(&c, &cid, &word_of(1)).is_err(), "replay must reject");
    assert_eq!(t.root(&c), before, "rejected replay leaves root intact");

    let tip = t.root(&c);
    let cp = t.checkpoint();
    t.insert(&c, &cid, &word_of(20)).unwrap();
    t.insert(&c, &cid, &word_of(2)).unwrap();
    assert_ne!(t.root(&c), tip);
    t.revert_to(cp);
    assert_eq!(t.root(&c), tip, "disconnect restores the exact prior nullifierRoot");
    assert!(!t.contains_key(&specie_prover::nullifier_w24::nf_key(&c, &cid, &word_of(20))));
}


/// Recomputes a ring root from a slot leaf and its sibling path, as a verifier folds it.
fn ring_root_from_path(c: &Consts24, slot: usize, leaf: &Word12, path: &[Word12]) -> Word12 {
    let mut node = *leaf;
    let mut idx = slot;
    for sib in path {
        node = if idx & 1 == 0 { hash_two_n12(c, &node, sib) } else { hash_two_n12(c, sib, &node) };
        idx >>= 1;
    }
    node
}

#[test]
fn ring_q_genesis_push_pop_path_root() {
    let c = Consts24::frozen();

    let qg = q_genesis(&c);
    println!("ring q_genesis (z_8)          = {}", hexw(&qg));
    assert_eq!(hexw(&qg), RING_Q_GENESIS, "ring q_genesis (z_8) drift");
    let mut z = ZERO12;
    for _ in 0..(RING_DEPTH + 1) { z = hash_two_n12(&c, &z, &z); }
    assert_eq!(qg, z, "q_genesis == z_(RING_DEPTH+1) under the two-lane leaf");

    let mut ring = CoinbaseRing::new(c.clone());
    assert_eq!(ring.root(), qg, "fresh ring == q_genesis");
    let slot = 5usize;
    let coins = [word_of(11), word_of(22)];
    ring.push(slot, &coins);
    let populated = ring.root();
    assert_ne!(populated, qg, "push moves the ring root");

    {
        let mut fx = CoinbaseRing::new(c.clone());
        let leaf: Word12 = core::array::from_fn(|i| specie_prover::poseidon2_w24::F::new(i as u32 + 1));
        fx.push(5, &[leaf]);
        println!("ring slot5 fixed-leaf root    = {}", hexw(&fx.root()));
        assert_eq!(hexw(&fx.root()), RING_SLOT5_FIXED_LEAF_ROOT, "ring slot5 fixed-leaf root drift");
        fx.pop(5);
        assert_eq!(fx.root(), qg, "after pop the ring returns to q_genesis");
    }

    let mut single = CoinbaseRing::new(c.clone());
    single.push(3, &[word_of(7)]);
    assert_eq!(single.leaf(3), hash_two_n12(&c, &word_of(7), &ZERO12),
               "one-coin slot leaf = h2(c, ZERO)");
    assert_ne!(single.leaf(3), word_of(7), "the leaf is NOT the bare commitment (arity-binding)");
    assert_eq!(single.leaf(0), hash_two_n12(&c, &ZERO12, &ZERO12), "empty slot leaf = h2(ZERO, ZERO)");
    assert_ne!(single.leaf(0), ZERO12, "an empty slot's leaf is NOT ZERO (arity-binding)");
    assert_ne!(single.leaf(3), single.leaf(0), "one coin and empty give DIFFERENT leaves");

    let mut f = coins[0];
    for it in &coins[1..] { f = hash_two_n12(&c, &f, it); }
    assert_eq!(ring.leaf(slot), f, "slot leaf = the coinbase-commitment fold");

    let path = ring.path(slot);
    assert_eq!(path.len(), RING_DEPTH);
    assert_eq!(ring_root_from_path(&c, slot, &ring.leaf(slot), &path), populated,
        "slot path recomputes the ring root");

    let popped = ring.pop(slot);
    assert_eq!(popped, coins.to_vec(), "pop returns the pushed commitments");
    assert_eq!(ring.root(), qg, "pop empties the slot, root back to q_genesis");
}


#[test]
fn exec_root_leaf_and_root() {
    let c = Consts24::frozen();

    let com = word_of(42);
    let leaf = exec_leaf_12(&c, 1, &com);
    assert_eq!(leaf, hash_two_n12(&c, &op_word_12(1), &com), "exec leaf = h2_12([op,0^11], C)");
    assert_ne!(exec_leaf_12(&c, 0, &com), leaf, "op_type binds the leaf");
    assert_ne!(exec_leaf_12(&c, 1, &word_of(43)), leaf, "commitment binds the leaf");
    println!("exec leaf (op=1, C=42)        = {}", hexw(&leaf));

    let empty = exec_root_12(&c, &[]);
    assert_eq!(empty, pad_leaf_12(&c), "empty op set roots to the single pad leaf");

    let ops = [
        (0u32, word_of(100)),
        (1u32, word_of(200)),
        (2u32, word_of(300)),
    ];
    let root = exec_root_12(&c, &ops);
    let l0 = exec_leaf_12(&c, ops[0].0, &ops[0].1);
    let l1 = exec_leaf_12(&c, ops[1].0, &ops[1].1);
    let l2 = exec_leaf_12(&c, ops[2].0, &ops[2].1);
    let l3 = pad_leaf_12(&c);
    let n = |left: &Word12, right: &Word12, h: u32, i: u32| {
        specie_prover::exec_root::exec_root_w24::node_12(&c, left, right, h, i)
    };
    let p0 = n(&l0, &l1, 0, 0);
    let p1 = n(&l2, &l3, 0, 1);
    let expect = n(&p0, &p1, 1, 0);
    assert_eq!(root, expect, "exec_root_12 = DOM_EXEC-tweaked Merkle root over padded op leaves");
    assert_ne!(root, empty);
    println!("exec_root (3 ops)             = {}", hexw(&root));
}
