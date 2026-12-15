//! Byte-equality gate for `derive_witness_bundle`: its S stream must equal the R_{H-1} witnesses
//! read by an independent tree walk.
//! The production S stream comes from `s_witness_streams`, so it cannot also be the oracle. The oracle
//! here is a separate walk in the test (`index_of`, `next_index`, `path_at` on a mutating clone), so a
//! bug in `s_witness_streams` or in the bundle mapping shows up as a disagreement. The block mixes a
//! coinbase, a matured coinbase, a spend and outputs, and the test asserts that the delete path and an
//! overlapping op occur. It also round-trips the bundle through the codec. Run with `--release`.

use specie_fold::bundle::{decode_bundle, encode_bundle};
use specie_fold::prove::derive_witness_bundle;
use specie_prover::air::block_tx24::{apply_seg_to_state, seg_leaves, Op, Seg};
use specie_prover::hash::commitment_of_12;
use specie_prover::indexed_tree_w24::{BlockStateTree, EMPTY};
use specie_prover::poseidon2_w24::{Consts24, Word12, F, ZERO12};
use specie_prover::ring_w24::CoinbaseRing;

fn w0(v: u32) -> Word12 {
    let mut w = ZERO12;
    w[0] = F::new(v);
    w
}

fn tree_walk_oracle(
    c: &Consts24,
    tree0: &BlockStateTree,
    segs: &[Seg],
    active: &[bool],
) -> Vec<(u64, Word12, Vec<Word12>, Vec<Word12>)> {
    let rprev = tree0.clone();
    let mut live = tree0.clone();
    let mut out = Vec::with_capacity(segs.len());
    for (si, s) in segs.iter().enumerate() {
        let seg_active = active.is_empty() || active[si];
        let (c_leaf, _insert_leaf) = seg_leaves(c, s);
        let is_del = seg_active && matches!(s.op, Op::InputDelete | Op::InputDeleteLock);
        let idx = if is_del { live.index_of(&c_leaf) } else { live.next_index() };
        let rp_sibs = rprev.path_at(idx);
        let live_sibs = live.path_at(idx);
        let rprev_leaf = if is_del { c_leaf } else { EMPTY };
        out.push((idx, rprev_leaf, rp_sibs, live_sibs));
        apply_seg_to_state(c, &mut live, s, seg_active);
    }
    out
}

#[test]
fn derive_bundle_s_stream_byte_equals_independent_tree_walk() {
    let c = Consts24::frozen();
    let depth = 30usize;
    let ring_depth = 3usize;
    let h = 3u64;

    let mut tree = BlockStateTree::new(c.clone(), depth);
    let spend = commitment_of_12(&c, 100, &w0(7), &w0(7));
    tree.insert(spend);
    tree.commit_block();
    let ring = CoinbaseRing::new_with_depth(c.clone(), ring_depth);
    let mut matured_buf: Vec<Vec<(u64, Word12, Word12)>> = vec![Vec::new(); 1usize << ring_depth];
    let slot = (h as usize) % (1usize << ring_depth);
    matured_buf[slot] = vec![(50, w0(1), w0(2))];

    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: 50, owner: w0(9), salt: w0(9) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: 40, owner: w0(8), salt: w0(8) },
        Seg { op: Op::InputDelete, amount: 100, owner: w0(7), salt: w0(7) },
        Seg { op: Op::OutputInsert, amount: 10, owner: w0(1), salt: w0(1) },
        Seg { op: Op::OutputInsert, amount: 20, owner: w0(2), salt: w0(2) },
    ];
    let active = vec![true; segs.len()];

    let bundle = derive_witness_bundle(&tree, &ring, &matured_buf, &segs, &active, h);
    let oracle = tree_walk_oracle(&c, &tree, &segs, &active);

    assert_eq!(bundle.s_paths.len(), segs.len(), "one S_entry per AIR segment");
    assert_eq!(oracle.len(), segs.len());
    assert!(
        segs.iter().any(|s| s.op == Op::MaturedCoinbaseInsert),
        "the mix MUST include a matured coinbase"
    );
    assert!(
        oracle.iter().any(|(_, rprev_leaf, _, _)| *rprev_leaf != EMPTY),
        "the mix MUST include a delete (spend) — else the delete-leaf path is untested"
    );
    assert!(
        oracle.iter().any(|(_, _, rp, live)| rp != live),
        "the block MUST exercise an overlapping op (rp_sibs != live_sibs)"
    );

    assert_eq!(bundle.ring_slot.index, slot as u32, "ring slot index == h % RING_SLOTS");
    assert_eq!(bundle.matured.len(), 1);
    assert_eq!(
        (bundle.matured[0].amount, bundle.matured[0].owner, bundle.matured[0].salt),
        (50, w0(1), w0(2)),
        "matured preimage == the seeded slot"
    );

    for (i, (entry, (idx, rprev_leaf, rp_sibs, live_sibs))) in bundle.s_paths.iter().zip(oracle.iter()).enumerate() {
        assert_eq!(entry.index, *idx, "S_entry[{i}] index != oracle idx");
        assert_eq!(&entry.leaf, rprev_leaf, "S_entry[{i}] leaf != oracle R_{{H-1}} leaf");
        assert_eq!(&entry.siblings, rp_sibs, "S_entry[{i}] siblings != oracle rp_sibs (R_{{H-1}} stream)");
        if rp_sibs != live_sibs {
            assert_ne!(&entry.siblings, live_sibs, "S_entry[{i}] must ship rp_sibs, NOT the live path");
        }
    }

    let bytes = encode_bundle(&bundle);
    let back = decode_bundle(&bytes, depth as u8, ring_depth as u8).expect("bundle must decode");
    assert_eq!(back, bundle, "encode/decode round-trip");
}
