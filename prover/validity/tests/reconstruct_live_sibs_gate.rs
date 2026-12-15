//! Checks that `reconstruct_live_sibs` matches the full-tree witness on blocks with overlapping ops.
//! The state-transition fold's sibling paths are not on the wire. The prover rebuilds them from the
//! previous-root path stream plus the ops, replaying a sparse scratch tree. If that rebuild differed
//! from the live siblings the consensus builder reads, the fold would prove a different new root.
//! The tests use two inserts and a spend whose paths overlap. They also check the native anchor
//! pre-check: valid paths pass; a wrong entering root or a tampered sibling gives `AnchorMismatch`.

use specie_prover::air::block_tx24::{reconstruct_live_sibs, s_witness_streams, Op, ReconstructError, Seg};
use specie_prover::hash::commitment_of_12;
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2_w24::{Consts24, Word12, F, ZERO12};

fn w0(v: u32) -> Word12 {
    let mut w = ZERO12;
    w[0] = F::new(v);
    w
}

#[test]
fn reconstruct_live_sibs_matches_full_tree_on_overlap() {
    let c = Consts24::frozen();
    let depth = 30usize;

    let mut tree = BlockStateTree::new(c.clone(), depth);
    let spend = commitment_of_12(&c, 100, &w0(7), &w0(7));
    tree.insert(spend);
    tree.commit_block();

    let segs = vec![
        Seg { op: Op::OutputInsert, amount: 10, owner: w0(1), salt: w0(1) },
        Seg { op: Op::OutputInsert, amount: 20, owner: w0(2), salt: w0(2) },
        Seg { op: Op::InputDelete, amount: 100, owner: w0(7), salt: w0(7) },
    ];
    let active = vec![true; segs.len()];

    let sw = s_witness_streams(&c, &segs, tree.clone(), &active);
    assert!(
        sw.iter().any(|w| w.rp_sibs != w.live_sibs),
        "test block must exercise rp_sibs != live_sibs"
    );

    let paths: Vec<(u64, Word12, Vec<Word12>)> =
        sw.iter().map(|w| (w.idx, w.rprev_leaf, w.rp_sibs.clone())).collect();
    let (reconstructed, implied_r_new) = reconstruct_live_sibs(&c, depth, &segs, &active, &paths, None)
        .expect("well-formed R_{H-1} paths reconstruct without a missing sibling");

    assert_eq!(reconstructed.len(), sw.len());
    for (i, (recon, w)) in reconstructed.iter().zip(sw.iter()).enumerate() {
        assert_eq!(recon, &w.live_sibs, "seg[{i}]: reconstructed live sibs != full-tree live sibs");
    }

    let (_full_wit, _r_old, native_r_new) =
        specie_prover::air::block_tx24::roots_and_witnesses(&c, &segs, &tree, &active);
    assert_eq!(
        implied_r_new.expect("this block touches a leaf ⇒ Some(R′)"),
        native_r_new,
        "reconstruct's implied R′ != the full-tree post-block root"
    );
}

#[test]
fn anchor_precheck_catches_wrong_anchor_without_false_rejecting_valid() {
    let c = Consts24::frozen();
    let depth = 30usize;
    let mut tree = BlockStateTree::new(c.clone(), depth);
    let spend = commitment_of_12(&c, 100, &w0(7), &w0(7));
    tree.insert(spend);
    tree.commit_block();
    let r_old = tree.root();

    let segs = vec![
        Seg { op: Op::OutputInsert, amount: 10, owner: w0(1), salt: w0(1) },
        Seg { op: Op::OutputInsert, amount: 20, owner: w0(2), salt: w0(2) },
        Seg { op: Op::InputDelete, amount: 100, owner: w0(7), salt: w0(7) },
    ];
    let active = vec![true; segs.len()];
    let sw = s_witness_streams(&c, &segs, tree.clone(), &active);
    let paths: Vec<(u64, Word12, Vec<Word12>)> =
        sw.iter().map(|w| (w.idx, w.rprev_leaf, w.rp_sibs.clone())).collect();

    assert!(
        reconstruct_live_sibs(&c, depth, &segs, &active, &paths, Some(r_old)).is_ok(),
        "valid R_{{H-1}} paths must PASS the anchor check (no false-reject)"
    );

    let bad_root = w0(0xDEAD);
    assert_eq!(
        reconstruct_live_sibs(&c, depth, &segs, &active, &paths, Some(bad_root)),
        Err(ReconstructError::AnchorMismatch { seg: 0 }),
        "paths anchored to r_old must NOT reconstruct to a different claimed entering root"
    );

    let mut corrupt = paths.clone();
    corrupt[0].2[0] = w0(0xBEEF);
    assert_eq!(
        reconstruct_live_sibs(&c, depth, &segs, &active, &corrupt, Some(r_old)),
        Err(ReconstructError::AnchorMismatch { seg: 0 }),
        "a tampered R_{{H-1}} sibling must fail the anchor check"
    );
}
