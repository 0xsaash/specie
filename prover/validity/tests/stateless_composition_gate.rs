//! Gate: the stateless block-trace composition equals the tree-holding path, byte for byte.
//! The stateless `FoldCore` builds the block trace from bundle-derived inputs: `rp_sibs` from the
//! R_{H-1} wire stream, live siblings from `reconstruct_live_sibs`, and `r_new` from the header
//! claim. The tree-holding adapter (`roots_and_witnesses` then `build_from_witnesses`) builds it from
//! the held tree. Both must give identical traces and roots on an overlapping block, where the live
//! sibling stream genuinely differs from the R_{H-1} stream, and on a bridge-bearing block.
//! The negative branch feeds the wire siblings in as live siblings and must produce a different trace,
//! so the gate fails if live siblings are ever taken straight from `rp_sibs`.

use specie_prover::air::block_tx24::{
    build_from_witnesses, reconstruct_live_sibs, roots_and_witnesses, Op, Seg, SegWitness,
};
use specie_prover::hash::commitment_of_12;
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2_w24::{Consts24, Word12, F, ZERO12};

fn w0(v: u32) -> Word12 {
    let mut w = ZERO12;
    w[0] = F::new(v);
    w
}

/// Builds bundle-fed segment witnesses; can substitute wire siblings for live ones (negative).
fn bundle_witnesses(
    c: &Consts24,
    depth: usize,
    segs: &[Seg],
    active: &[bool],
    tree_wit: &[SegWitness],
    live_is_wire: bool,
) -> Vec<SegWitness> {
    let paths: Vec<(u64, Word12, Vec<Word12>)> =
        tree_wit.iter().map(|w| (w.idx, w.rprev_leaf, w.rp_sibs.clone())).collect();
    let (live, _implied_r_new) = reconstruct_live_sibs(c, depth, segs, active, &paths, None)
        .expect("well-formed R_{H-1} paths reconstruct");
    tree_wit
        .iter()
        .zip(live)
        .map(|(w, ls)| SegWitness {
            idx: w.idx,
            rprev_leaf: w.rprev_leaf,
            rp_sibs: w.rp_sibs.clone(),
            live_sibs: if live_is_wire { w.rp_sibs.clone() } else { ls },
        })
        .collect()
}

#[test]
fn stateless_composition_trace_equals_tree_path_on_overlap() {
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 0u64;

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

    let (tree_wit, r_old, r_new) = roots_and_witnesses(&c, &segs, &tree, &active);
    assert!(
        tree_wit.iter().any(|w| w.rp_sibs != w.live_sibs),
        "test block must exercise rp_sibs != live_sibs"
    );
    let (trace_ref, ro_ref, rn_ref) =
        build_from_witnesses(&c, depth, emission, &segs, &[], 0, &active, &[], 0, &tree_wit, r_old, r_new);

    let bundle_wit = bundle_witnesses(&c, depth, &segs, &active, &tree_wit, false);
    let (trace_bundle, ro_b, rn_b) =
        build_from_witnesses(&c, depth, emission, &segs, &[], 0, &active, &[], 0, &bundle_wit, r_old, r_new);

    assert_eq!(ro_b, ro_ref, "stateless r_old != tree r_old");
    assert_eq!(rn_b, rn_ref, "stateless r_new != tree r_new");
    assert_eq!(
        trace_bundle.values, trace_ref.values,
        "stateless-composed trace != tree-path trace on an overlapping block"
    );

    let bug_wit = bundle_witnesses(&c, depth, &segs, &active, &tree_wit, true);
    let (trace_bug, _, _) =
        build_from_witnesses(&c, depth, emission, &segs, &[], 0, &active, &[], 0, &bug_wit, r_old, r_new);
    assert_ne!(
        trace_bug.values, trace_ref.values,
        "gate has no teeth: SIB=RPSIB=bundle produced the SAME trace as the true live stream"
    );
}

#[test]
fn stateless_composition_covers_bridge_segments() {
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 0u64;

    let mut tree = BlockStateTree::new(c.clone(), depth);
    let spend = commitment_of_12(&c, 100, &w0(7), &w0(7));
    tree.insert(spend);
    tree.commit_block();

    let segs = vec![
        Seg { op: Op::OutputInsert, amount: 10, owner: w0(1), salt: w0(1) },
        Seg { op: Op::InputDeleteLock, amount: 100, owner: w0(7), salt: w0(7) },
        Seg { op: Op::BridgeLock, amount: 40, owner: w0(3), salt: w0(3) },
        Seg { op: Op::OutputInsert, amount: 20, owner: w0(2), salt: w0(2) },
        Seg { op: Op::BridgeRegister, amount: 0, owner: w0(4), salt: w0(4) },
    ];
    let active = vec![true; segs.len()];

    let (tree_wit, r_old, r_new) = roots_and_witnesses(&c, &segs, &tree, &active);
    assert!(
        tree_wit.iter().any(|w| w.rp_sibs != w.live_sibs),
        "bridge block must still exercise an overlapping op (teeth)"
    );
    assert!(
        segs.iter().any(|s| matches!(s.op, Op::BridgeLock | Op::BridgeRegister)),
        "must include the Untouched bridge ops"
    );
    assert!(
        segs.iter().any(|s| s.op == Op::InputDeleteLock),
        "must include the v2 lock-spend delete branch"
    );

    let (trace_ref, ro_ref, rn_ref) =
        build_from_witnesses(&c, depth, emission, &segs, &[], 0, &active, &[], 0, &tree_wit, r_old, r_new);

    let bundle_wit = bundle_witnesses(&c, depth, &segs, &active, &tree_wit, false);
    let (trace_bundle, ro_b, rn_b) =
        build_from_witnesses(&c, depth, emission, &segs, &[], 0, &active, &[], 0, &bundle_wit, r_old, r_new);
    assert_eq!(ro_b, ro_ref, "bridge: stateless r_old != tree r_old");
    assert_eq!(rn_b, rn_ref, "bridge: stateless r_new != tree r_new");
    assert_eq!(
        trace_bundle.values, trace_ref.values,
        "bridge-bearing bundle-fed trace != tree-fed trace (Untouched/lock S-stream diverged)"
    );

    let bug_wit = bundle_witnesses(&c, depth, &segs, &active, &tree_wit, true);
    let (trace_bug, _, _) =
        build_from_witnesses(&c, depth, emission, &segs, &[], 0, &active, &[], 0, &bug_wit, r_old, r_new);
    assert_ne!(trace_bug.values, trace_ref.values, "bridge: gate has no teeth (SIB=RPSIB=bundle did not diverge)");
}
