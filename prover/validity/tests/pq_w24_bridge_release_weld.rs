//! Anti-double-release weld between block_tx24's BRIDGE_RELEASE (op-4) and the nullifier set.
//! block_tx24 proves the op-4 leaf h2([4, tx_index, idx, gross], h2(RC, nf)), exposing nf via the
//! op-digest. The nullifier component proves nf is not already released (nf not in Q, a low-leaf
//! non-membership) and splices it (Q -> Q'). Without that check the same remote burn could be
//! released twice.
//! Like the lock weld, this is a verifier-checked cross-component equality. The test drives both
//! sides from one nf, proves the splice in-circuit, and shows replaying nf has no valid Q'.
//! It also checks the AIR rejects a release at or below the aggregate lag height.
//! Run with --release.

mod common;
use p3_uni_stark::{prove, verify, prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::air::registry_transition24 as rt;
use specie_prover::config::{make_config, V3Config};
use specie_prover::hash::bridge_derived_salt_12;
use specie_prover::nullifier_w24::{leaf_hash, nf_key, Nullifier, DEPTH};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}
fn bits_of(index: u64) -> Vec<bool> {
    (0..DEPTH).map(|l| (index >> l) & 1 == 1).collect()
}

/// Builds, proves and verifies a block_tx24 op-4 release for nf.
fn prove_release_block(c: &Consts24, depth: usize, emission: u64, nf: &Word12, r: &mut SmallRng) -> bool {
    use specie_prover::hash::coinbase_salt_12;
    use specie_prover::state_machine::AGG_LAG;
    let cfg = make_config();
    let rfee1 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let rsalt = bridge_derived_salt_12(c, nf);
    let h = AGG_LAG + 1;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(r), salt: coinbase_salt_12(c, h, 0) },
        Seg { op: Op::InputDelete, amount: 5_000, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::OutputInsert, amount: 5_000 - rfee1, owner: nd12(r), salt: nd12(r) },
        Seg::bridge_release(c, *nf, 25_000, h, nd12(r)),
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, h);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace_expiry(c, depth, emission, &segs, &[], 0, &[], &[], h);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: h };
    let db = (segs.len() * (depth + 2)).next_power_of_two().trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let mut pis = block::public_inputs(c, &r_old, &r_new, emission, &segs);
    pis[block::PI_HEIGHT] = F::new((h & 0xFFFF) as u32);
    pis[block::PI_HEIGHT + 1] = F::new(((h >> 16) & 0xFFFF) as u32);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok()
}

/// Proves the low-leaf splice inserting nf into q in-circuit; returns the post-splice root.
fn prove_low_leaf_splice(c: &Consts24, q: &Nullifier, chain_id: &Word12, nf: &Word12) -> Word12 {
    let cfg = make_config();
    let air = rt::RegistryTransition24Air { c: c.clone() };
    let v = nf_key(c, chain_id, nf);
    let low = q.low_leaf(&v);
    let leaf_old = leaf_hash(c, &q.leaves[&low]);
    let root_prev = q.root(c);
    let path = q.path(c, low);
    let bits = bits_of(low);
    let new_index = q.h;
    let spliced = specie_prover::nullifier_w24::Leaf { v: q.leaves[&low].v, next_index: new_index, next_value: v };
    let leaf_new = leaf_hash(c, &spliced);
    let (o, n) = rt::roots(c, &leaf_old, &leaf_new, &path, &bits);
    assert_eq!(o, root_prev, "low-leaf old fold == Q_prev");
    let pis = rt::public_inputs(&leaf_old, &leaf_new, &o, &n, &bits);
    let trace = rt::build_trace(c, &leaf_old, &leaf_new, &path, &bits);
    let p = prove(&cfg, &air, trace, &pis);
    assert!(verify(&cfg, &air, &p, &pis).is_ok(), "the low-leaf splice fold must verify");
    n
}

#[test]
fn w24_bridge_release_nullifier_weld() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xB1_DEAD_BEEF);

    let cid = nd12(&mut r);
    let nf = nd12(&mut r);

    assert!(prove_release_block(&c, depth, emission, &nf, &mut r),
        "the block_tx24 op-4 release proof must verify");

    let mut q = Nullifier::seeded();
    assert!(!q.contains_key(&nf_key(&c, &cid, &nf)), "a fresh nf is NonMem in Q");
    let spliced_root = prove_low_leaf_splice(&c, &q, &cid, &nf);
    let idx = q.insert(&c, &cid, &nf).expect("first release: nf inserts (NonMem holds)");
    assert_ne!(q.root(&c), spliced_root, "the full insert (splice + append) advances past the low-leaf splice");
    let _ = idx;

    assert!(q.contains_key(&nf_key(&c, &cid, &nf)), "after the first release, nf's key is present in Q");
    assert!(q.insert(&c, &cid, &nf).is_err(),
        "REPLAY: releasing the same nf again is rejected (anti-double-release)");
    let root_after_reject = q.root(&c);

    assert!(q.insert(&c, &cid, &nf).is_err() && q.root(&c) == root_after_reject,
        "a rejected replay does not mutate Q");

    let nf2 = nd12(&mut r);
    assert!(prove_release_block(&c, depth, emission, &nf2, &mut r), "a distinct nf2 release verifies");
    assert!(q.insert(&c, &cid, &nf2).is_ok(), "a distinct nf2 inserts (its own NonMem)");
}

/// A release block is rejected at height AGG_LAG and accepted at AGG_LAG+1.
#[test]
fn ramp_release_height_gate() {
    use specie_prover::hash::{coinbase_salt_12, commitment_of_12};
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::state_machine::AGG_LAG;
    let c = Consts24::frozen();
    let depth = DEPTH;
    let constraints_hold_at = |height: u64| -> common::Outcome {
        let mut r = SmallRng::seed_from_u64(0xA24 ^ height);
        let nf: Word12 = core::array::from_fn(|_| F::new(r.random::<u32>()));
        let rsalt = bridge_derived_salt_12(&c, &nf);
        let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
        let (del_amt, del_o, del_s): (u64, Word12, Word12) =
            (5_000, core::array::from_fn(|_| F::new(r.random::<u32>())), core::array::from_fn(|_| F::new(r.random::<u32>())));
        let mut tree = BlockStateTree::new(c.clone(), depth);
        tree.insert(commitment_of_12(&c, del_amt, &del_o, &del_s));
        let od: Word12 = core::array::from_fn(|_| F::new(r.random::<u32>()));
        let cbo: Word12 = core::array::from_fn(|_| F::new(r.random::<u32>()));
        let rdo: Word12 = core::array::from_fn(|_| F::new(r.random::<u32>()));
        let mut segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: 50, owner: cbo, salt: coinbase_salt_12(&c, height, 0) },
            Seg { op: Op::InputDelete, amount: del_amt, owner: del_o, salt: del_s },
            Seg { op: Op::OutputInsert, amount: del_amt - rfee, owner: od, salt: nd12(&mut r) },
            Seg::bridge_release(&c, nf, 25_000, height, rdo),
        ];
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, height);
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, 50, &segs, &tree, height);
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height };
        let mut pis = block::public_inputs(&c, &r_old, &r_new, 50, &segs);
        pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32);
        pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
        common::constraint_outcome(&air, &trace, &pis)
    };
    common::assert_constraint_rejected("a release at height == AGG_LAG MUST be rejected", constraints_hold_at(AGG_LAG));
    common::assert_proves("the SAME release at height == AGG_LAG+1 MUST be accepted", constraints_hold_at(AGG_LAG + 1));
    let past24 = (1u64 << 24) + AGG_LAG + 1;
    common::assert_proves(
            "a release past 2^24 MUST be accepted — the 24-bit slack was the cliff",
            constraints_hold_at(past24));
    let near_max = specie_prover::air::fork_domain_model::SCHEDULE_HEIGHT_MAX - 1;
    common::assert_proves(
            "and at the top of the declared height domain (SCHEDULE_HEIGHT_MAX − 1)",
            constraints_hold_at(near_max));
    common::assert_constraint_rejected("the height gate must still bind", constraints_hold_at(AGG_LAG));
    println!("release height gate OK: release rejected at h=AGG_LAG ({AGG_LAG}), accepted at h=AGG_LAG+1 ({}), \
              and accepted past 2^24 ({past24}) and at the domain top ({near_max})", AGG_LAG + 1);
}
