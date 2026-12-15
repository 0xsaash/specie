//! Checks that the stateful path follows a block's recorded slot placement, not the reference policy.
//! The scenario is one the reference allocator never produces: genesis holds one commitment twice,
//! block 1 spends the higher-index duplicate and writes outputs to sparse, out-of-order slots.
//! The adapter must hold exactly that state, with a root equal to the natively applied recorded
//! placement. A policy-placed successor, then a re-placed replacement after rollback, must
//! prove and fold. At every step the node-fed stateless fold must equal the adapter's aggregate.
//! Heavy (several block proofs, dev FRI); run with `--release` on a runner only.
use specie_fold::testkit::{signed_spend, Sm};
use specie_fold::bundle::STATE_DEPTH;
use specie_fold::*;
use specie_prover::hash::commitment_of_12;
use specie_prover::indexed_tree_w24::{BlockStateTree, EMPTY};
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL};
use specie_prover::tx_wire::{self, WireTx};

const CLASS: usize = 128;

fn spend(c: &Consts24, r: &mut Sm, a_in: u64, a_out: u64) -> (Word12, WireTx) {
    signed_spend(c, r, a_in, a_out, |_owner, inp, out| WireTx::v1(100, 1_000_000, vec![inp], vec![out]))
}

fn replace_placement(body: &[u8], f: impl FnOnce(&mut Vec<WireTx>)) -> Vec<u8> {
    let (_e, coinbase, matured, mut txs, releases, witnesses) =
        tx_wire::deserialize_producer_body_with_releases_and_witnesses_v2(body).expect("body parses");
    f(&mut txs);
    tx_wire::serialize_producer_body_full_v2(&coinbase, &matured, &txs, &releases, &witnesses)
}
fn placement_of(body: &[u8]) -> Vec<(Vec<u32>, Vec<u32>)> {
    let (_e, _cb, _m, txs, _r, _w) = tx_wire::deserialize_producer_body_with_releases_and_witnesses_v2(body).expect("body parses");
    txs.iter().map(|t| (t.inputs.iter().map(|i| i.idx).collect(), t.outputs.iter().map(|o| o.idx).collect())).collect()
}
fn out_cm(c: &Consts24, tx: &WireTx) -> Word12 { let o = &tx.outputs[0]; commitment_of_12(c, o.amount, &o.owner, &o.salt) }

#[test]
fn stateful_path_follows_an_alternative_recorded_placement_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0xA53_A17E);
    let a_in = 1_000u64;
    let a_out = a_in - realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let emission = EMISSION_INITIAL;

    let (cm_dup, tx_dup) = spend(&c, &mut r, a_in, a_out);
    let (cm1, tx1) = spend(&c, &mut r, a_in, a_out);
    let (cm2, tx2) = spend(&c, &mut r, a_in, a_out);
    let genesis_coins = vec![cm_dup, cm1, cm2, cm_dup];

    let mut prover = FoldProver::new(1);
    let genesis_root: Word12 = prover.seed_genesis(&genesis_coins);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut dummy = [0u8; specie_prover::header::HEADER_LEN];
    dummy[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());
    assert_eq!(prover.tree_leaf_at_for_test(0), cm_dup);
    assert_eq!(prover.tree_leaf_at_for_test(3), cm_dup, "the duplicate commitment sits at slots 0 and 3");

    let unplaced1 = tx_wire::serialize_producer_body(&[(emission, r.word())], &[tx_dup.clone(), tx1.clone()]);
    let policy1 = prover.place_body(&unplaced1, CLASS).expect("reference placement");
    assert_eq!(placement_of(&policy1), vec![(vec![0], vec![4]), (vec![1], vec![5])], "the reference policy: lowest duplicate, then the high-water mark");
    let body1 = replace_placement(&policy1, |txs| {
        txs[0].inputs[0].idx = 3;
        txs[0].outputs[0].idx = 9;
        txs[1].outputs[0].idx = 6;
    });
    assert_ne!(body1, policy1, "the recorded placement differs from the policy's");

    let seeded = || { let mut t = BlockStateTree::new(c.clone(), STATE_DEPTH); for cm in &genesis_coins { t.insert(*cm); } t.commit_block(); t };
    let (o_dup, o1) = (out_cm(&c, &tx_dup), out_cm(&c, &tx1));
    let recorded_root = { let mut t = seeded(); t.remove_at(3, &cm_dup); t.insert_at(9, o_dup); t.remove_at(1, &cm1); t.insert_at(6, o1); t.commit_block(); t.root() };
    let policy_root = { let mut t = seeded(); t.remove_at(0, &cm_dup); t.insert_at(4, o_dup); t.remove_at(1, &cm1); t.insert_at(5, o1); t.commit_block(); t.root() };
    assert_eq!(seeded().root(), genesis_root, "the native seed mirrors seed_genesis");
    assert_ne!(recorded_root, policy_root);

    let bundle1 = prover.derive_bundle_from_body(&body1, 1, CLASS).expect("bundle 1 (recorded placement)");
    let (wrap1, ring1) = prover.build_block_from_body(&dummy, &body1, CLASS).expect("the adapter proves a validly, non-policy placed block");
    let (r1, q1) = (prover.tree_root(), prover.ring_root());
    assert_eq!(r1, recorded_root, "the held state follows the RECORDED placement");
    assert_ne!(r1, policy_root, "and is NOT the reference allocator's state");
    assert_eq!(prover.tree_leaf_at_for_test(3), EMPTY, "the HIGHER duplicate (the recorded input slot) was consumed");
    assert_eq!(prover.tree_leaf_at_for_test(0), cm_dup, "the lower duplicate is untouched");
    assert_eq!(prover.tree_leaf_at_for_test(9), o_dup);
    assert_eq!(prover.tree_leaf_at_for_test(6), o1);
    for hole in [4u64, 5, 7, 8] { assert_eq!(prover.tree_leaf_at_for_test(hole), EMPTY, "slot {hole} stays an empty hole"); }
    let hdr1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&wrap1.public_inputs[42..54]), 0);
    let p1 = prover.prove_step(None, &wrap1, &ring1, &hdr1.pow_words().unwrap(), 0, Some((&genesis_root[..], &genesis_id))).expect("base step");
    assert!(prover.verify(p1.clone()));
    eprintln!("block 1 (alternative placement: input slot 3, outputs 9/6) proved; state follows the recorded slots");

    let after_block1 = prover.snapshot_for_test();

    let unplaced2 = tx_wire::serialize_producer_body(&[(emission, r.word())], &[tx2.clone()]);
    let body2a = prover.place_body(&unplaced2, CLASS).expect("the policy stays live on a sparse state");
    assert_eq!(placement_of(&body2a), vec![(vec![2], vec![1])], "true minimum over the freed slots (1, 3) and the holes (4,5 / 7,8)");
    let bundle2a = prover.derive_bundle_from_body(&body2a, 2, CLASS).expect("bundle 2a");
    let (wrap2a, ring2a) = prover.build_block_from_body(&dummy, &body2a, CLASS).expect("successor builds on the recorded state");
    let (r2a, q2a) = (prover.tree_root(), prover.ring_root());
    let o2 = out_cm(&c, &tx2);
    assert_eq!(prover.tree_leaf_at_for_test(1), o2);
    let hdr2a = mine_canonicity_header_ring(hdr1.id(), word_bytes12_kb(&r2a), word_bytes12_kb(&q2a), word_bytes12_kb(&wrap2a.public_inputs[42..54]), 1);
    let p2a = prover.prove_step(Some(&p1), &wrap2a, &ring2a, &hdr2a.pow_words().unwrap(), 0, None).expect("fold step (successor A)");
    assert!(prover.verify(p2a.clone()));
    let p2a_stateless = prover.fold_stateless(Some(&p1), &hdr2a.serialize(), &body2a, &bundle2a, CLASS).expect("stateless successor A");
    assert_eq!(p2a_stateless.public_inputs, p2a.public_inputs, "stateless successor A != adapter");
    eprintln!("successor A (policy on the sparse state → slot 1) proved; stateless == adapter");

    prover.restore_for_test(after_block1);
    assert_eq!(prover.tree_root(), r1, "rollback restores the block-1 state");
    let body2b = replace_placement(&body2a, |txs| { txs[0].outputs[0].idx = 7; });
    let bundle2b = prover.derive_bundle_from_body(&body2b, 2, CLASS).expect("bundle 2b");
    let (wrap2b, ring2b) = prover.build_block_from_body(&dummy, &body2b, CLASS).expect("the re-placed replacement builds after the rollback");
    let (r2b, q2b) = (prover.tree_root(), prover.ring_root());
    assert_ne!(r2b, r2a, "a different valid placement is a different state root");
    assert_eq!(prover.tree_leaf_at_for_test(7), o2);
    for free in [1u64, 3] { assert_eq!(prover.tree_leaf_at_for_test(free), EMPTY, "freed slot {free} stays free in the replacement"); }
    let hdr2b = mine_canonicity_header_ring(hdr1.id(), word_bytes12_kb(&r2b), word_bytes12_kb(&q2b), word_bytes12_kb(&wrap2b.public_inputs[42..54]), 2);
    let p2b = prover.prove_step(Some(&p1), &wrap2b, &ring2b, &hdr2b.pow_words().unwrap(), 0, None).expect("fold step (replacement B)");
    assert!(prover.verify(p2b.clone()));
    let p2b_stateless = prover.fold_stateless(Some(&p1), &hdr2b.serialize(), &body2b, &bundle2b, CLASS).expect("stateless replacement B");
    assert_eq!(p2b_stateless.public_inputs, p2b.public_inputs, "stateless replacement B != adapter");
    let probe = tx_wire::serialize_producer_body(&[(emission, r.word())], &[]);
    assert!(prover.place_body(&probe, CLASS).is_some(), "placement stays available after the replacement");
    eprintln!("rollback + re-placed replacement B (output → slot 7) proved; stateless == adapter");

    prover.reset_to_genesis_with(&genesis_coins);
    let p1_stateless = prover.fold_stateless(None, &hdr1.serialize(), &body1, &bundle1, CLASS).expect("stateless base step over the alternative placement");
    assert!(prover.verify(p1_stateless.clone()));
    assert_eq!(p1_stateless.public_inputs, p1.public_inputs, "stateless base step != adapter (alternative placement)");
    eprintln!("stateless base step == adapter for the alternative block 1");
}

#[test]
fn placement_expectations_hold_natively() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0xA53_A17E);
    let a_in = 1_000u64;
    let a_out = a_in - realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let (cm_dup, tx_dup) = spend(&c, &mut r, a_in, a_out);
    let (cm1, tx1) = spend(&c, &mut r, a_in, a_out);
    let (cm2, tx2) = spend(&c, &mut r, a_in, a_out);
    let mut t = BlockStateTree::new(c.clone(), STATE_DEPTH);
    for cm in [cm_dup, cm1, cm2, cm_dup] { t.insert(cm); }
    t.commit_block();
    let unplaced1 = tx_wire::serialize_producer_body(&[(EMISSION_INITIAL, r.word())], &[tx_dup.clone(), tx1.clone()]);
    let policy1 = specie_fold::prove::place_body_against(&t, &[], 1, &unplaced1, CLASS).expect("reference placement");
    assert_eq!(placement_of(&policy1), vec![(vec![0], vec![4]), (vec![1], vec![5])]);
    t.remove_at(3, &cm_dup); t.insert_at(9, out_cm(&c, &tx_dup)); t.remove_at(1, &cm1); t.insert_at(6, out_cm(&c, &tx1)); t.commit_block();
    let unplaced2 = tx_wire::serialize_producer_body(&[(EMISSION_INITIAL, r.word())], &[tx2.clone()]);
    let policy2 = specie_fold::prove::place_body_against(&t, &[], 2, &unplaced2, CLASS).expect("the policy stays live on a sparse state");
    assert_eq!(placement_of(&policy2), vec![(vec![2], vec![1])], "true minimum over the freed slots (1, 3) and the holes");
    let mut b = t.clone();
    b.remove_at(2, &cm2); b.insert_at(7, out_cm(&c, &tx2)); b.commit_block();
    assert_eq!((b.leaf_at(1), b.leaf_at(3)), (EMPTY, EMPTY));
}
