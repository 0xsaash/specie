//! End-to-end bridge test: a REGISTER block followed by a LOCK block in the same chain,
//! through the stateful FoldProver (build_block_from_body, base prove_step, fold prove_step, verify).
//! It exercises the fold step (prev=Some, condition=true), the cross-block registry thread (block 1
//! registers a chain and advances the registry root; block 2 locks into it, taking that root as its
//! reg_in via the carried IVC state), and the lock path (build_lock_aggregate / seed_lock).
//! Run with --release (dev FRI).

use specie_fold::*;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, release_fee, vsize, AGG_LAG, BASE_FEE_GENESIS};
use specie_prover::tx_wire::{self, LockFields, RegParams, WireTx};

use specie_fold::fold_rc::FoldFailReason;
use specie_fold::pipeline::{make_batch_burn_bundle, wrap_real_batch_burn_cached};
use specie_prover::bridge_verify::BatchBurnWitness;
use specie_fold::testkit::{fold_noop_coinbase_block, signed_spend, Sm};

const CLASS: usize = 128;

#[test]
fn bridge_register_then_lock_stateful_roundtrip_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0xB10C_2C10);

    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let a_in = reg_fee + rfee + 500_000;
    let sec_reg = specie_prover::state_machine::sec_fee(0, a_in);
    let a_out = a_in - reg_fee - rfee - sec_reg;
    let fee_max = 1_000u64;
    let emission = specie_prover::state_machine::EMISSION_INITIAL;

    let mut prover = FoldProver::new(1);

    let probe_cid: Word12 = core::array::from_fn(|i| F::new(0x100 + i as u32));
    let probe_bid: Word12 = core::array::from_fn(|i| F::new(0x200 + i as u32));
    let (probe_bundle, _) = make_batch_burn_bundle(
        probe_cid, ZERO12, ZERO12,
        &[BatchBurnWitness::new(1, ZERO12, probe_bid )]);
    let vk_commit = wrap_vk_commit_field(&wrap_real_batch_burn_cached(&probe_bundle).0);

    let params = RegParams {
        burn_contract: r.word(),
        anchor_genesis: r.word(), recovery_rule: r.word(), release_vk_commit: vk_commit, envelope_version: 1, staleness_window: 100,
    };
    let chain_id = params.chain_id(&c);

    let cb1 = r.word();
    let (coin1, tx1) = signed_spend(&c, &mut r, a_in, a_out, |_owner, inp, out| {
        WireTx::bridge_register(fee_max, 1_000_000, vec![inp], vec![out], params.clone())
    });
    let body1 = tx_wire::serialize_producer_body(&[(emission + sec_reg, cb1)], &[tx1]);

    let a_lock = 300_000u64;
    let rfee_lock = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let lock_fee_max = 250_000u64;
    let lock_a_in = 400_000u64;
    let sec_lock = specie_prover::state_machine::sec_fee(0, lock_a_in);
    let lock_a_out = lock_a_in - rfee_lock - a_lock - sec_lock;
    let dest_l = r.word(); let nonce_l = dest_l;
    let cb2 = r.word();
    let (coin2, tx2) = signed_spend(&c, &mut r, lock_a_in, lock_a_out, |_owner, inp, out| {
        WireTx::bridge_lock(lock_fee_max, 1_000_000, vec![inp], vec![out],
            LockFields { chain_id, a_lock, mint_selector: 7, dest: dest_l, nonce: nonce_l })
    });
    let body2 = tx_wire::serialize_producer_body(&[(emission + sec_lock, cb2)], &[tx2]);

    let genesis_root: Word12 = prover.seed_genesis(&[coin1, coin2]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let mut hdr = [0u8; specie_prover::header::HEADER_LEN];
    hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());

    let body1 = prover.place_body(&body1, CLASS).expect("reference placement");
    let (wrap1, ring1) = prover.build_block_from_body(&hdr, &body1, CLASS).expect("register block reconstructs");
    let (r1, q1) = (prover.tree_root(), prover.ring_root());
    let br1 = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &core::array::from_fn(|i| wrap1.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    assert_eq!(prover.height(), 1);
    let hdr1 = mine_canonicity_header_ring_bridge(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&wrap1.public_inputs[42..54]), word_bytes12_kb(&br1), 0);
    let pw1 = hdr1.pow_words().unwrap();
    let p1 = prover.prove_step(None, &wrap1, &ring1, &pw1, 0, Some((&genesis_root[..], &genesis_id)))
        .expect("prove_step base (register)");

    let body2 = prover.place_body(&body2, CLASS).expect("reference placement");
    let bundle2 = prover.derive_bundle_from_body(&body2, 2, CLASS).expect("derive bundle2 (lock, stream-2)");
    assert!(matches!(bundle2.bridge.as_slice(), [specie_fold::bundle::BridgeWitness::Lock(_)]), "bundle2 must carry the Lock witness");
    let (wrap2, ring2) = prover.build_block_from_body(&hdr, &body2, CLASS).expect("lock block reconstructs");
    let (r2, q2) = (prover.tree_root(), prover.ring_root());
    let br2 = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &core::array::from_fn(|i| wrap2.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    assert_eq!(prover.height(), 2);
    assert_ne!(br1, br2, "the lock advanced the registry ⇒ bridgeRoot changed between blocks");
    let hdr2 = mine_canonicity_header_ring_bridge(hdr1.id(), word_bytes12_kb(&r2), word_bytes12_kb(&q2), word_bytes12_kb(&wrap2.public_inputs[42..54]), word_bytes12_kb(&br2), 1);
    let pw2 = hdr2.pow_words().unwrap();
    let p2 = prover.prove_step(Some(&p1), &wrap2, &ring2, &pw2, 0, None)
        .expect("prove_step fold (lock) — threads reg1 → block 2 reg_in, welds bd_out, commits bridgeRoot");

    assert!(prover.verify(p2.clone()), "the register→lock aggregate must verify under the fold VK");

    let p2_fold = prover
        .fold_stateless(Some(&p1), &hdr2.serialize(), &body2, &bundle2, CLASS)
        .expect("fold_stateless must fold the lock block from its stream-2 bundle");
    assert!(prover.verify(p2_fold.clone()), "the STATELESS lock aggregate must verify under the fold VK");
    assert_eq!(
        p2_fold.public_inputs, p2.public_inputs,
        "the stateless bridge fold PIs != the adapter fold — the stream-2 bridge path diverged"
    );

    let mut prev_p = p2.clone();
    let mut prev_id = hdr2.id();
    for h in 3..=AGG_LAG {
        let cbh = r.word();
        let (p_h, hdr_h) = fold_noop_coinbase_block(&mut prover, &hdr, CLASS, &prev_p, prev_id, emission, &cbh, (h - 1) as u32);
        assert_eq!(prover.height(), h, "no-op block advanced to height {h}");
        prev_p = p_h;
        prev_id = hdr_h.id();
    }

    let rel_h = AGG_LAG + 1;
    let gross = 40_002u64;
    let rel_fee = release_fee(rel_h, gross);
    let dest: Word12 = r.word();
    let burn_id: Word12 = r.word();
    let nf = specie_prover::bridge_verify::expected_nf(&c, &chain_id, &burn_id);
    let (batch_bundle, _) = make_batch_burn_bundle(
        chain_id, params.anchor_genesis, params.burn_contract,
        &[BatchBurnWitness { gross_amount: gross, dest_owner: dest, burn_id,
            domain: specie_prover::signing_domain::trace_signing_domain(),
        }]);
    let (burn_d, burn_p) = wrap_real_batch_burn_cached(&batch_bundle);
    let pw: Vec<Word12> = params.param_words();
    let witness = specie_fold::ReleaseWitness {
        burn_vo: burn_d.verifier_only.clone(),
        burn_proof: burn_p,
        param_words: core::array::from_fn(|i| pw[i]),
    };
    let cbr = r.word();
    let rel = specie_prover::tx_wire::WireReleaseGross { chain_id, gross, dest, nf, idx: 0 };
    let batch_w = witness.to_batch_wire(1).expect("release witness serializes to the batch wire form");
    let body_rel = tx_wire::serialize_producer_body_batch_v2(&[(emission + rel_fee, cbr)], &[], &[], &[rel], &[batch_w.clone()]);

    let body_rel = prover.place_body(&body_rel, CLASS).expect("reference placement");
    let rel_idx = tx_wire::deserialize_producer_body_batch_v2(&body_rel).expect("placed release body parses").4[0].idx;
    let bundle_rel = prover.derive_bundle_from_body(&body_rel, rel_h, CLASS).expect("derive bundle_rel (release, stream-2)");
    assert!(matches!(bundle_rel.bridge.as_slice(), [specie_fold::bundle::BridgeWitness::Release { .. }]), "bundle_rel must carry the Release witness");

    let (wrapr, ringr) = prover.build_block_from_body(&hdr, &body_rel, CLASS).expect("release block via WIRE ingress reconstructs + proves");
    let (rr, qr) = (prover.tree_root(), prover.ring_root());
    let brr = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &core::array::from_fn(|i| wrapr.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    assert_eq!(prover.height(), rel_h, "the REAL release lands at the first post-ramp height (AGG_LAG+1)");
    assert_eq!(prover.registry().balance(&chain_id), a_lock - gross, "the release DEBITED the reserve by the GROSS");
    let hdrr = mine_canonicity_header_ring_bridge(prev_id, word_bytes12_kb(&rr), word_bytes12_kb(&qr), word_bytes12_kb(&wrapr.public_inputs[42..54]), word_bytes12_kb(&brr), (rel_h - 1) as u32);
    let pr = prover.prove_step(Some(&prev_p), &wrapr, &ringr, &hdrr.pow_words().unwrap(), 0, None)
        .expect("prove_step fold (release) — debits the reserve, inserts the nullifier, commits bridgeRoot");
    assert!(prover.verify(pr.clone()), "the register→lock→(march)→release aggregate must verify under the fold VK");
    eprintln!("PROBE: register→lock→(ramp march)→release chain proved + folded + verified at post-ramp height {rel_h} (bridge-in LIVE)");

    let pr_fold = prover
        .fold_stateless(Some(&prev_p), &hdrr.serialize(), &body_rel, &bundle_rel, CLASS)
        .expect("fold_stateless must fold the release block from its stream-2 bundle + body burn proof");
    assert!(prover.verify(pr_fold.clone()), "the STATELESS release aggregate must verify under the fold VK");
    assert_eq!(
        pr_fold.public_inputs, pr.public_inputs,
        "the stateless release fold PIs != the adapter fold — the stream-2 release path diverged"
    );
    eprintln!("PROBE: STATELESS release fold == adapter fold (stream-2 release path LIVE end-to-end)");

    let (bad_bundle, _) = make_batch_burn_bundle(
        chain_id, params.anchor_genesis, params.burn_contract,
        &[BatchBurnWitness { gross_amount: gross + 1, dest_owner: dest, burn_id,
            domain: specie_prover::signing_domain::trace_signing_domain(),
        }]);
    let (bad_burn_d, bad_burn_p) = wrap_real_batch_burn_cached(&bad_bundle);
    let bad_witness = specie_fold::ReleaseWitness {
        burn_vo: bad_burn_d.verifier_only.clone(), burn_proof: bad_burn_p, param_words: core::array::from_fn(|i| pw[i]),
    };
    let bad_batch_w = bad_witness.to_batch_wire(1).expect("bad release witness serializes to the batch wire form");
    let body_bad = tx_wire::serialize_producer_body_batch_v2(&[(emission + rel_fee, r.word())], &[], &[],
        &[specie_prover::tx_wire::WireReleaseGross { chain_id, gross, dest, nf, idx: rel_idx }], &[bad_batch_w]);
    let bad = prover.fold_stateless(Some(&prev_p), &hdrr.serialize(), &body_bad, &bundle_rel, CLASS);
    assert_eq!(bad, Err(FoldFailReason::StateRootUnreachable),
        "a burn attesting a WRONG amount must reject GRACEFULLY via the stateless native-π-gate (rc 13), not panic and not at the codec");
    eprintln!("PROBE NEG: wrong-PI burn (amount mismatch) rejected pre-prove by the stateless native-π-gate (graceful, no panic, no block STARK)");


    let parse_reject_line = {
        let truncated = &body_rel[..body_rel.len() / 2];
        let _ = specie_fold::take_last_refusal();
        assert!(prover.build_block_from_body(&hdr, truncated, CLASS).is_none(), "a truncated body must be refused");
        match specie_fold::take_last_refusal() {
            Some(BuildRefusal::Reject { line }) => line,
            other => panic!("a truncated body should be a parse-level Reject, got {other:?}"),
        }
    };
    assert_eq!(prover.height(), rel_h, "a truncated body does not advance the producer tip");

    let body_replay = tx_wire::serialize_producer_body_batch_v2(
        &[(emission + rel_fee, r.word())], &[], &[], &[specie_prover::tx_wire::WireReleaseGross { chain_id, gross, dest, nf, idx: 0 }], &[batch_w.clone()]);
    let body_replay = prover.place_body(&body_replay, CLASS).expect("reference placement");
    let _ = specie_fold::take_last_refusal();
    assert!(prover.build_block_from_body(&hdr, &body_replay, CLASS).is_none(),
        "a replayed nullifier MUST be rejected (no double-release)");
    match specie_fold::take_last_refusal() {
        Some(BuildRefusal::Reject { line }) if line != parse_reject_line => {}
        other => panic!("the replay must be refused by the anti-replay guard, not at the body parse (prove.rs:{parse_reject_line}): {other:?}"),
    }
    assert_eq!(prover.height(), rel_h, "a rejected block does not advance the producer tip");
    eprintln!("PROBE NEG: replayed nullifier REJECTED (anti-replay)");

    let unbacked_gross = 300_000u64;
    let unbacked_h = rel_h + 1;
    let (unbacked_dest, unbacked_bid) = (r.word(), r.word());
    let unbacked_nf = specie_prover::bridge_verify::expected_nf(&c, &chain_id, &unbacked_bid);
    let (ub_bundle, _) = make_batch_burn_bundle(
        chain_id, params.anchor_genesis, params.burn_contract,
        &[BatchBurnWitness::new(unbacked_gross, unbacked_dest, unbacked_bid )]);
    let (ub_d, ub_p) = wrap_real_batch_burn_cached(&ub_bundle);
    let ub_w = specie_fold::ReleaseWitness {
        burn_vo: ub_d.verifier_only.clone(), burn_proof: ub_p, param_words: core::array::from_fn(|i| pw[i]),
    }
    .to_batch_wire(1)
    .expect("the unbacked release's witness serializes to the batch wire form");
    let unbacked_rel = specie_prover::tx_wire::WireReleaseGross {
        chain_id, gross: unbacked_gross, dest: unbacked_dest, nf: unbacked_nf, idx: 0,
    };
    assert_eq!(
        specie_fold::screen::accept_batch_release_self_cert(
            &c, &specie_fold::pipeline::canonical_batch_burn_common(), specie_prover::signing_domain::Network::Regtest, unbacked_h,
            &[unbacked_rel], &ub_w, &params.anchor_genesis),
        specie_fold::screen::ReleaseScreenVerdict::Foldable,
        "the unbacked release's OWN proof must screen Foldable — otherwise the reserve check is never reached          and this negative would pass on the π-binding instead"
    );
    assert!(
        unbacked_gross > prover.registry().balance(&chain_id),
        "the premise: {unbacked_gross} must exceed the reserve left after the honest release ({})",
        prover.registry().balance(&chain_id)
    );
    let body_unbacked = tx_wire::serialize_producer_body_batch_v2(
        &[(emission + release_fee(unbacked_h, unbacked_gross), r.word())], &[], &[],
        &[unbacked_rel], &[ub_w]);
    let body_unbacked = prover.place_body(&body_unbacked, CLASS).expect("reference placement");
    let _ = specie_fold::take_last_refusal();
    assert!(prover.build_block_from_body(&hdr, &body_unbacked, CLASS).is_none(),
        "an unbacked release (gross > reserve) MUST be rejected (mint containment)");
    match specie_fold::take_last_refusal() {
        Some(BuildRefusal::Reject { line }) if line != parse_reject_line => {}
        other => panic!("the unbacked release must be refused by mint containment, not at the body parse (prove.rs:{parse_reject_line}): {other:?}"),
    }
    assert_eq!(prover.height(), rel_h, "a rejected block does not advance the producer tip");
    eprintln!("PROBE NEG: unbacked release (gross > reserve) REJECTED (no mint-from-nothing)");
}
