//! End-to-end bridge test through the fold, using a real self-certified source chain.
//! A DummyBridgeChain (chain_id = fold of its registration params, real KoalaBear burn-attestation
//! aggregate proof) is registered, funded by a lock, and a burn it records is carried as a
//! payload-resident release proof through the wire ingress (to_wire, serialize_producer_body_full,
//! build_block_from_body) and verified in-circuit by the fold.
//! Releases are rejected at ramp heights (height <= AGG_LAG), so the chain runs: register@1,
//! lock@2, coinbase-only blocks @3..=6, real release@7, the recipient's spend of the released coin @8, no-op @9.
//! The no-op blocks reuse the cached identity bridge-aggregate fallback after bridge ops advanced
//! the registry or nullifier root, so they check that the fallback carries the running roots.
//! Run with --release.

use specie_fold::*;
use specie_prover::dummy_bridge_chain::DummyBridgeChain;
use specie_prover::signing_domain::Network;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, release_fee, sec_fee, vsize, AGG_LAG, BASE_FEE_GENESIS, F_FEE};
use specie_prover::tx_wire::{self, LockFields, WireTx};

use specie_fold::pipeline::{make_batch_burn_bundle, wrap_real_batch_burn_cached};
use specie_prover::bridge_verify::BatchBurnWitness;
use specie_fold::testkit::{fold_noop_coinbase_block, signed_spend, xmss_fixture_owner, xmss_fixture_sig, Sm};

const CLASS: usize = 128;

#[test]
fn dummychain_real_pi_agg_through_fold_ingress_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0xD00D_BEEF);

    let emission = specie_prover::state_machine::EMISSION_INITIAL;
    let mut prover = FoldProver::new(1);

    let probe_cid: Word12 = core::array::from_fn(|i| F::new(0x100 + i as u32));
    let probe_bid: Word12 = core::array::from_fn(|i| F::new(0x200 + i as u32));
    let (probe_bundle, _) = make_batch_burn_bundle(
        probe_cid, ZERO12, ZERO12,
        &[BatchBurnWitness::new(1, ZERO12, probe_bid )]);
    let vk_commit = wrap_vk_commit_field(&wrap_real_batch_burn_cached(&probe_bundle).0);

    let mut chain = DummyBridgeChain::new(&c, 0xB40D).with_release_vk_commit(vk_commit);
    let params = chain.reg_params();
    let chain_id = chain.chain_id();

    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee_reg = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let (reg_fee_max, reg_a_in) = (1_000u64, reg_fee + rfee_reg + 500_000);
    let sec_reg = sec_fee(1, reg_a_in);
    let reg_a_out = reg_a_in - reg_fee - rfee_reg - sec_reg;
    assert!(sec_reg > 0 && rfee_reg + sec_reg <= reg_fee_max,
            "registration exercises and clears total fee ceiling");
    let cb1 = r.word();
    let (coin1, tx1) = signed_spend(&c, &mut r, reg_a_in, reg_a_out, |_o, inp, out| {
        WireTx::bridge_register(reg_fee_max, 1_000_000, vec![inp], vec![out], params.clone())
    });
    let body1 = tx_wire::serialize_producer_body(&[(emission + sec_reg, cb1)], &[tx1]);

    let a_lock = 250_000u64;
    let rfee_lock = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let (lock_fee_max, lock_a_in) = (250_000u64, 400_000u64);
    let sec_lock = sec_fee(2, lock_a_in);
    let lock_a_out = lock_a_in - rfee_lock - a_lock - sec_lock;
    assert!(sec_lock > 0 && rfee_lock + sec_lock <= lock_fee_max);
    let (dest_l, cb2) = (r.word(), r.word()); let nonce_l = dest_l;
    let (coin2, tx2) = signed_spend(&c, &mut r, lock_a_in, lock_a_out, |_o, inp, out| {
        WireTx::bridge_lock(lock_fee_max, 1_000_000, vec![inp], vec![out], LockFields { chain_id, a_lock, mint_selector: 7, dest: dest_l, nonce: nonce_l })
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
    let hdr1 = mine_canonicity_header_ring_bridge(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&wrap1.public_inputs[42..54]), word_bytes12_kb(&br1), 0);
    let p1 = prover.prove_step(None, &wrap1, &ring1, &hdr1.pow_words().unwrap(), 0, Some((&genesis_root[..], &genesis_id))).expect("prove_step base (register)");

    let body2 = prover.place_body(&body2, CLASS).expect("reference placement");
    let (wrap2, ring2) = prover.build_block_from_body(&hdr, &body2, CLASS).expect("lock block reconstructs");
    let (r2, q2) = (prover.tree_root(), prover.ring_root());
    let br2 = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &core::array::from_fn(|i| wrap2.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    let hdr2 = mine_canonicity_header_ring_bridge(hdr1.id(), word_bytes12_kb(&r2), word_bytes12_kb(&q2), word_bytes12_kb(&wrap2.public_inputs[42..54]), word_bytes12_kb(&br2), 1);
    let p2 = prover.prove_step(Some(&p1), &wrap2, &ring2, &hdr2.pow_words().unwrap(), 0, None).expect("prove_step fold (lock)");
    assert!(prover.verify(p2.clone()), "register→lock aggregate verifies");

    let mut prev_p = p2.clone();
    let mut prev_id = hdr2.id();
    let mut noop_recs: Vec<(u64, Vec<u8>, Word12, Word12, Word12)> = Vec::new();
    for h in 3..=AGG_LAG {
        let cbh = r.word();
        let body_h = tx_wire::serialize_producer_body(&[(emission, cbh)], &[]);
        let (p_h, hdr_h) = fold_noop_coinbase_block(&mut prover, &hdr, CLASS, &prev_p, prev_id, emission, &cbh, (h - 1) as u32);
        assert_eq!(prover.height(), h, "no-op block advanced to height {h}");
        let br_h = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &ZERO12);
        noop_recs.push((h, body_h, prover.tree_root(), prover.ring_root(), br_h));
        prev_p = p_h;
        prev_id = hdr_h.id();
    }
    eprintln!("RAMP MARCH: {} coinbase-only no-op blocks (heights 3..={AGG_LAG}) folded — reg/null-carrying identity fallback OK", AGG_LAG - 2);

    let rel_h = AGG_LAG + 1;
    let gross = 40_002u64;
    let rel_fee = release_fee(rel_h, gross);
    let net = gross - rel_fee;
    let release_reward = emission + rel_fee;
    let spend_key = {
        use specie_prover::wots_w24::{keygen, CHAINS, KP};
        let sk: [Word12; CHAINS] = core::array::from_fn(|_| r.word());
        let kp: [F; KP] = core::array::from_fn(|_| F::new(r.u32()));
        keygen(&c, sk, kp)
    };
    let spend_leaf = r.u32();
    let spend_kp_tree: specie_prover::xmss_w24::KpSeed = core::array::from_fn(|_| F::new(r.u32()));
    let spend_fx = xmss_fixture_owner(&c, &spend_key, spend_leaf, || r.word(), spend_kp_tree);
    let dest: Word12 = spend_fx.owner;
    let b = chain.burn(gross, dest);
    let (batch_bundle, _) = make_batch_burn_bundle(
        chain_id, params.anchor_genesis, params.burn_contract,
        &[BatchBurnWitness::new(gross, dest, b.burn_id )]);
    let (burn_d, burn_p) = wrap_real_batch_burn_cached(&batch_bundle);
    let pw: Vec<Word12> = params.param_words();
    let witness = specie_fold::ReleaseWitness {
        burn_vo: burn_d.verifier_only.clone(), burn_proof: burn_p, param_words: core::array::from_fn(|i| pw[i]),
    };
    let cb_rel = r.word();
    let rel = specie_prover::tx_wire::WireReleaseGross { chain_id, gross, dest, nf: b.nf, idx: 0 };
    let batch_w = witness.to_batch_wire(1).expect("release witness serializes to the batch wire form");

    {
        use specie_fold::screen::{accept_batch_release_self_cert, ReleaseScreenVerdict as SV};
        let common = specie_fold::pipeline::canonical_batch_burn_common();
        let anchor = params.anchor_genesis;
        assert_eq!(accept_batch_release_self_cert(&c, &common, Network::Regtest, rel_h, &[rel.clone()], &batch_w, &anchor), SV::Foldable,
            "never-censor: the release that folds below MUST screen Foldable");
        let mut redirect = rel.clone(); redirect.dest = r.word();
        assert_eq!(accept_batch_release_self_cert(&c, &common, Network::Regtest, rel_h, &[redirect], &batch_w, &anchor), SV::PiUnbound,
            "redirected dest ⇒ PiUnbound (the theft seam: a valid wrap presented for a different release)");
        let mut bad = batch_w.clone(); bad.proof_bytes = vec![9u8; 16];
        assert_eq!(accept_batch_release_self_cert(&c, &common, Network::Regtest, rel_h, &[rel.clone()], &bad, &anchor), SV::Malformed,
            "garbage proof bytes ⇒ Malformed");
        eprintln!("SCREEN (real-fold anchor): Foldable + PiUnbound + Malformed ✓");
    }

    let parse_reject_line = {
        let h_before = prover.height();
        let honest = tx_wire::serialize_producer_body_batch_v2(&[(release_reward, cb_rel)], &[], &[], &[rel.clone()], &[batch_w.clone()]);
        let placed = prover.place_body(&honest, CLASS).expect("reference placement");
        let _ = specie_fold::take_last_refusal();
        assert!(prover.build_block_from_body(&hdr, &placed[..placed.len() / 2], CLASS).is_none(),
            "a truncated body must be refused");
        let line = match specie_fold::take_last_refusal() {
            Some(BuildRefusal::Reject { line }) => line,
            other => panic!("a truncated body should be a parse-level Reject, got {other:?}"),
        };
        assert_eq!(prover.height(), h_before, "a truncated body must not advance prover state");
        line
    };

    {
        let h_before = prover.height();
        let mut bad_w = batch_w.clone();
        let pl = bad_w.proof_bytes.len();
        bad_w.proof_bytes[pl * 3 / 4] ^= 0x01;
        let body_bad = tx_wire::serialize_producer_body_batch_v2(&[(release_reward, cb_rel)], &[], &[], &[rel.clone()], &[bad_w]);
        let body_bad = prover.place_body(&body_bad, CLASS).expect("reference placement");
        let _ = specie_fold::take_last_refusal();
        assert!(
            prover.build_block_from_body(&hdr, &body_bad, CLASS).is_none(),
            "NEGATIVE fold anchor: an invalid release π ⇒ build_block_from_body None (fold-reject, no valid proof)"
        );
        match specie_fold::take_last_refusal() {
            Some(BuildRefusal::Reject { line }) if line != parse_reject_line => {}
            other => panic!("the invalid-π release must be refused by the π-gate, not at the body parse (prove.rs:{parse_reject_line}): {other:?}"),
        }
        assert_eq!(prover.height(), h_before, "a rejected (invalid-π) block must not advance prover state");

        let mut wrong_pi = rel.clone();
        wrong_pi.dest = r.word();
        let body_wrongpi = tx_wire::serialize_producer_body_batch_v2(&[(release_reward, cb_rel)], &[], &[], &[wrong_pi], &[batch_w.clone()]);
        let body_wrongpi = prover.place_body(&body_wrongpi, CLASS).expect("reference placement");
        let _ = specie_fold::take_last_refusal();
        assert!(
            prover.build_block_from_body(&hdr, &body_wrongpi, CLASS).is_none(),
            "NATIVE-π-GATE: valid proof + wrong claimed dest ⇒ None PRE-COMMIT (no half-advance, no in-circuit panic)"
        );
        match specie_fold::take_last_refusal() {
            Some(BuildRefusal::Reject { line }) if line != parse_reject_line => {}
            other => panic!("the wrong-PI release must be refused by the π-gate, not at the body parse (prove.rs:{parse_reject_line}): {other:?}"),
        }
        assert_eq!(prover.height(), h_before, "a wrong-PI release must not advance prover state");
        eprintln!("PARITY step-0 negative anchors: invalid-π + wrong-PI releases ⇒ fold-reject (graceful None, pre-commit) ✓");
    }

    {
        let common = specie_fold::pipeline::canonical_batch_burn_common();
        let (h_before, s_before) = (prover.height(), prover.tree_root());
        let body_inner = tx_wire::serialize_producer_body_batch_v2(&[(release_reward, cb_rel)], &[], &[], &[rel.clone()], &[batch_w.clone()]);

        let mut bad_bytes = batch_w.clone();
        let pl = bad_bytes.proof_bytes.len();
        bad_bytes.proof_bytes[pl * 3 / 4] ^= 0x01;
        let corrupt_proof = specie_fold::vk::deserialize_wrap_proof(&bad_bytes.proof_bytes, &common)
            .expect("deep-corrupted proof still parses (PIs intact)");
        let invalid_w = specie_fold::ReleaseWitness {
            burn_vo: witness.burn_vo.clone(), burn_proof: corrupt_proof, param_words: witness.param_words,
        };
        let body_inner = prover.place_body(&body_inner, CLASS).expect("reference placement");
        assert!(
            prover.build_block_from_body_with_batch_witnesses(&hdr, &body_inner, CLASS, &[(1, invalid_w)]).is_none(),
            "inner: INVALID burn proof (correct PIs) via the inner entry ⇒ None (was: rayon-worker panic)"
        );
        assert_eq!((prover.height(), prover.tree_root()), (h_before, s_before), "inner (invalid-proof): tip UNCHANGED");

        let mut wrong_params = witness.param_words;
        wrong_params[specie_prover::tx_wire::pw::BURN_CONTRACT] = r.word();
        let wrongparam_w = specie_fold::ReleaseWitness {
            burn_vo: witness.burn_vo.clone(), burn_proof: witness.burn_proof.clone(), param_words: wrong_params,
        };
        assert!(
            prover.build_block_from_body_with_batch_witnesses(&hdr, &body_inner, CLASS, &[(1, wrongparam_w)]).is_none(),
            "inner: WRONG param_words (self-cert fails) via the inner entry ⇒ None (was: cfold weld panic)"
        );
        assert_eq!((prover.height(), prover.tree_root()), (h_before, s_before), "inner (wrong-param): tip UNCHANGED");
        assert!(!prover.is_poisoned(), "inner rejects must not poison the handle");
        eprintln!("INNER-ENTRY: invalid-proof + wrong-param via build_block_from_body_with_release_witnesses ⇒ graceful None, tip unchanged ✓");
    }

    #[cfg(feature = "fault-injection")]
    {
        use specie_fold::prove::fault_injection::{set_fault, Fault};
        let entry = (prover.height(), prover.tree_root(), prover.ring_root(), prover.reg_root(), prover.null_root());
        let entry_bagg = prover.bridge_agg_fingerprint();
        for (fault, label) in [(Fault::ReturnNone, "None"), (Fault::Panic, "panic")] {
            let body_fault = tx_wire::serialize_producer_body_batch_v2(&[(release_reward, cb_rel)], &[], &[], &[rel.clone()], &[batch_w.clone()]);
            let prev_hook = std::panic::take_hook();
            std::panic::set_hook(Box::new(|_| {}));
            set_fault(fault);
            let body_fault = prover.place_body(&body_fault, CLASS).expect("reference placement");
            let built = prover.build_block_from_body(&hdr, &body_fault, CLASS);
            set_fault(Fault::Off);
            std::panic::set_hook(prev_hook);
            assert!(built.is_none(), "[{label}]: a post-mutation fault ⇒ None");
            let now = (prover.height(), prover.tree_root(), prover.ring_root(), prover.reg_root(), prover.null_root());
            assert_eq!(now, entry, "[{label}]: tip (h/S/ring/reg/null) IDENTICAL to entry after rollback");
            assert_eq!(
                prover.bridge_agg_fingerprint(),
                entry_bagg,
                "[{label}]: pending_bridge_agg + bridge_agg_proof RESTORED to entry (the two SavedState fields the \
                 snapshots tuple omits — a restore that dropped them would slip past the StaleBridgeAgg guard)"
            );
            eprintln!("ATOMICITY [{label}]: post-mutation fault ⇒ None on an UNCHANGED tip (5 roots + bridge_agg) ✓");
        }
    }

    let body_rel = tx_wire::serialize_producer_body_batch_v2(&[(release_reward, cb_rel)], &[], &[], &[rel.clone()], &[batch_w.clone()]);
    let body_rel = prover.place_body(&body_rel, CLASS).expect("reference placement");
    let (wrapr, ringr) = prover.build_block_from_body(&hdr, &body_rel, CLASS).expect("release block via WIRE ingress reconstructs + proves");
    let (rr, qr) = (prover.tree_root(), prover.ring_root());
    let brr = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &core::array::from_fn(|i| wrapr.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    assert_eq!(prover.height(), rel_h, "the REAL release lands at the first post-ramp height (AGG_LAG+1)");
    let br_last_noop = noop_recs.last().unwrap().4;
    assert_ne!(br_last_noop, brr, "the post-ramp release advanced registry+nullifier ⇒ bridgeRoot changed vs the last no-op");
    let hdrr = mine_canonicity_header_ring_bridge(prev_id, word_bytes12_kb(&rr), word_bytes12_kb(&qr), word_bytes12_kb(&wrapr.public_inputs[42..54]), word_bytes12_kb(&brr), (rel_h - 1) as u32);
    let pr = prover.prove_step(Some(&prev_p), &wrapr, &ringr, &hdrr.pow_words().unwrap(), 0, None).expect("prove_step fold (release) — real Π_agg verified in-circuit from the body");
    assert!(prover.verify(pr.clone()), "register→lock→(no-op march)→release (REAL self-certified Π_agg via WIRE ingress) verifies under the fold VK");
    eprintln!("CAPSTONE: DummyBridgeChain real Π_agg → WIRE ingress → in-fold verify → folded + verified at post-ramp height {rel_h} ✓");

    let coin_c = specie_prover::hash::bridge_released_coin_12(&c, net, &dest, &b.nf);
    assert!(prover.tree_contains(&coin_c), "the released coin is live in S after the release block");
    let rfee1 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let sec_spend = sec_fee(rel_h + 1, net);
    assert!(sec_spend > 0, "the recipient spend must exercise the rebuild");
    let rsalt = specie_prover::hash::bridge_derived_salt_12(&c, &b.nf);
    let mut tx_spend = WireTx::v1(rfee1 + 1_000, 1_000_000,
        vec![tx_wire::WireInput { amount: net, owner: dest, salt: rsalt, idx: 0, sig: vec![] }],
        vec![tx_wire::WireOutput { amount: net - rfee1 - sec_spend, owner: r.word(), salt: r.word(), idx: 0 }]);
    let spend_txid = tx_wire::dig(&c, &tx_spend, specie_prover::signing_domain::trace_signing_domain()).expect("dig(spend)");
    tx_spend.inputs[0].sig = xmss_fixture_sig(&c, &spend_fx, &spend_key, &specie_prover::digest_w24::message_digits(&c, &spend_txid));
    let cb_s = r.word();
    let body_spend = tx_wire::serialize_producer_body(&[(emission + sec_spend, cb_s)], &[tx_spend]);
    let body_spend = prover.place_body(&body_spend, CLASS).expect("reference placement (the released coin's recorded slot)");
    let (wraps, rings) = prover.build_block_from_body(&hdr, &body_spend, CLASS).expect("the SPEND of the released coin reconstructs + proves via the WIRE ingress");
    assert!(!prover.tree_contains(&coin_c), "the spend consumed the released leaf");
    let (rs, qs) = (prover.tree_root(), prover.ring_root());
    let brs = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &core::array::from_fn(|i| wraps.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    let hdrs = mine_canonicity_header_ring_bridge(hdrr.id(), word_bytes12_kb(&rs), word_bytes12_kb(&qs), word_bytes12_kb(&wraps.public_inputs[42..54]), word_bytes12_kb(&brs), rel_h as u32);
    let ps = prover.prove_step(Some(&pr), &wraps, &rings, &hdrs.pow_words().unwrap(), 0, None).expect("prove_step fold (the spend of the released coin)");
    assert!(prover.verify(ps.clone()), "register→lock→(march)→release→SPEND of the released coin verifies under the fold VK");
    assert_eq!(prover.height(), rel_h + 1, "the spend lands at AGG_LAG+2");
    let execs: Word12 = core::array::from_fn(|i| wraps.public_inputs[42 + i]);
    eprintln!("CAPSTONE: the released coin was SPENT by its recipient (signed v1, WIRE ingress, folded + verified) at height {} ✓", rel_h + 1);

    let execr: Word12 = core::array::from_fn(|i| wrapr.public_inputs[42 + i]);
    let bal_after = prover.registry().balance(&chain_id);
    let mut reg_net = prover.registry().clone();
    reg_net.credit(&chain_id, rel_fee).expect("credit back the release fee ⇒ net-debit registry");
    let brr_net = specie_prover::hash::bridge_root_12(&c, &reg_net.root(&c), &prover.null_root(), &core::array::from_fn(|i| wrapr.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    assert_eq!(reg_net.balance(&chain_id), bal_after + rel_fee, "net-debit balance is exactly the release fee higher");
    assert_ne!(brr, brr_net, "GROSS vs NET debit MUST yield different bridgeRoots (else the differential is vacuous)");
    eprintln!("RELEASE DIFFERENTIAL: GROSS bridgeRoot != NET bridgeRoot ✓ (reserve {bal_after} vs {})", bal_after + rel_fee);

    if std::env::var("SPECIE_EMIT_RELEASE_E2E_KAT").is_ok() {
        let wh = |w: &Word12| -> String { word_bytes12_kb(w).iter().map(|x| format!("{x:02x}")).collect() };
        let bh = |b: &[u8]| -> String { b.iter().map(|x| format!("{x:02x}")).collect() };
        let noop_json: Vec<_> = noop_recs.iter().map(|(h, body, rr, qq, bb)| serde_json::json!({
            "height": h, "op_type": 0, "body_hex": bh(body), "post_state_root": wh(rr), "post_ring_root": wh(qq), "post_bridge_root": wh(bb)
        })).collect();
        let v = serde_json::json!({
            "_comment": "op-4 bridge-RELEASE differential, cut from bridge_dummychain_e2e (register→lock→[coinbase-only no-op blocks, ramp march]→REAL release with a self-certified Π_agg through the WIRE ingress). Replays op-5 (register) + op-3 (lock) + the ramp no-op blocks + op-4 (release) as producer BODY bytes so the node exercises parse→gate→apply→coin-insert→root-recompute, NOT a state dump. The release lands at AGG_LAG+1 because a release at height <= AGG_LAG is a RAMP NO-OP; the no-op blocks 3..=AGG_LAG advance height+state (NOT reg/null) so the node reaches the post-ramp release height. Values are what the FOLD computed and fold-verified; a conformant node MUST reproduce every root by re-execution and MUST NOT reproduce block_release.negative_control_net_debit.post_bridge_root. Word encoding = word_bytes12_kb (KoalaBear canonical word bytes: 48 B = 96 hex); *_body_hex = serialize_producer_body{,_batch_v2} bytes (dev-FRI burn Π_agg embedded — verify against the registered envelope). Regenerate: SPECIE_EMIT_RELEASE_E2E_KAT=1 cargo test -p specie-fold --release --test bridge_dummychain_e2e.",
            "agg_lag": AGG_LAG,
            "class": CLASS,
            "base_fee": BASE_FEE_GENESIS,
            "f_fee": F_FEE,
            "release_fee": rel_fee,
            "emission_per_block": emission,
            "genesis": { "coins": [wh(&coin1), wh(&coin2)], "state_root": wh(&genesis_root) },
            "block1_register": { "height": 1, "op_type": 5, "body_hex": bh(&body1), "post_state_root": wh(&r1), "post_ring_root": wh(&q1), "post_bridge_root": wh(&br1) },
            "block2_lock": { "height": 2, "op_type": 3, "body_hex": bh(&body2), "chain_id": wh(&chain_id), "a_lock": a_lock, "post_state_root": wh(&r2), "post_ring_root": wh(&q2), "post_bridge_root": wh(&br2), "reserve_balance_after": a_lock },
            "ramp_noop_blocks": noop_json,
            "block_release": {
                "height": rel_h, "op_type": 4, "body_hex": bh(&body_rel),
                "release": { "chain_id": wh(&chain_id), "net": net, "dest": wh(&dest), "nf": wh(&b.nf), "released_coin": wh(&coin_c), "gross_debit": gross },
                "post_state_root": wh(&rr), "post_ring_root": wh(&qr), "post_bridge_root": wh(&brr), "execution_root": wh(&execr),
                "reserve_balance_after": bal_after,
                "negative_control_net_debit": {
                    "post_bridge_root": wh(&brr_net),
                    "reserve_balance_after": bal_after + rel_fee,
                    "_note": "The bridgeRoot a node yields if it debits NET (release.net) instead of GROSS (release.gross_debit) — the silent-inflation direction (pool under-debits, no check fails). A conformant node MUST equal block_release.post_bridge_root and MUST NOT equal this. Only the registry reserve balance differs (by release_fee = release_fee(height, gross), the ad-valorem fee the coinbase collects); the nullifier root and the inserted released_coin are identical, so this isolates the debit-amount bug."
                }
            },
            "block_spend": {
                "_note": "The recipient's SIGNED v1 spend of the released coin at the wallet-derivable opening (net, dest, derived salt), through the WIRE ingress at height AGG_LAG+2 — a conformant node MUST accept it, consume the released leaf and reproduce these roots by re-execution.",
                "height": rel_h + 1, "op_type": 0, "body_hex": bh(&body_spend), "txid": wh(&spend_txid), "spent_coin": wh(&coin_c),
                "post_state_root": wh(&rs), "post_ring_root": wh(&qs), "post_bridge_root": wh(&brs), "execution_root": wh(&execs)
            }
        });
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../node/test/fixtures/bridge_release_e2e.json");
        std::fs::write(path, serde_json::to_string_pretty(&v).unwrap() + "\n").expect("write release e2e kat");
        eprintln!("EMITTED release e2e KAT → {path}");
    }

    let cb_after = r.word();
    let (p_after, _hdr_after) = fold_noop_coinbase_block(&mut prover, &hdr, CLASS, &ps, hdrs.id(), emission, &cb_after, (rel_h + 1) as u32);
    assert_eq!(prover.height(), rel_h + 2, "no-op block after the release + spend advances to AGG_LAG+3");
    assert!(prover.verify(p_after), "register→lock→(march)→release→no-op verifies (null-advanced identity fallback OK)");
    eprintln!("NULL-SIDE: no-op block after a release folded + verified (null-advanced identity fallback OK) ✓");

    let body_replay = tx_wire::serialize_producer_body_batch_v2(&[(release_reward, r.word())], &[], &[], &[rel], &[batch_w]);
    let body_replay = prover.place_body(&body_replay, CLASS).expect("reference placement");
    let _ = specie_fold::take_last_refusal();
    assert!(prover.build_block_from_body(&hdr, &body_replay, CLASS).is_none(), "a replayed nullifier MUST be rejected (no double-release)");
    match specie_fold::take_last_refusal() {
        Some(BuildRefusal::Reject { line }) if line != parse_reject_line => {}
        other => panic!("the replay must be refused by the anti-replay guard, not at the body parse (prove.rs:{parse_reject_line}): {other:?}"),
    }
    assert_eq!(prover.height(), rel_h + 2, "a rejected block does not advance the tip");
    eprintln!("CAPSTONE NEG: replayed real-chain nf REJECTED at post-ramp height (anti-replay)");
}
