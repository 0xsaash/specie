//! Negative test: a bridge release (op-4) at height <= AGG_LAG is a no-op, not an invalid block.
//! At a ramp height a release has no covering aggregate and cannot authorize a mint. The release
//! section is not committed by payloadRoot, so condemning the block would be a censorship vector.
//! The release is therefore ignored: excluded from the execution op-stream and execution root,
//! applied to no state, and the block stays valid (rule:releaseheight; mirrors the node's exec_root).
//! Sequence: register@1, lock@2, release attempt@3. Asserts the block builds, the reserve is not
//! debited, the nullifier is not inserted, the op digest is zero, and the block still folds and
//! verifies. A garbage release at height 4 must also build as a no-op. Run with --release.

use specie_fold::*;
use specie_prover::dummy_bridge_chain::DummyBridgeChain;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, AGG_LAG, BASE_FEE_GENESIS};
use specie_prover::tx_wire::{self, LockFields, WireTx};

use specie_fold::pipeline::{make_batch_burn_bundle, wrap_real_batch_burn_cached};
use specie_prover::bridge_verify::BatchBurnWitness;
use specie_fold::testkit::{signed_spend, Sm};

const CLASS: usize = 128;

#[test]
fn ramp_release_is_a_noop_not_invalid_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0x8A3B_0000);
    let emission = specie_prover::state_machine::EMISSION_INITIAL;
    let mut prover = FoldProver::new(1);

    assert!(3 <= AGG_LAG, "test assumes the release height (3) is within the ramp (AGG_LAG={AGG_LAG})");

    let probe_cid: Word12 = core::array::from_fn(|i| F::new(0x100 + i as u32));
    let probe_bid: Word12 = core::array::from_fn(|i| F::new(0x200 + i as u32));
    let (probe_bundle, _) = make_batch_burn_bundle(
        probe_cid, ZERO12, ZERO12,
        &[BatchBurnWitness { gross_amount: 1, dest_owner: ZERO12, burn_id: probe_bid }]);
    let vk_commit = wrap_vk_commit_field(&wrap_real_batch_burn_cached(&probe_bundle).0);

    let mut chain = DummyBridgeChain::new(&c, 0xB40D).with_release_vk_commit(vk_commit);
    let params = chain.reg_params();
    let chain_id = chain.chain_id();

    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee_reg = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let (reg_fee_max, reg_a_in) = (1_000u64, reg_fee + rfee_reg + 500_000);
    let sec_reg = specie_prover::state_machine::sec_fee(1, reg_a_in);
    let reg_a_out = reg_a_in - reg_fee - rfee_reg - sec_reg;
    assert!(sec_reg > 0 && rfee_reg + sec_reg <= reg_fee_max);
    let cb1 = r.word();
    let (coin1, tx1) = signed_spend(&c, &mut r, reg_a_in, reg_a_out, |_o, inp, out| {
        WireTx::bridge_register(reg_fee_max, 1_000_000, vec![inp], vec![out], params.clone())
    });
    let body1 = tx_wire::serialize_producer_body(&[(emission + sec_reg, cb1)], &[tx1]);

    let a_lock = 250_000u64;
    let rfee_lock = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let (lock_fee_max, lock_a_in) = (250_000u64, 400_000u64);
    let sec_lock = specie_prover::state_machine::sec_fee(2, lock_a_in);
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

    let reserve_before = prover.registry().balance(&chain_id);
    let null_before = prover.null_root();
    let reg_root_before = prover.reg_root();
    assert_eq!(reserve_before, a_lock, "reserve funded to a_lock by the lock");

    let gross = 40_002u64;
    let dest: Word12 = r.word();
    let b = chain.burn(gross, dest);
    let (batch_bundle, _) = make_batch_burn_bundle(
        chain_id, params.anchor_genesis, params.burn_contract,
        &[BatchBurnWitness { gross_amount: gross, dest_owner: dest, burn_id: b.burn_id }]);
    let (burn_d, burn_p) = wrap_real_batch_burn_cached(&batch_bundle);
    let pw: Vec<Word12> = params.param_words();
    let witness = specie_fold::ReleaseWitness {
        burn_vo: burn_d.verifier_only.clone(), burn_proof: burn_p, param_words: core::array::from_fn(|i| pw[i]),
    };
    let cb3 = r.word();
    let rel = specie_prover::tx_wire::WireReleaseGross { chain_id, gross, dest, nf: b.nf, idx: 0 };
    let batch_w = witness.to_batch_wire(1).expect("release witness serializes to the batch wire form");
    let body3 = tx_wire::serialize_producer_body_batch_v2(&[(emission, cb3)], &[], &[], &[rel], &[batch_w]);

    let body3 = prover.place_body(&body3, CLASS).expect("reference placement");
    let (wrap3, ring3) = prover.build_block_from_body(&hdr, &body3, CLASS)
        .expect("a ramp release block is VALID (no-op), not rejected");
    assert_eq!(prover.height(), 3, "the ramp release block advances the tip (it is a valid block)");

    assert_eq!(prover.registry().balance(&chain_id), reserve_before, "ramp release must NOT debit the reserve");
    assert_eq!(prover.reg_root(), reg_root_before, "ramp release must NOT change the registry root");
    assert_eq!(prover.null_root(), null_before, "ramp release must NOT insert the nullifier");
    let op_digest3: Word12 = core::array::from_fn(|i| wrap3.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]);
    assert_eq!(op_digest3, ZERO12, "a cleared ramp release contributes ZERO12 to the op-digest (excluded from executionRoot)");

    let (r3, q3) = (prover.tree_root(), prover.ring_root());
    let br3 = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &op_digest3);
    let hdr3 = mine_canonicity_header_ring_bridge(hdr2.id(), word_bytes12_kb(&r3), word_bytes12_kb(&q3), word_bytes12_kb(&wrap3.public_inputs[42..54]), word_bytes12_kb(&br3), 2);
    let p3 = prover.prove_step(Some(&p2), &wrap3, &ring3, &hdr3.pow_words().unwrap(), 0, None)
        .expect("prove_step fold (ramp no-op block) — must be provable via the re-threaded identity aggregate");
    assert!(prover.verify(p3), "register→lock→(ramp no-op) verifies under the fold VK");
    eprintln!("RAMP NEG: op-4 release at height 3 (<= AGG_LAG={AGG_LAG}) is a NO-OP — reserve/registry/nullifier UNCHANGED, block valid + folded ✓");

    {
        assert!(prover.height() + 1 <= AGG_LAG, "block 4 must still be within the ramp (AGG_LAG={AGG_LAG})");
        let cb4 = r.word();
        let bad_rel = specie_prover::tx_wire::WireReleaseGross { chain_id, gross, dest: r.word(), nf: r.word(), idx: 0 };
        let bad_w = specie_prover::tx_wire::WireBatchWitness {
            b_cnt: 1, proof_bytes: vec![9u8; 16], vk_bytes: vec![9u8; 16], param_words: core::array::from_fn(|_| r.word()),
        };
        let body4 = tx_wire::serialize_producer_body_batch_v2(&[(emission, cb4)], &[], &[], &[bad_rel], &[bad_w]);
        let h_before = prover.height();
        let body4 = prover.place_body(&body4, CLASS).expect("reference placement");
        assert!(
            prover.build_block_from_body(&hdr, &body4, CLASS).is_some(),
            "a GARBAGE/wrong-PI ramp release MUST build as a no-op (Some), not fail-close (censorship-DoS guard)"
        );
        assert_eq!(prover.height(), h_before + 1, "the garbage-ramp no-op block advances the tip");
        assert_eq!(prover.registry().balance(&chain_id), reserve_before, "garbage ramp release: reserve unchanged");
        assert_eq!(prover.null_root(), null_before, "garbage ramp release: nullifier unchanged");
        eprintln!("RAMP NEG 2: a GARBAGE/wrong-PI op-4 release at height {} (<= AGG_LAG) still builds as a NO-OP ✓", h_before + 1);
    }
}
