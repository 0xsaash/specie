//! Mixed block test: one ordinary v1 spend and one bridge release in the same block.
//! The bridge roundtrip tests only run blocks with bridge ops alone. Block allocation order is
//! coinbase, then tx outputs, then the release coin; it affects the root, so a producer/native
//! ordering disagreement would show up only here. The check is native-accepts iff fold-proves:
//! the producer reconstructs and proves the block, and the fold verifies it under the production VK.
//! Flow: register (block 1), lock (block 2, funds the reserve), no-op blocks past the ramp, then the
//! mixed block. Run with `--release` (dev FRI); slow, so it runs in the nightly full-tier lane only.

use specie_fold::*;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, release_fee, vsize, AGG_LAG, BASE_FEE_GENESIS};
use specie_prover::tx_wire::{self, LockFields, RegParams, WireTx};

use specie_fold::pipeline::{make_batch_burn_bundle, wrap_real_batch_burn_cached};
use specie_prover::bridge_verify::BatchBurnWitness;
use specie_fold::testkit::{fold_noop_coinbase_block, signed_spend, Sm};

const CLASS: usize = 128;

#[test]
fn mixed_v1_tx_and_release_block_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0xB10C_2C10);

    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let fee_max = 100u64;
    let emission = specie_prover::state_machine::EMISSION_INITIAL;
    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let reg_rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let reg_a_in = reg_fee + reg_rfee + 500_000;
    let sec_reg = specie_prover::state_machine::sec_fee(0, reg_a_in);
    let reg_a_out = reg_a_in - reg_fee - reg_rfee - sec_reg;
    let reg_fee_max = 1_000u64;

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
    let (coin1, tx1) = signed_spend(&c, &mut r, reg_a_in, reg_a_out, |_owner, inp, out| {
        WireTx::bridge_register(reg_fee_max, 1_000_000, vec![inp], vec![out], params.clone())
    });
    let body1 = tx_wire::serialize_producer_body(&[(emission + sec_reg, cb1)], &[tx1]);

    let a_lock = 250_000u64;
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

    let mix_a_in = 1_000u64;
    let sec_mix = specie_prover::state_machine::sec_fee(0, mix_a_in);
    let mix_a_out = mix_a_in - rfee - sec_mix;
    let (coin_mix, tx_mix) = signed_spend(&c, &mut r, mix_a_in, mix_a_out, |_owner, inp, out| {
        WireTx::v1(fee_max, 1_000_000, vec![inp], vec![out])
    });

    let genesis_root: Word12 = prover.seed_genesis(&[coin1, coin2, coin_mix]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let mut hdr = [0u8; specie_prover::header::HEADER_LEN];
    hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());

    eprintln!("PROBE: genesis seeded ({} coins), building block 1 (register)…", 3);
    let body1 = prover.place_body(&body1, CLASS).expect("reference placement");
    let (wrap1, ring1) = prover.build_block_from_body(&hdr, &body1, CLASS).expect("register block reconstructs");
    eprintln!("PROBE: block 1 BUILT (wrap1) OK");
    let (r1, q1) = (prover.tree_root(), prover.ring_root());
    let br1 = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &core::array::from_fn(|i| wrap1.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    assert_eq!(prover.height(), 1);
    let hdr1 = mine_canonicity_header_ring_bridge(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&wrap1.public_inputs[42..54]), word_bytes12_kb(&br1), 0);
    let pw1 = hdr1.pow_words().unwrap();
    let p1 = prover.prove_step(None, &wrap1, &ring1, &pw1, 0, Some((&genesis_root[..], &genesis_id)))
        .expect("prove_step base (register)");
    eprintln!("PROBE: block 1 (register) built + folded OK");

    eprintln!("PROBE: building block 2 (lock)…");
    let body2 = prover.place_body(&body2, CLASS).expect("reference placement");
    let (wrap2, ring2) = prover.build_block_from_body(&hdr, &body2, CLASS).expect("lock block reconstructs");
    eprintln!("PROBE: block 2 BUILT (wrap2) OK");
    let (r2, q2) = (prover.tree_root(), prover.ring_root());
    let br2 = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &core::array::from_fn(|i| wrap2.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    assert_eq!(prover.height(), 2);
    let hdr2 = mine_canonicity_header_ring_bridge(hdr1.id(), word_bytes12_kb(&r2), word_bytes12_kb(&q2), word_bytes12_kb(&wrap2.public_inputs[42..54]), word_bytes12_kb(&br2), 1);
    let pw2 = hdr2.pow_words().unwrap();
    let p2 = prover.prove_step(Some(&p1), &wrap2, &ring2, &pw2, 0, None)
        .expect("prove_step fold (lock)");
    assert!(prover.verify(p2.clone()), "register→lock aggregate verifies");
    eprintln!("PROBE: block 2 (lock) built + folded + verified OK");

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
    let body_mix = tx_wire::serialize_producer_body_batch_v2(
        &[(emission + sec_mix + rel_fee, cbr)], &[], &[tx_mix], &[rel], &[batch_w]);

    eprintln!("PROBE: building the MIXED block (v1 tx + REAL release) at post-ramp height {rel_h}…");
    let body_mix = prover.place_body(&body_mix, CLASS).expect("reference placement");
    let bundle_mix = prover.derive_bundle_from_body(&body_mix, rel_h as u64, CLASS)
        .expect("derive the MIXED block's stream-2 bundle (v1 spend + release)");
    let (wrapm, ringm) = prover.build_block_from_body(&hdr, &body_mix, CLASS)
        .expect("MIXED block (1 v1 tx + 1 release) reconstructs + proves — allocation order coinbase→tx-out→release-coin");
    let (rm, qm) = (prover.tree_root(), prover.ring_root());
    let brm = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &core::array::from_fn(|i| wrapm.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    assert_eq!(prover.height(), rel_h, "the MIXED block with a REAL release lands at the first post-ramp height");
    assert_eq!(prover.registry().balance(&chain_id), a_lock - gross, "the release DEBITED the reserve by the GROSS");
    let hdrm = mine_canonicity_header_ring_bridge(prev_id, word_bytes12_kb(&rm), word_bytes12_kb(&qm), word_bytes12_kb(&wrapm.public_inputs[42..54]), word_bytes12_kb(&brm), (rel_h - 1) as u32);
    let pm_adapter = prover.prove_step(Some(&prev_p), &wrapm, &ringm, &hdrm.pow_words().unwrap(), 0, None)
        .expect("prove_step fold (MIXED) — the v1 spend and the REAL release fold together");
    assert!(prover.verify(pm_adapter.clone()), "register→lock→(march)→MIXED aggregate verifies under the fold VK");
    eprintln!("PROBE: MIXED block (v1 spend + REAL release in one block) proved + folded + verified at post-ramp height {rel_h}");

    let pm_stateless = prover
        .fold_stateless(Some(&prev_p), &hdrm.serialize(), &body_mix, &bundle_mix, CLASS)
        .expect("fold_stateless must fold the MIXED block (v1 spend + release) from its stream-2 bundle");
    assert!(prover.verify(pm_stateless.clone()), "stateless MIXED aggregate verifies under the fold VK");
    assert_eq!(
        pm_stateless.public_inputs, pm_adapter.public_inputs,
        "stateless MIXED PIs != adapter — the node-fed path diverged on a v1-spend+release block (Flavor-A)"
    );
    eprintln!("PROBE: MIXED block (v1 spend + release) folds IDENTICALLY through fold_stateless and the adapter");
}
