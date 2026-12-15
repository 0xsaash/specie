//! Interaction test: a bridge state change, an ordinary block after it, then a reorg.
//! Block 1 is a v3 REGISTER (the registry root leaves genesis); block 2A and 3 are ordinary v1 spends.
//! The reorg resets the adapter, replays block 1 and folds a different block 2B onto the same
//! aggregate; stateless folding succeeds and both branches carry the register's registry root.
//! Invalid case: block 2B's header with the genesis bridgeRoot is rejected twice. `fold_stateless`
//! returns the typed HeaderCanonUnmet(BridgeRoot) precheck error (no panic), and `prove_step`
//! called directly is rejected by the circuit's bridgeRoot weld.
//! Dev FRI, one bake; runs in the full tier.
mod common;
use common::*;
use specie_fold::fold_rc::{FoldFailReason, HeaderCanonSub};
use specie_fold::testkit::{signed_spend, Sm};
use specie_fold::*;
use specie_prover::hash::bridge_root_12;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL};
use specie_prover::tx_wire::{self, RegParams, WireTx};

const CLASS: usize = 128;

#[test]
fn bridge_block_then_ordinary_then_reorg_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0xA43_0D_0000);
    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let reg_a_in = reg_fee + realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1)) + 500_000;
    let sec_reg = specie_prover::state_machine::sec_fee(0, reg_a_in);
    let reg_a_out = reg_a_in - reg_fee - realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1)) - sec_reg;
    let v1_rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let params = RegParams {
        burn_contract: r.word(), anchor_genesis: r.word(), recovery_rule: r.word(), release_vk_commit: r.word(), envelope_version: 1, staleness_window: 100,
    };
    let (coin_reg, tx_reg) = signed_spend(&c, &mut r, reg_a_in, reg_a_out, move |_o, inp, out| WireTx::bridge_register(1_000, 1_000_000, vec![inp], vec![out], params));
    let mut v1 = |r: &mut Sm| signed_spend(&c, r, 1_000, 1_000 - v1_rfee, |_o, inp, out| WireTx::v1(100, 1_000_000, vec![inp], vec![out]));
    let (coin_a, tx_a) = v1(&mut r);
    let (coin_b, tx_b) = v1(&mut r);
    let (coin_c, tx_c) = v1(&mut r);
    let body1 = tx_wire::serialize_producer_body(&[(EMISSION_INITIAL + sec_reg, r.word())], &[tx_reg]);
    let body_a = tx_wire::serialize_producer_body(&[(EMISSION_INITIAL, r.word())], &[tx_a]);
    let body_b = tx_wire::serialize_producer_body(&[(EMISSION_INITIAL, r.word())], &[tx_b]);
    let body_c = tx_wire::serialize_producer_body(&[(EMISSION_INITIAL, r.word())], &[tx_c]);
    let coins = [coin_reg, coin_a, coin_b, coin_c];

    let mut prover = FoldProver::new(1);
    let mut tmpl = [0u8; specie_prover::header::HEADER_LEN];
    tmpl[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());
    let genesis_root: Word12 = prover.seed_genesis(&coins);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c);
    let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c);

    let mut build = |prover: &mut FoldProver, body: &[u8], h: u64, prev_id: [u8; 32], seed: u32| {
        let body = prover.place_body(body, CLASS).expect("reference placement");
        let bundle = prover.derive_bundle_from_body(&body, h, CLASS).expect("derive bundle");
        let (wrap, ring) = prover.build_block_from_body(&tmpl, &body, CLASS).expect("build block");
        let od: Word12 = core::array::from_fn(|i| wrap.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]);
        let br = bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &od);
        let hdr = mine_canonicity_header_ring_bridge(prev_id, word_bytes12_kb(&prover.tree_root()), word_bytes12_kb(&prover.ring_root()), word_bytes12_kb(&wrap.public_inputs[42..54]), word_bytes12_kb(&br), seed);
        (hdr, bundle, wrap, ring, od, body)
    };

    let (hdr1, bundle1, w1, r1, od1, body1) = build(&mut prover, &body1, 1, genesis_id, 0);
    assert_ne!(od1, ZERO12, "the register records an op");
    let p1 = prover.prove_step(None, &w1, &r1, &hdr1.pow_words().unwrap(), 0, Some((&genesis_root[..], &genesis_id))).expect("block 1 (register) base fold");
    assert!(prover.verify(p1.clone()));
    let p1_stateless = prover.fold_stateless(None, &hdr1.serialize(), &body1, &bundle1, CLASS).expect("block 1 via the stateless entry");
    assert_eq!(p1_stateless.public_inputs, p1.public_inputs, "adapter and stateless base folds commit the same aggregate");
    let reg1 = prover.reg_root();
    assert_ne!(reg1, reg_genesis, "the registry left genesis");
    let br_post_register_ordinary = bridge_root_12(&c, &reg1, &null_genesis, &ZERO12);
    let br_genesis = bridge_root_12(&c, &reg_genesis, &null_genesis, &ZERO12);

    let (hdr2a, bundle2a, wrap2a, ring2a, od2a, body_a) = build(&mut prover, &body_a, 2, hdr1.id(), 1);
    assert_eq!(od2a, ZERO12);
    assert_eq!(specie_prover::tx_wire::word_from_bytes_checked_12(&hdr2a.bridge_root).unwrap(), br_post_register_ordinary);
    let p2a = prover.fold_stateless(Some(&p1), &hdr2a.serialize(), &body_a, &bundle2a, CLASS).expect("block 2A (ordinary after the bridge block)");
    assert!(prover.verify(p2a.clone()));
    let (hdr3, bundle3, _w3, _r3, _, body_c) = build(&mut prover, &body_c, 3, hdr2a.id(), 2);
    let p3 = prover.fold_stateless(Some(&p2a), &hdr3.serialize(), &body_c, &bundle3, CLASS).expect("block 3 onto 2A");
    assert!(prover.verify(p3));
    eprintln!("controls: register → ordinary → ordinary folded (heights 1..3)");

    let g2 = prover.reset_to_genesis_with(&coins);
    assert_eq!(g2, genesis_root);
    let (hdr1b, _b, w1b, r1b, _, _) = build(&mut prover, &body1, 1, genesis_id, 0);
    assert_eq!(hdr1b.id(), hdr1.id(), "replaying block 1 reproduces the same header (deterministic mining)");
    let _ = prover.prove_step(None, &w1b, &r1b, &hdr1b.pow_words().unwrap(), 0, Some((&genesis_root[..], &genesis_id))).expect("replayed block 1");
    let (hdr2b, bundle2b, wrap2b, ring2b, _, body_b) = build(&mut prover, &body_b, 2, hdr1.id(), 3);
    let p2b = prover.fold_stateless(Some(&p1), &hdr2b.serialize(), &body_b, &bundle2b, CLASS).expect("REORG: block 2B onto agg1 after the adapter had been at height 3 on branch A");
    assert!(prover.verify(p2b.clone()));
    let reg_of = |p: &plonky2::plonk::proof::ProofWithPublicInputs<p3_koala_bear::KoalaBear, config::C, { config::D }, { config::NHO }>| -> Word12 { core::array::from_fn(|i| p.public_inputs[fold_core::AGG_REG_LATEST + i]) };
    assert_eq!(reg_of(&p2b), reg_of(&p2a), "both fork branches carry the register's reg root — the bridge state survives the reorg");
    assert_eq!(reg_of(&p2b), reg1);
    eprintln!("control: reorg — 2B folded onto agg1, bridge state carried");

    let hdr2b_stale = mine_canonicity_header_ring_bridge(hdr1.id(), word_bytes12_kb(&prover.tree_root()), word_bytes12_kb(&prover.ring_root()), word_bytes12_kb(&wrap2b.public_inputs[42..54]), word_bytes12_kb(&br_genesis), 4);
    assert_eq!(
        prover.fold_stateless(Some(&p1), &hdr2b_stale.serialize(), &body_b, &bundle2b, CLASS).err(),
        Some(FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::BridgeRoot)),
        "a header carrying the pre-bridge bridgeRoot after a register must be a typed HeaderCanonUnmet(BridgeRoot)"
    );
    let prev_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let r_b = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| prover.prove_step(Some(&p1), &wrap2b, &ring2b, &hdr2b_stale.pow_words().unwrap(), 0, None)));
    let got_b = classify(r_b, |p| prover.verify(p));
    let h = mine_canonicity_header_ring_bridge(hdr1.id(), hdr2a.state_root, hdr2a.ring_root, hdr2a.execution_root, word_bytes12_kb(&br_genesis), 5);
    let r_a = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| prover.prove_step(Some(&p1), &wrap2a, &ring2a, &h.pow_words().unwrap(), 0, None)));
    let got_a = classify(r_a, |p| prover.verify(p));
    std::panic::set_hook(prev_hook);
    eprintln!("invalid (below the precheck): branch B wrap -> {} ; branch A wrap -> {}", got_b.tag(), got_a.tag());
    assert_outcome("stale bridgeRoot below the precheck (branch B wrap)", &got_b, "witness-conflict (copy-constraint weld)");
    assert_outcome("stale bridgeRoot below the precheck (branch A wrap)", &got_a, "witness-conflict (copy-constraint weld)");
    eprintln!("invalid: stale (pre-bridge) bridgeRoot after a reorg — typed precheck via fold_stateless, circuit weld via prove_step");
}
