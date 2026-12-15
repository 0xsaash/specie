//! End-to-end test: a bridge REGISTER transaction through the stateful fold prover.
//! Drives build_block_from_body, prove_step and verify. The producer emits the register segment,
//! the AIR folds the op-5 leaf into the bridge op digest, the register aggregate advances the
//! running registry, and the fold welds the aggregate's op digest to the block's and threads the
//! registry and nullifier roots. A second test checks that the stateless fold of the same block
//! yields identical public inputs to the stateful adapter. Run with --release (dev FRI).

use specie_fold::testkit::{signed_spend, Sm};
use specie_fold::*;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
use specie_prover::tx_wire::{self, RegParams, WireTx};

const CLASS: usize = 128;

fn make_register_spend(c: &Consts24, r: &mut Sm, a_in: u64, a_out: u64, fee_max: u64) -> (Word12, WireTx) {
    let params = RegParams {
        burn_contract: r.word(),
        anchor_genesis: r.word(),
        recovery_rule: r.word(),
        release_vk_commit: r.word(),
        envelope_version: 1,
        staleness_window: 100,
    };
    signed_spend(c, r, a_in, a_out, move |_owner, inp, out| {
        WireTx::bridge_register(fee_max, 1_000_000, vec![inp], vec![out], params)
    })
}

#[test]
fn bridge_register_stateful_roundtrip_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0xB21D_9E51);

    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let a_in = reg_fee + rfee + 500_000;
    let sec_reg = specie_prover::state_machine::sec_fee(0, a_in);
    let a_out = a_in - reg_fee - rfee - sec_reg;
    let fee_max = 1_000u64;
    let emission = specie_prover::state_machine::EMISSION_INITIAL;

    let mut prover = FoldProver::new(1);

    let cb_owner = r.word();
    let coinbase = vec![(emission + sec_reg, cb_owner)];
    let (coin, tx) = make_register_spend(&c, &mut r, a_in, a_out, fee_max);
    let body = tx_wire::serialize_producer_body(&coinbase, &[tx]);

    let genesis_root: Word12 = prover.seed_genesis(&[coin]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let mut hdr = [0u8; specie_prover::header::HEADER_LEN];
    hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());

    let body = prover.place_body(&body, CLASS).expect("reference placement");
    let (wrap1, ring1) = prover
        .build_block_from_body(&hdr, &body, CLASS)
        .expect("register block reconstructs + proves from its producer body");
    let r1 = prover.tree_root();
    let q1 = prover.ring_root();
    assert_eq!(prover.height(), 1, "producer tip advanced to height 1");

    let bridge_root = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &core::array::from_fn(|i| wrap1.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    let hdr1 = mine_canonicity_header_ring_bridge(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&wrap1.public_inputs[42..54]), word_bytes12_kb(&bridge_root), 0);
    let pw1 = hdr1.pow_words().unwrap();
    let p1 = prover
        .prove_step(None, &wrap1, &ring1, &pw1, 0, Some((&genesis_root[..], &genesis_id)))
        .expect("prove_step base binds the register aggregate + welds bd_out == PI_BRIDGE_OP_DIGEST");

    assert!(prover.verify(p1), "the register-block aggregate must verify under the fold VK");
    eprintln!("PROBE: v3 register block proved + folded + verified end-to-end (bridge producer/fold seam live)");
}

#[test]
fn bridge_register_fold_stateless_matches_adapter_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0x2E9F_5731);

    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let a_in = reg_fee + rfee + 500_000;
    let sec_reg = specie_prover::state_machine::sec_fee(0, a_in);
    let a_out = a_in - reg_fee - rfee - sec_reg;
    let fee_max = 1_000u64;
    let emission = specie_prover::state_machine::EMISSION_INITIAL;

    let mut prover = FoldProver::new(1);

    let (reg_coin, reg_tx) = make_register_spend(&c, &mut r, a_in, a_out, fee_max);
    let body2 = tx_wire::serialize_producer_body(&vec![(emission + sec_reg, r.word())], &[reg_tx]);
    let body1 = tx_wire::serialize_producer_body(&vec![(emission, r.word())], &[]);

    let genesis_root: Word12 = prover.seed_genesis(&[reg_coin]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut hdr = [0u8; specie_prover::header::HEADER_LEN];
    hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());

    let body1 = prover.place_body(&body1, CLASS).expect("reference placement");
    let (wrap1, ring1) = prover.build_block_from_body(&hdr, &body1, CLASS).expect("block1 (coinbase) reconstructs");
    let (r1, q1) = (prover.tree_root(), prover.ring_root());
    let br1 = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &core::array::from_fn(|i| wrap1.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    let hdr1 = mine_canonicity_header_ring_bridge(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&wrap1.public_inputs[42..54]), word_bytes12_kb(&br1), 0);
    let p1 = prover.prove_step(None, &wrap1, &ring1, &hdr1.pow_words().unwrap(), 0, Some((&genesis_root[..], &genesis_id)))
        .expect("prove_step base (coinbase-only block 1)");

    let body2 = prover.place_body(&body2, CLASS).expect("reference placement");
    let bundle2 = prover.derive_bundle_from_body(&body2, 2, CLASS).expect("derive register bundle2");
    assert!(matches!(bundle2.bridge.as_slice(), [specie_fold::bundle::BridgeWitness::Register(_)]), "bundle2 must carry the Register witness");
    let (wrap2, ring2) = prover.build_block_from_body(&hdr, &body2, CLASS).expect("register block reconstructs");
    let (r2, q2) = (prover.tree_root(), prover.ring_root());
    let br2 = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &core::array::from_fn(|i| wrap2.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    assert_eq!(prover.height(), 2);
    let hdr2 = mine_canonicity_header_ring_bridge(hdr1.id(), word_bytes12_kb(&r2), word_bytes12_kb(&q2), word_bytes12_kb(&wrap2.public_inputs[42..54]), word_bytes12_kb(&br2), 1);
    let p2 = prover.prove_step(Some(&p1), &wrap2, &ring2, &hdr2.pow_words().unwrap(), 0, None)
        .expect("prove_step fold (register) — threads reg0 → block 2 reg_in, welds bd_out");
    assert!(prover.verify(p2.clone()), "the register aggregate must verify under the fold VK");

    let p2_fold = prover
        .fold_stateless(Some(&p1), &hdr2.serialize(), &body2, &bundle2, CLASS)
        .expect("fold_stateless must fold the register block from its stream-2 RegSplice");
    assert!(prover.verify(p2_fold.clone()), "the STATELESS register aggregate must verify under the fold VK");
    assert_eq!(
        p2_fold.public_inputs, p2.public_inputs,
        "the stateless register fold PIs != the adapter fold — the stream-2 register path diverged"
    );
    eprintln!("PROBE: STATELESS register fold == adapter fold (stream-2 register path LIVE end-to-end)");
}

