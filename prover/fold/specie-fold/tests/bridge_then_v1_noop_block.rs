//! Regression test: a block with no bridge op that follows a bridge op must still fold.
//! Block 1 is a v3 register that advances the running registry root; block 2 is an ordinary v1 spend
//! with no pending bridge aggregate, so `prove_step` uses the cached identity bridge aggregate.
//! That identity must be re-threaded onto the new registry root after each advancing block;
//! otherwise `c_bridge_fold_weld` compares the live root with a stale one and the block is unprovable.
//! Cheap (register plus one v1 block, dev FRI) so it runs in the blocking fold lane.
//! Run with `--release`: v3 panics in debug on the dev-FRI check_constraints path.

use specie_fold::testkit::{signed_spend, Sm};
use specie_fold::*;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL};
use specie_prover::tx_wire::{self, RegParams, WireTx};

const CLASS: usize = 128;

#[test]
fn bridge_op_then_v1_noop_block_folds_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0x0B1D_0A17);

    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let reg_rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let reg_a_in = reg_fee + reg_rfee + 500_000;
    let sec_reg = specie_prover::state_machine::sec_fee(0, reg_a_in);
    let reg_a_out = reg_a_in - reg_fee - reg_rfee - sec_reg;

    let v1_rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let v1_a_in = 1_000u64;
    let v1_a_out = v1_a_in - v1_rfee;

    let mut prover = FoldProver::new(1);

    let params = RegParams {
        burn_contract: r.word(),
        anchor_genesis: r.word(), recovery_rule: r.word(), release_vk_commit: r.word(),
        envelope_version: 1, staleness_window: 100,
    };
    let cb1 = r.word();
    let (coin_reg, tx_reg) = signed_spend(&c, &mut r, reg_a_in, reg_a_out, move |_o, inp, out| {
        WireTx::bridge_register(1_000, 1_000_000, vec![inp], vec![out], params)
    });
    let body1 = tx_wire::serialize_producer_body(&[(EMISSION_INITIAL + sec_reg, cb1)], &[tx_reg]);

    let cb2 = r.word();
    let (coin_v1, tx_v1) = signed_spend(&c, &mut r, v1_a_in, v1_a_out, |_o, inp, out| {
        WireTx::v1(100, 1_000_000, vec![inp], vec![out])
    });
    let body2 = tx_wire::serialize_producer_body(&[(EMISSION_INITIAL, cb2)], &[tx_v1]);

    let genesis_root: Word12 = prover.seed_genesis(&[coin_reg, coin_v1]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let mut hdr = [0u8; specie_prover::header::HEADER_LEN];
    hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());

    let body1 = prover.place_body(&body1, CLASS).expect("reference placement");
    let (wrap1, ring1) = prover.build_block_from_body(&hdr, &body1, CLASS).expect("register block reconstructs");
    let (r1, q1) = (prover.tree_root(), prover.ring_root());
    let br1 = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(),
        &core::array::from_fn(|i| wrap1.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]));
    assert_eq!(prover.height(), 1);
    let hdr1 = mine_canonicity_header_ring_bridge(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1),
        word_bytes12_kb(&wrap1.public_inputs[42..54]), word_bytes12_kb(&br1), 0);
    let pw1 = hdr1.pow_words().unwrap();
    let p1 = prover.prove_step(None, &wrap1, &ring1, &pw1, 0, Some((&genesis_root[..], &genesis_id)))
        .expect("prove_step base (register)");
    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c);
    assert_ne!(prover.reg_root(), reg_genesis, "sanity: the register advanced the registry off genesis");

    let body2 = prover.place_body(&body2, CLASS).expect("reference placement");
    let (wrap2, ring2) = prover.build_block_from_body(&hdr, &body2, CLASS).expect("v1 block reconstructs");
    let (r2, q2) = (prover.tree_root(), prover.ring_root());
    let op_digest2: Word12 = core::array::from_fn(|i| wrap2.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]);
    assert_eq!(op_digest2, ZERO12, "a v1 block has no bridge op ⇒ ZERO12 op-digest");
    let br2 = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &op_digest2);
    assert_eq!(prover.height(), 2);
    let hdr2 = mine_canonicity_header_ring_bridge(hdr1.id(), word_bytes12_kb(&r2), word_bytes12_kb(&q2),
        word_bytes12_kb(&wrap2.public_inputs[42..54]), word_bytes12_kb(&br2), 1);
    let pw2 = hdr2.pow_words().unwrap();
    let p2 = prover.prove_step(Some(&p1), &wrap2, &ring2, &pw2, 0, None)
        .expect("prove_step fold (v1 after a bridge op) — the cached identity aggregate must carry the LIVE reg root");
    assert!(prover.verify(p2), "register→v1 aggregate verifies under the fold VK");
    eprintln!("PROBE: v1 no-op block after a bridge op folded + verified (stale-identity-fallback regression closed)");
}
