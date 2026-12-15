//! Heavy differential test: raw wire bytes through the real producer path must be provable exactly
//! when the block is valid, for the tx-expiry and fee-ceiling rules.
//! The block-level differential runs the segment-based block_tx24 AIR without the digest-accumulator
//! lane, so `expiry >= H` and `realized + sec_fee <= fee_max` are not otherwise tested. This test
//! parses producer-body wire bytes, builds the block and folds it. A valid block must prove; a block
//! whose only defect is an expired tx or an over-ceiling fee must not build.
//! Each case is a real signed block prove, so the test is `#[ignore]` (nightly). Run: `cargo test
//! --release --test wire_block_tx24_differential -- --ignored --test-threads=1`.

use specie_fold::testkit::Sm;
use specie_fold::*;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, sec_fee, vsize, BASE_FEE_GENESIS};
use specie_prover::tx_wire::{self, WireTx};

const CLASS: usize = 128;

/// Builds a 1-in/1-out signed spend with explicit fee ceiling and expiry height, plus its coin.
fn signed_spend(c: &Consts24, r: &mut Sm, a_in: u64, a_out: u64, fee_max: u64, expiry: u64) -> (Word12, WireTx) {
    specie_fold::testkit::signed_spend(c, r, a_in, a_out, |_owner, inp, out| WireTx {
        version: 1,
        fee_max,
        expiry_height: expiry,
        inputs: vec![inp],
        outputs: vec![out],
        lock: None,
        reg_params: None,
    })
}

/// Places, builds, folds and verifies a body; returns the verdict, panicking on honest-fixture failure.
fn wire_provable(prover: &mut FoldProver, hdr: &[u8; specie_prover::header::HEADER_LEN], body: &[u8],
                 prev: Option<&plonky2::plonk::proof::ProofWithPublicInputs<p3_koala_bear::KoalaBear, C, D, NHO>>,
                 genesis: Option<(&[F], &[u8; 32])>) -> bool {
    let c = Consts24::frozen();
    let placed = prover.place_body(body, CLASS).expect("honest fixture places");
    let body: &[u8] = &placed;
    let (wrap, ring) = prover.build_block_from_body(hdr, body, CLASS).expect("honest fixture builds");
    let (r, q) = (prover.tree_root(), prover.ring_root());
    let bd_slot = specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST;
    let br = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(),
        &core::array::from_fn(|i| wrap.public_inputs[bd_slot + i]));
    let h = mine_canonicity_header_ring_bridge(genesis.map(|(_, id)| *id).unwrap_or([0u8; 32]),
        word_bytes12_kb(&r), word_bytes12_kb(&q), word_bytes12_kb(&wrap.public_inputs[42..54]), word_bytes12_kb(&br),
        0u32);
    let pw = h.pow_words().unwrap();
    let p = prover.prove_step(prev, &wrap, &ring, &pw, 0, genesis).expect("honest fixture folds");
    prover.verify(p)
}

#[test]
#[ignore]
fn wire_expiry_fee_ceiling_differential() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0xD1FF_C0DE);
    let mut prover = FoldProver::new(1);

    let a_in = 1_000_000u64;
    let emission = specie_prover::state_machine::EMISSION_INITIAL;
    let mut hdr = [0u8; specie_prover::header::HEADER_LEN];
    hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());

    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let security = sec_fee(1, a_in);
    assert!(security > 0);
    assert_eq!(security, sec_fee(2, a_in), "both fixture heights use the same rate");
    let total_fee = rfee + security;
    let amount_out = a_in - total_fee;
    let (coin_ok, tx_ok) = signed_spend(&c, &mut r, a_in, amount_out, total_fee + 50, 1000);
    let (coin_exp, tx_exp) = signed_spend(&c, &mut r, a_in, amount_out, total_fee + 50, 1);
    let (coin_fee, tx_fee) = signed_spend(&c, &mut r, a_in, amount_out, total_fee - 1, 1000);
    assert!(rfee <= tx_fee.fee_max && total_fee > tx_fee.fee_max,
            "the over-ceiling case isolates FSUM, while still conserving both fees");

    let genesis_root = prover.seed_genesis(&[coin_ok, coin_exp, coin_fee]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let body_ok = tx_wire::serialize_producer_body(&[(emission + security, r.word())], &[tx_ok]);
    assert!(wire_provable(&mut prover, &hdr, &body_ok, None, Some((&genesis_root[..], &genesis_id))),
        "VALID block (expiry ok, fee within ceiling) MUST prove — else a liveness hole");
    let p1_tip = prover.height();
    assert_eq!(p1_tip, 1, "the valid block advanced the tip");
    eprintln!("DIFFERENTIAL: valid wire block PROVES ✓");

    let body_exp = tx_wire::serialize_producer_body(&[(emission + security, r.word())], &[tx_exp]);
    let body_exp = prover.place_body(&body_exp, CLASS).expect("expired fixture places");
    assert!(prover.build_block_from_body(&hdr, &body_exp, CLASS).is_none(),
        "an EXPIRED tx (expiry < H) MUST NOT prove — the fold would prove a block full nodes reject");
    assert_eq!(prover.height(), 1, "a rejected block does not advance the tip");
    eprintln!("DIFFERENTIAL: expired-tx wire block REJECTED (expiry weld) ✓");

    let body_fee = tx_wire::serialize_producer_body(&[(emission + security, r.word())], &[tx_fee]);
    let body_fee = prover.place_body(&body_fee, CLASS).expect("fee-ceiling fixture places");
    assert!(prover.build_block_from_body(&hdr, &body_fee, CLASS).is_none(),
        "an OVER-CEILING total fee MUST NOT build");
    assert_eq!(prover.height(), 1, "an over-ceiling block does not advance the tip");
    eprintln!("DIFFERENTIAL: over-ceiling-fee wire block REJECTED (fee-ceiling weld) ✓");
}
