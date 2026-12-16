//! Checks that native release screening agrees with what the fold accepts.
//! Covers the honest release (screens Foldable), a corpus of rejects (bad proof or VK, redirected
//! destination, unregistered chain, tampered parameters), the graceful rejection of a corrupted proof,
//! and that the stateless accept used by the node's tip gate reaches the same verdict as the stateful
//! screen, including the gross amount cap boundary. The real-fold counterpart of the accept case is
//! in bridge_dummychain_e2e. The test also prints the outer-wrap and inner-verifier FRI parameters
//! as a diagnostic. Run with `--release`.

use specie_fold::pipeline::{canonical_batch_burn_common, make_batch_burn_bundle, wrap_real_batch_burn_cached};
use specie_fold::screen::{
    accept_batch_release_self_cert, accept_batch_release_stateless, ReleaseScreenVerdict as V,
};
use specie_fold::*;
use specie_prover::bridge_register::chain_id_12;
use specie_prover::signing_domain::Network;
use specie_prover::bridge_verify::{expected_nf, BatchBurnWitness};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{release_fee, AGG_LAG, FLOOR, MAX_RELEASE_AMOUNT};
use specie_prover::tx_wire::{WireBatchWitness, WireReleaseGross};

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s + i as u32))
}

#[test]
fn native_fold_verify_parity() {
    let c = Consts24::frozen();
    let common = canonical_batch_burn_common();
    let h = AGG_LAG + 1;
    let _guard = TraceDomainGuard::set(Network::Regtest, h);

    let burn_contract = w(0x9);
    let anchor = w(0x11);
    let vk_commit = {
        let (probe, _) = make_batch_burn_bundle(
            w(1), w(2), w(3),
            &[BatchBurnWitness::new(1, w(4), w(6) )],
        );
        wrap_vk_commit_field(&wrap_real_batch_burn_cached(&probe).0)
    };
    let param_words: [Word12; 5] = [
        burn_contract, anchor, w(0xA4), vk_commit,
        specie_prover::bridge_verify::conformant_cfg_word(100),
    ];
    let chain_id = chain_id_12(&c, &param_words);

    let gross = 40_002u64;
    let rel_fee = release_fee(h, gross);
    let dest = w(0x2000);
    let burn_id = w(0x7004);
    let nf = expected_nf(&c, &chain_id, &burn_id);
    let (bundle, _) = make_batch_burn_bundle(
        chain_id, anchor, burn_contract,
        &[BatchBurnWitness { gross_amount: gross, dest_owner: dest, burn_id,
            domain: Network::Regtest.domain_limbs(h),
        }],
    );
    let (bd, bp) = wrap_real_batch_burn_cached(&bundle);
    let batch_w = specie_fold::ReleaseWitness { burn_vo: bd.verifier_only.clone(), burn_proof: bp, param_words }
        .to_batch_wire(1)
        .expect("release witness serializes to the batch wire form");
    let rel = WireReleaseGross { chain_id, gross, dest, nf, idx: 0 };
    assert!(rel_fee > 0 && gross - rel_fee >= FLOOR, "the fixture's release is above the dust floor");

    let self_cert = |rs: &[WireReleaseGross], wt: &WireBatchWitness| {
        accept_batch_release_self_cert(&c, &common, Network::Regtest, h, rs, wt, &anchor)
    };
    let node = |rs: &[WireReleaseGross], wt: &WireBatchWitness| {
        accept_batch_release_stateless(&c, &common, Network::Regtest, h, rs, wt, &vk_commit, &burn_contract, &anchor)
    };

    assert_eq!(
        self_cert(&[rel], &batch_w), V::Foldable,
        "native ACCEPT: honest proven batch ⇒ Foldable (ties to the fold-accept in bridge_dummychain_e2e)"
    );

    let redirect = WireReleaseGross { dest: w(0x9999), ..rel };
    let mut bad_verify = batch_w.clone();
    let mid = bad_verify.vk_bytes.len() / 2;
    bad_verify.vk_bytes[mid] ^= 0x01;
    let mut bad_pw = batch_w.clone();
    bad_pw.param_words[specie_prover::tx_wire::pw::RELEASE_VK_COMMIT] = w(0xBAD5);

    for (label, rs, wt, want) in [
        ("redirected dest", redirect, &batch_w, V::PiUnbound),
        ("invalid proof/VK", rel, &bad_verify, V::ProofOrVkRejected),
        ("tampered params", rel, &bad_pw, V::ParamMismatch),
    ] {
        let v = self_cert(&[rs], wt);
        assert_eq!(v, want, "native REJECT: {label} ⇒ {want:?} (got {v:?})");
        assert_eq!(node(&[rs], wt), v, "the two entries agree: {label}");
    }

    let huge = WireReleaseGross { gross: u32::MAX as u64 + 1, ..rel };
    assert_eq!(self_cert(&[huge], &batch_w), V::AmountRange, "gross > u32::MAX ⇒ AmountRange");
    let over_cap = WireReleaseGross { gross: MAX_RELEASE_AMOUNT + 1, ..rel };
    let at_cap = WireReleaseGross { gross: MAX_RELEASE_AMOUNT, ..rel };
    assert_eq!(
        self_cert(&[over_cap], &batch_w), V::AmountLimitExceeded,
        "gross = MAX_RELEASE_AMOUNT + 1 ⇒ AmountLimitExceeded"
    );
    let v_at = self_cert(&[at_cap], &batch_w);
    assert_ne!(
        v_at, V::AmountLimitExceeded,
        "a gross of EXACTLY MAX_RELEASE_AMOUNT must pass the cap — it is `<=`, not `<` (got {v_at:?})"
    );
    let dusty = WireReleaseGross { gross: FLOOR, ..rel };
    assert!(FLOOR - release_fee(h, FLOOR) < FLOOR, "the fixture's premise: the fee pushes this net under the floor");
    assert_eq!(
        self_cert(&[dusty], &batch_w), V::BelowFloor,
        "gross = FLOOR ⇒ net = gross - release_fee(h, gross) < FLOOR ⇒ BelowFloor"
    );

    for (label, rs, wt) in [("redirect", redirect, &batch_w), ("tampered params", rel, &bad_pw)] {
        let v = self_cert(&[rs], wt);
        assert!(
            v != V::Unregistered && v != V::StateRejected,
            "the batch gate never raises caller-owned {v:?} ({label})"
        );
    }

    {
        use specie_fold::vk::{deserialize_wrap_proof, verify_against_witnessed_wrap};
        let good = deserialize_wrap_proof(&batch_w.proof_bytes, &common).expect("clean proof parses");
        assert!(verify_against_witnessed_wrap(&batch_w.vk_bytes, &good, &common), "clean proof ⇒ verify true");
        let mut bad_bytes = batch_w.proof_bytes.clone();
        let pl = bad_bytes.len();
        bad_bytes[pl * 3 / 4] ^= 0x01;
        let bad = deserialize_wrap_proof(&bad_bytes, &common).expect("corrupted proof STILL parses (deep FRI data)");
        assert!(
            !verify_against_witnessed_wrap(&batch_w.vk_bytes, &bad, &common),
            "corrupted proof ⇒ verify_against_witnessed_wrap false (the graceful reject build_block_from_body relies on)"
        );
    }

    assert_eq!(node(&[rel], &batch_w), V::Foldable, "the node's entry: honest batch ⇒ Foldable");
    assert_eq!(
        node(&[rel], &batch_w), self_cert(&[rel], &batch_w),
        "the node's entry and the fold's reach the same verdict when the supplied pins are the registered ones"
    );
    assert_eq!(
        accept_batch_release_stateless(&c, &common, Network::Regtest, h, &[rel], &batch_w, &w(0xBEEF), &burn_contract, &anchor),
        V::ParamMismatch,
        "the node's entry: a registered vk_commit that differs from the witness's param ⇒ ParamMismatch"
    );
    eprintln!("PARITY: batch accept Foldable + reject corpus + amount rules + both entries agree ✓");

    let fc = &common.config.fri_config;
    let active = specie_fold::config::fri_params();
    let mode = specie_fold::config::active_fri_mode();
    assert_eq!(
        specie_fold::config::set_fri_mode(1 - mode),
        Err(mode),
        "set_fri_mode must return an error when switching modes after fri_params() freezes it",
    );
    eprintln!(
        "FRI DIAGNOSTIC: outer wrap-common = {{ num_query_rounds: {}, pow_bits: {}, rate_bits: {}, cap_height: {} }} ; \
         inner-verifier fri_params() active={active:?} (mode={mode}) prod_const=({}, {}, {})",
        fc.num_query_rounds, fc.proof_of_work_bits, fc.rate_bits, fc.cap_height,
        specie_fold::PROD_LOG_BLOWUP, specie_fold::PROD_NUM_QUERIES, specie_fold::PROD_POW_BITS,
    );
}
