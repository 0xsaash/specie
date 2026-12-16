//! A6 negative: a batch naming the wrong signing domain is rejected natively
//! and fails wrap verification. Attest under Mainnet, accept under Regtest.

use specie_fold::pipeline::{canonical_batch_burn_common, make_batch_burn_bundle, wrap_real_batch_burn_cached};
use specie_fold::screen::{accept_batch_release_stateless, ReleaseScreenVerdict};
use specie_fold::vk::{verify_batch_burn_wrap, WrapReleaseError};
use specie_fold::*;
use specie_prover::bridge_register::chain_id_12;
use specie_prover::bridge_verify::{expected_nf, BatchBurnWitness};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::signing_domain::Network;
use specie_prover::state_machine::{release_fee, AGG_LAG, FLOOR};
use specie_prover::tx_wire::WireReleaseGross;

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s + i as u32))
}

#[test]
fn wrong_domain_is_rejected_natively_and_fails_to_verify() {
    let c = Consts24::frozen();
    let common = canonical_batch_burn_common();
    let h = AGG_LAG + 1;

    let _dom = TraceDomainGuard::set(Network::Mainnet, 0);

    let burn_contract = w(0x9);
    let anchor = w(0x11);
    let vk_commit = {
        let (probe, _) = make_batch_burn_bundle(
            w(1),
            w(2),
            w(3),
            &[BatchBurnWitness::new(1, w(4), w(6))],
        );
        wrap_vk_commit_field(&wrap_real_batch_burn_cached(&probe).0)
    };
    let param_words: [Word12; 5] = [
        burn_contract,
        anchor,
        w(0xA4),
        vk_commit,
        specie_prover::bridge_verify::conformant_cfg_word(100),
    ];
    let chain_id = chain_id_12(&c, &param_words);

    let gross = 40_002u64;
    let dest = w(0x2000);
    let burn_id = w(0x7004);
    let nf = expected_nf(&c, &chain_id, &burn_id);
    assert!(gross - release_fee(h, gross) >= FLOOR);

    let (bundle, _) = make_batch_burn_bundle(
        chain_id,
        anchor,
        burn_contract,
        &[BatchBurnWitness::new(gross, dest, burn_id)],
    );
    let (bd, bp) = wrap_real_batch_burn_cached(&bundle);
    let batch_w = specie_fold::ReleaseWitness {
        burn_vo: bd.verifier_only.clone(),
        burn_proof: bp.clone(),
        param_words,
    }
    .to_batch_wire(1)
    .expect("the Mainnet batch serializes");
    let rel = WireReleaseGross {
        chain_id,
        gross,
        dest,
        nf,
        idx: 0,
    };

    assert_eq!(
        accept_batch_release_stateless(
            &c,
            &common,
            Network::Mainnet,
            h,
            &[rel],
            &batch_w,
            &vk_commit,
            &burn_contract,
            &anchor,
        ),
        ReleaseScreenVerdict::Foldable,
        "the same-domain accept must pass so the negative is not a setup failure"
    );

    assert_eq!(
        accept_batch_release_stateless(
            &c,
            &common,
            Network::Regtest,
            h,
            &[rel],
            &batch_w,
            &vk_commit,
            &burn_contract,
            &anchor,
        ),
        ReleaseScreenVerdict::PiUnbound,
        "a batch naming Mainnet must be rejected natively under Regtest"
    );

    let items = [specie_prover::bridge_verify::BurnItem {
        gross_amount: gross,
        dest_owner: dest,
        nf,
    }];
    assert_eq!(
        verify_batch_burn_wrap(
            &c,
            &common,
            &vk_commit,
            &burn_contract,
            &anchor,
            &chain_id,
            &items,
            Network::Regtest.domain_limbs(h),
            &batch_w.vk_bytes,
            &bp,
        ),
        Err(WrapReleaseError::PiUnbound),
        "wrap verification under the wrong domain must fail"
    );
}
