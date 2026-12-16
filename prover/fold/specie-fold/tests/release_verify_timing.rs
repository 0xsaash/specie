//! Measures the native verify time of one release proof, as a full node would pay it at the tip
//! if block validation verified the release proof at connect instead of deferring to the fold.
//! Builds one real wrap burn proof in setup, then loops the stateless node check
//! (deserialize, verify against the witnessed wrap, bind public inputs) and reports latency.
//! It first asserts the accepting path, so the timing is not of a fast reject.
//! Ignored by default; run manually with `--release --nocapture`.

use specie_fold::pipeline::{canonical_batch_burn_common, make_batch_burn_bundle, wrap_real_batch_burn_cached};
use specie_fold::screen::{accept_batch_release_stateless, ReleaseScreenVerdict};
use specie_fold::vk::{deserialize_wrap_proof, verify_against_witnessed_wrap};
use specie_fold::*;
use specie_prover::bridge_register::chain_id_12;
use specie_prover::signing_domain::Network;
use specie_prover::bridge_verify::{expected_nf, BatchBurnWitness};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::AGG_LAG;
use specie_prover::tx_wire::WireReleaseGross;
use std::time::Instant;

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s + i as u32))
}

#[test]
#[ignore = "perf/timing harness — builds a REAL wrap proof; run manually with --release --nocapture, not in the gate"]
fn per_release_native_verify_time() {
    let c = Consts24::frozen();
    let common = canonical_batch_burn_common();
    let h = AGG_LAG + 1;
    let _guard = TraceDomainGuard::set(Network::Regtest, h);

    let burn_contract = w(0x9);
    let anchor = w(0x11);
    let (probe_bundle, _) = make_batch_burn_bundle(
        w(1), w(2), w(3),
        &[BatchBurnWitness::new(1, w(4), w(6) )],
    );
    let vk_commit = wrap_vk_commit_field(&wrap_real_batch_burn_cached(&probe_bundle).0);
    let param_words: [Word12; 5] = [
        burn_contract, anchor, w(0xA4), vk_commit,
        specie_prover::bridge_verify::conformant_cfg_word(100),
    ];
    let chain_id = chain_id_12(&c, &param_words);

    let gross = 40_002u64;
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

    let check = || {
        accept_batch_release_stateless(
            &c, &common, Network::Regtest, h, &[rel], &batch_w, &vk_commit, &burn_contract, &anchor,
        )
    };

    assert_eq!(check(), ReleaseScreenVerdict::Foldable, "must time the accepting path");

    let n = 50u32;
    let proof_bytes_len = batch_w.proof_bytes.len();
    let vk_bytes_len = batch_w.vk_bytes.len();

    let t0 = Instant::now();
    for _ in 0..n {
        let v = check();
        std::hint::black_box(&v);
    }
    let full = t0.elapsed() / n;

    let proof = deserialize_wrap_proof(&batch_w.proof_bytes, &common).expect("deser");
    let t1 = Instant::now();
    for _ in 0..n {
        let ok = verify_against_witnessed_wrap(&batch_w.vk_bytes, &proof, &common);
        std::hint::black_box(ok);
    }
    let verify_only = t1.elapsed() / n;

    let t2 = Instant::now();
    for _ in 0..n {
        let p = deserialize_wrap_proof(&batch_w.proof_bytes, &common);
        std::hint::black_box(p.is_some());
    }
    let deser_only = t2.elapsed() / n;

    eprintln!("\n=== per-batch native verify (n={n}, b_cnt=1) ===");
    eprintln!("proof_bytes = {proof_bytes_len} B, vk_bytes = {vk_bytes_len} B");
    eprintln!("FULL stateless check  (deser+verify+PI-bind): {full:?}");
    eprintln!("  verify-only:                                {verify_only:?}");
    eprintln!("  deserialize-only:                           {deser_only:?}");
    eprintln!(
        "worst-case block of {} batches (K={} releases) -> +{:?} tip latency",
        specie_prover::air::bridge_block24::MAX_BATCHES,
        specie_prover::registry_w24::MAX_BRIDGE_PROOFS,
        full * specie_prover::air::bridge_block24::MAX_BATCHES as u32
    );
    eprintln!();
}
