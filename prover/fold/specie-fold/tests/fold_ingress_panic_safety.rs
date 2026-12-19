//! Fold proof/VK byte parsing rejects hostile inputs without panicking.
//!
//! Malformed-body entry checks share the real prover in `fold_step_weld_negatives`.
//! Release-fold cases run in `bridge_dummychain_e2e`, `bridge_ramp_release_noop`
//! and `release_screen`. The function inventory below checks ingress coverage: every `pub fn`
//! in prove.rs, vk.rs and screen.rs must be listed as ingress (peer bytes) or as not-ingress.

use specie_fold::vk::{
    decode_verifier_only_canonical, deserialize_wrap_proof, verify_against_witnessed_wrap, verify_proof_against_vo,
    verify_supplied_wrap, MAX_WRAP_PROOF_BYTES, MAX_WRAP_VK_BYTES,
};
use specie_fold::*;
use specie_prover::bridge_register::chain_id_12;
use specie_prover::signing_domain::Network;
use specie_prover::bridge_verify::{expected_nf, BurnPIs};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::F_FEE;

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s + i as u32))
}

/// Wrap verifiers return false or None on hostile bytes, never panic; the honest proof passes.
#[test]
fn verify_and_deserialize_reject_hostile_bytes_without_panic() {
    let c = Consts24::frozen();
    let common = specie_fold::testkit::canonical_burn_common();

    let probe = wrap_real_burn(&make_burn_bundle(&BurnPIs {
        remote_chain_id: w(1), anchored_head: w(2), burn_contract: w(3), amount: 1, dest_owner: w(4),
        nf: expected_nf(&c, &w(1), &w(6)), burn_id: w(6),
    }));
    let vk_commit = wrap_vk_commit_field(&probe.0);

    let burn_contract = w(0x9);
    let anchor = w(0x11);
    let param_words: [Word12; 5] = [burn_contract, anchor, w(0xA4), vk_commit, specie_prover::bridge_verify::conformant_cfg_word(100)];
    let chain_id = chain_id_12(&c, &param_words);

    let net = 40_000u64;
    let gross = net + F_FEE;
    let dest = w(0x2000);
    let burn_id = w(0x7004);
    let nf = expected_nf(&c, &chain_id, &burn_id);
    let (bd, bp) = wrap_real_burn(&make_burn_bundle(&BurnPIs {
        remote_chain_id: chain_id, anchored_head: anchor, burn_contract, amount: gross, dest_owner: dest, nf, burn_id,
    }));
    let burn_vo = bd.verifier_only.clone();
    let wire = specie_fold::ReleaseWitness { burn_vo: burn_vo.clone(), burn_proof: bp.clone(), param_words }
        .to_wire()
        .expect("release witness serializes to wire");
    let batch = specie_fold::ReleaseWitness { burn_vo: burn_vo.clone(), burn_proof: bp.clone(), param_words }
        .to_batch_wire(0).expect("serializable witness");
    use specie_fold::screen::{accept_batch_release_self_cert, accept_batch_release_stateless, ReleaseScreenVerdict};
    assert_eq!(accept_batch_release_self_cert(&c, &common, Network::Regtest, 1, &[], &batch, &anchor), ReleaseScreenVerdict::Malformed);
    assert_eq!(accept_batch_release_stateless(&c, &common, Network::Regtest, 1, &[], &batch, &vk_commit, &burn_contract, &anchor),
        ReleaseScreenVerdict::Malformed);
    assert!(specie_fold::vk::verify_batch_burn_wrap(&c, &common, &vk_commit, &burn_contract,
        &anchor, &chain_id, &[], specie_prover::signing_domain::trace_signing_domain(), &batch.vk_bytes, &bp).is_err());
    let vk_bytes = wire.vk_bytes.clone();

    assert!(verify_proof_against_vo(&burn_vo, &bp, &common), "honest proof verifies against its VO");
    assert!(verify_against_witnessed_wrap(&vk_bytes, &bp, &common), "honest proof verifies against witnessed VK");
    assert!(verify_supplied_wrap(&vk_bytes, &bp, &vk_commit, &common), "honest proof verifies against registered commit");
    assert!(deserialize_wrap_proof(&wire.proof_bytes, &common).is_some(), "honest proof bytes parse");
    assert!(decode_verifier_only_canonical(&vk_bytes).is_some(), "honest VK bytes parse");

    for (label, bad_vk) in [
        ("0-byte VK", Vec::<u8>::new()),
        ("sub-8-byte VK", vec![1u8, 2, 3]),
        ("truncated VK (first half)", vk_bytes[..vk_bytes.len() / 2].to_vec()),
        ("garbage VK (right length)", vec![0xABu8; vk_bytes.len()]),
        ("oversized VK", vec![0x00u8; MAX_WRAP_VK_BYTES + 1]),
    ] {
        assert!(!verify_against_witnessed_wrap(&bad_vk, &bp, &common), "witnessed: {label} ⇒ false, no panic");
        assert!(!verify_supplied_wrap(&bad_vk, &bp, &vk_commit, &common), "supplied: {label} ⇒ false, no panic");
        assert!(decode_verifier_only_canonical(&bad_vk).is_none(), "decode: {label} ⇒ None, no panic");
    }

    assert!(
        !verify_supplied_wrap(&vk_bytes, &bp, &w(0xDEAD), &common),
        "a valid VK whose commit != the registered vk_commit ⇒ false (no attacker-VK authorization)"
    );

    let mut cbytes = wire.proof_bytes.clone();
    let n = cbytes.len();
    cbytes[n * 3 / 4] ^= 0x01;
    let corrupt = deserialize_wrap_proof(&cbytes, &common).expect("still parses");
    assert!(!verify_proof_against_vo(&burn_vo, &corrupt, &common), "corrupted proof ⇒ false, no panic (VO)");
    assert!(!verify_against_witnessed_wrap(&vk_bytes, &corrupt, &common), "corrupted proof ⇒ false, no panic (witnessed)");
    assert!(!verify_supplied_wrap(&vk_bytes, &corrupt, &vk_commit, &common), "corrupted proof ⇒ false, no panic (supplied)");

    assert!(deserialize_wrap_proof(&[], &common).is_none(), "empty ⇒ None");
    assert!(deserialize_wrap_proof(&[0u8; 32], &common).is_none(), "garbage ⇒ None");
    assert!(deserialize_wrap_proof(&vec![0u8; MAX_WRAP_PROOF_BYTES + 1], &common).is_none(), "oversized ⇒ None (bound before parse)");
    assert!(deserialize_wrap_proof(&wire.proof_bytes[..n / 2], &common).is_none(), "truncated ⇒ None");
}

#[test]
fn batch_wrap_verify_rejects_hostile_bytes_without_panic() {
    use specie_fold::pipeline::{canonical_batch_burn_common, make_batch_burn_bundle, wrap_real_batch_burn_cached};
    use specie_fold::vk::{verify_batch_burn_wrap, WrapReleaseError};
    use specie_prover::bridge_verify::{expected_nf, BatchBurnWitness, BurnItem};

    let c = Consts24::frozen();
    let common = canonical_batch_burn_common();
    let (burn_contract, anchor) = (w(0x9), w(0x11));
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

    let (gross, dest, burn_id) = (40_002u64, w(0x2000), w(0x7004));
    let nf = expected_nf(&c, &chain_id, &burn_id);
    let (bundle, _) = make_batch_burn_bundle(
        chain_id, anchor, burn_contract,
        &[BatchBurnWitness { gross_amount: gross, dest_owner: dest, burn_id,
            domain: specie_prover::signing_domain::trace_signing_domain(),
        }],
    );
    let (bd, bp) = wrap_real_batch_burn_cached(&bundle);
    let wire = specie_fold::ReleaseWitness { burn_vo: bd.verifier_only.clone(), burn_proof: bp.clone(), param_words }
        .to_batch_wire(1)
        .expect("the batch witness serializes");
    let items = [BurnItem { gross_amount: gross, dest_owner: dest, nf }];
    macro_rules! vf {
        ($vk:expr, $proof:expr) => {
            verify_batch_burn_wrap(&c, &common, &vk_commit, &burn_contract, &anchor, &chain_id, &items, specie_prover::signing_domain::trace_signing_domain(), $vk, $proof)
        };
    }

    assert_eq!(vf!(&wire.vk_bytes, &bp), Ok(()), "the honest batch wrap verifies");

    for (label, bad_vk) in [
        ("0-byte VK", Vec::<u8>::new()),
        ("sub-8-byte VK", vec![1u8, 2, 3]),
        ("truncated VK (first half)", wire.vk_bytes[..wire.vk_bytes.len() / 2].to_vec()),
        ("garbage VK (right length)", vec![0xABu8; wire.vk_bytes.len()]),
        ("oversized VK", vec![0x00u8; MAX_WRAP_VK_BYTES + 1]),
    ] {
        assert_eq!(vf!(&bad_vk, &bp), Err(WrapReleaseError::BadProofOrVk), "batch: {label} ⇒ Err, no panic");
    }

    let mut cbytes = wire.proof_bytes.clone();
    let n = cbytes.len();
    cbytes[n * 3 / 4] ^= 0x01;
    let corrupt = deserialize_wrap_proof(&cbytes, &common).expect("still parses against the batch envelope");
    assert_eq!(
        vf!(&wire.vk_bytes, &corrupt), Err(WrapReleaseError::BadProofOrVk),
        "batch: a corrupted proof ⇒ Err, no panic"
    );

    assert!(deserialize_wrap_proof(&[], &common).is_none(), "batch: empty ⇒ None");
    assert!(deserialize_wrap_proof(&[0u8; 32], &common).is_none(), "batch: garbage ⇒ None");
    assert!(
        deserialize_wrap_proof(&vec![0u8; MAX_WRAP_PROOF_BYTES + 1], &common).is_none(),
        "batch: oversized ⇒ None (bound before parse)"
    );
    assert!(deserialize_wrap_proof(&wire.proof_bytes[..n / 2], &common).is_none(), "batch: truncated ⇒ None");
    eprintln!("BATCH hostile bytes: VK/proof corruption ⇒ typed Err, parse bounds ⇒ None, no panic ✓");
}

/// Batch release screens refuse hostile witnesses with a verdict, never a panic.
#[test]
fn batch_release_screens_reject_hostile_witnesses_without_panic() {
    use specie_fold::pipeline::canonical_batch_burn_common;
    use specie_fold::screen::{accept_batch_release_self_cert, accept_batch_release_stateless, ReleaseScreenVerdict};
    use specie_prover::registry_w24::MAX_BRIDGE_PROOFS;
    use specie_prover::tx_wire::{WireBatchWitness, WireReleaseGross};

    let c = Consts24::frozen();
    let common = canonical_batch_burn_common();
    let height = 100u64;
    let burn_contract = w(0x9);
    let anchor = w(0x11);
    let vk_commit = w(0x31);
    let param_words: [Word12; 5] =
        [burn_contract, anchor, w(0xA4), vk_commit, specie_prover::bridge_verify::conformant_cfg_word(100)];
    let chain_id = chain_id_12(&c, &param_words);
    let rel = |k: u32| WireReleaseGross {
        chain_id, gross: 4_000_000, dest: w(0x2000 + k), nf: w(0x5000 + k), idx: k,
    };
    let releases: Vec<WireReleaseGross> = (0..4).map(rel).collect();
    let witness = |b_cnt: u32, proof_bytes: Vec<u8>| WireBatchWitness {
        b_cnt, proof_bytes, vk_bytes: vec![0xABu8; 64], param_words,
    };
    let both = |rels: &[WireReleaseGross], wit: &WireBatchWitness| {
        (
            accept_batch_release_self_cert(&c, &common, Network::Regtest, height, rels, wit, &anchor),
            accept_batch_release_stateless(&c, &common, Network::Regtest, height, rels, wit, &vk_commit, &burn_contract, &anchor),
        )
    };
    let garbage = vec![0x5Au8; 64];

    let too_many: Vec<WireReleaseGross> = (0..MAX_BRIDGE_PROOFS + 1).map(rel).collect();
    for (label, rels, wit) in [
        ("no releases", &releases[..0], witness(0, garbage.clone())),
        ("count disagrees with releases", &releases[..], witness(3, garbage.clone())),
        ("count above the ceiling", &too_many[..], witness(MAX_BRIDGE_PROOFS + 1, garbage.clone())),
    ] {
        assert_eq!(both(rels, &wit), (ReleaseScreenVerdict::Malformed, ReleaseScreenVerdict::Malformed), "{label}");
    }

    let mut foreign = releases.clone();
    foreign[2].chain_id = w(0x77);
    let wit = witness(4, garbage.clone());
    assert_eq!(both(&foreign, &wit), (ReleaseScreenVerdict::ParamMismatch, ReleaseScreenVerdict::ParamMismatch), "mixed chains");

    for (label, bytes) in [
        ("empty proof", Vec::new()),
        ("short garbage proof", vec![0u8; 32]),
        ("garbage proof", garbage.clone()),
        ("oversized proof", vec![0u8; MAX_WRAP_PROOF_BYTES + 1]),
    ] {
        assert_eq!(
            both(&releases, &witness(4, bytes)),
            (ReleaseScreenVerdict::Malformed, ReleaseScreenVerdict::Malformed),
            "{label}: refused at the proof parse"
        );
    }
}

use std::fs;
use std::path::PathBuf;

fn src(rel: &str) -> String {
    fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(rel)).unwrap()
}

const INGRESS: &[&str] = &[
    "build_block_from_body",
    "build_block_from_body_with_release_witnesses",
    "build_block_from_body_with_batch_witnesses",
    "prove_step_with_ring_path",
    "prove_step",
    "fold_stateless",
    "reset_to_genesis_with",
    "reset_to_empty_genesis",
    "verify_supplied_wrap",
    "decode_verifier_only_canonical",
    "verify_against_witnessed_wrap",
    "verify_proof_against_vo",
    "verify_and_apply_wrap_release",
    "verify_batch_burn_wrap",
    "deserialize_wrap_proof",
    "accept_release_stateless",
    "accept_batch_release_stateless",
    "accept_batch_release_self_cert",
];

// Every entry is classified, so a new ingress function cannot be added without a coverage decision.
const NOT_INGRESS: &[&str] = &[
    "ring_wrap_bundle", "set_fault", "to_wire", "to_batch_wire", "new", "new_with_ring_depth", "common", "vk_bytes",
    "verify", "decode_aggregate", "height", "tree_root", "seed_genesis", "ring_root", "reg_root",
    "null_root", "bridge_agg_fingerprint", "registry", "nullifier", "burn_common", "tree_contains",
    "seed_ring_slot", "ring_depth", "vk_digest", "is_poisoned", "poison",
    "take_last_refusal", "set", "set_network", "network",
    "derive_witness_bundle", "derive_bundle", "derive_bundle_from_body",
    "place_body", "place_body_against",
    "snapshot_for_test", "restore_for_test", "forge_matured_buf_for_test", "tree_leaf_at_for_test",
    "wrap_vk_commit", "wrap_vk_commit_field", "verifier_only_commit_field", "derive_fold_fixed_point",
    "fold_verifier_bytes", "fold_vk_digest", "derive_fold_fixed_point_classed",
    "code", "from_code",
];

#[test]
fn pub_ingress_fn_list_is_complete() {
    let mut unclassified: Vec<String> = Vec::new();
    for file in ["src/prove.rs", "src/vk.rs", "src/screen.rs"] {
        let s = src(file);
        for line in s.lines() {
            let t = line.trim_start();
            let head = t.strip_prefix("pub unsafe fn ").or_else(|| t.strip_prefix("pub fn "));
            if let Some(rest) = head {
                let name: String = rest.chars().take_while(|ch| ch.is_alphanumeric() || *ch == '_').collect();
                if name.is_empty() {
                    continue;
                }
                if !INGRESS.contains(&name.as_str()) && !NOT_INGRESS.contains(&name.as_str()) {
                    unclassified.push(format!("{file}: pub fn {name}"));
                }
            }
        }
    }
    assert!(
        unclassified.is_empty(),
        "unclassified pub fn(s) — classify each as INGRESS (add a panic-safety case or a 'covered by X' pin) \
         or NOT-INGRESS (with a reason) so a new ingress entry cannot ship uncovered:\n  - {}",
        unclassified.join("\n  - ")
    );
}
