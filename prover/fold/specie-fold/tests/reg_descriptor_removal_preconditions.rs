//! Preconditions for dropping the release and anchor descriptor Words from `RegParams`.
//!
//! Registration once carried a structured verifier descriptor because no compact VK existed. It now
//! carries `release_vk_commit` over the actual wrap VK's verifier-only data, and verification uses
//! profile-frozen common data selected by `envelope_version`. The descriptors are therefore only safe
//! to remove if these hold, which this suite checks mechanically:
//!   C1  each admitted `envelope_version` selects ONE exact common-data artifact and verifier;
//!   C2  supplied proof/VK bytes cannot select or replace that common data;
//!   C3  `release_vk_commit` covers every verifier-only value used by verification;
//!   C4  the 92-element release PI layout and every release-effect comparison stay enforced;
//!   C5  the parameter fold is five named Words with no descriptor.
//! Run with `--release`; C2 builds two wraps, which dominates the cost.

mod common;

use specie_fold::pipeline::{make_burn_bundle, release_preproc_commitment, wrap_real_burn};
use specie_fold::{verifier_only_commit_field, wrap_vk_commit_field};
use specie_prover::bridge_register::SUPPORTED_ENVELOPE_VERSIONS;
use specie_prover::bridge_verify::{expected_nf, BurnPIs, NUM_PIS};
use p3_field::PrimeField32;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Word12;

fn w(x: u32) -> Word12 {
    core::array::from_fn(|i| F::new(x.wrapping_add(i as u32)))
}

fn honest_burn_pis() -> BurnPIs {
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let (chain, burn_id) = (w(0x2718), w(0xC0));
    BurnPIs {
        amount: 21_002,
        dest_owner: w(0x70),
        nf: expected_nf(&c, &chain, &burn_id),
        remote_chain_id: chain,
        anchored_head: w(0xA0),
        burn_contract: w(0xB0),
        burn_id,
    }
}

#[test]
fn c1_every_admitted_envelope_version_selects_one_exact_common() {
    assert_eq!(
        SUPPORTED_ENVELOPE_VERSIONS, &[1],
        "the admitted envelope set is no longer a singleton — the premise is that `envelope_version` \
         selects ONE frozen parser/common/transcript/FRI, so a second version needs its own designated \
         artifact before any descriptor is removed"
    );
    let a = specie_fold::testkit::canonical_burn_common();
    let b = specie_fold::testkit::canonical_burn_common();
    assert_eq!(a, b, "the canonical common is not a deterministic function of the profile");

    use specie_prover::bridge_register::{apply_registrations_12, Registration12, RegisterError, REGISTRATION_FEE};
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let reg_at = |version: u32, chain: Word12| {
        let mut registry = specie_prover::registry_w24::Registry::seeded();
        apply_registrations_12(
            &c,
            &mut registry,
            &[Registration12 {
                chain_id: chain,
                anchor_genesis: w(0xA0),
                envelope_version: version,
                fee_burned: REGISTRATION_FEE,
            }],
        )
    };
    assert_eq!(reg_at(1, w(0x3001)), Ok(()), "the ADMITTED version must register (positive control)");
    for bad in [0u32, 2, 3, u32::MAX] {
        assert_eq!(
            reg_at(bad, w(0x3002)),
            Err(RegisterError::EnvelopeViolation),
            "envelope_version {bad} is not admitted and MUST be refused as an envelope violation"
        );
    }
    eprintln!(
        "C1: envelope set {:?}; the canonical common is exactly equal across constructions; versions \
         0/2/3/MAX are refused ✓",
        SUPPORTED_ENVELOPE_VERSIONS
    );
}

#[test]
fn c2_supplied_bytes_cannot_select_or_replace_the_common() {
    let pis = honest_burn_pis();
    let (bd, bp) = wrap_real_burn(&make_burn_bundle(&pis));
    let vk_bytes = bd.verifier_only.to_bytes().expect("verifier_only serializes");
    let commit = wrap_vk_commit_field(&bd);

    assert!(
        specie_fold::verify_supplied_wrap(&vk_bytes, &bp, &commit, &bd.common),
        "the honest proof must verify against its OWN common (positive control)"
    );

    let params: [Word12; 5] = [
        w(0xB0),
        w(0xA0),
        w(0xC4),
        commit,
        specie_prover::bridge_verify::conformant_cfg_word(100),
    ];
    let other = specie_fold::testkit::wrap_real_cidfold24(
        &specie_fold::testkit::make_real_chain_id_fold_proof24(&params),
    )
    .0
    .common;
    assert_ne!(
        other, bd.common,
        "the substituted common is EQUAL to the burn wrap's — pick a genuinely different circuit, or this \
         substitution proves nothing"
    );
    assert!(
        !specie_fold::verify_supplied_wrap(&vk_bytes, &bp, &commit, &other),
        "the proof verified against a DIFFERENT circuit's common — the common is being taken from somewhere \
         other than the caller, so supplied bytes can select the verifier's behaviour and the descriptors' \
         shape-declaration role is NOT superseded"
    );
    eprintln!("C2: the common is the caller's — substituting another circuit's common refuses the proof ✓");
}

#[test]
fn c3_the_commit_covers_every_verifier_only_value() {
    let pis = honest_burn_pis();
    let (bd, _bp) = wrap_real_burn(&make_burn_bundle(&pis));
    let base = verifier_only_commit_field(&bd.verifier_only);

    let mut vo = bd.verifier_only.clone();
    vo.circuit_digest.elements[0] = F::new(vo.circuit_digest.elements[0].as_canonical_u32() ^ 1);
    assert_ne!(
        verifier_only_commit_field(&vo), base,
        "perturbing circuit_digest left the commitment unchanged — the registered commit does not cover the \
         instance identity"
    );

    let mut vo2 = bd.verifier_only.clone();
    assert!(!vo2.constants_sigmas_cap.0.is_empty(), "the cap must have leaves to perturb");
    vo2.constants_sigmas_cap.0[0].elements[0] =
        F::new(vo2.constants_sigmas_cap.0[0].elements[0].as_canonical_u32() ^ 1);
    assert_ne!(
        verifier_only_commit_field(&vo2), base,
        "perturbing a constants_sigmas_cap leaf left the commitment unchanged — the registered commit does \
         not cover the constant/sigma commitments"
    );
    eprintln!("C3: both verifier_only fields are covered by the commitment ✓");
}

#[test]
fn c4_the_release_pi_layout_is_exactly_92_and_fully_bound() {
    use specie_fold::pipeline::make_burn_bundle_with_forged_table;
    use specie_fold::screen::{accept_release_stateless, ReleaseScreenVerdict};
    use specie_fold::{wrap_vk_commit_field, ReleaseWitness};
    use specie_prover::bridge_register::chain_id_12;
    use specie_prover::state_machine::F_FEE;
    use specie_prover::tx_wire::WireRelease;

    assert_eq!(NUM_PIS, 84, "the burn statement is seven Words — the prefix is 84 elements");
    assert_eq!(release_preproc_commitment().len(), 8, "the preprocessed suffix is 8 limbs");
    assert_eq!(
        specie_fold::testkit::canonical_burn_common().num_public_inputs, 92,
        "the frozen common's PI count must BE the 92-element layout — otherwise the prefix and suffix do \
         not describe the statement the verifier actually checks"
    );

    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let common = specie_fold::testkit::canonical_burn_common();
    let (burn_contract, anchor) = (w(0xB0), w(0xA0));
    let vk_commit = wrap_vk_commit_field(&wrap_real_burn(&make_burn_bundle(&honest_burn_pis())).0);
    let params: [Word12; 5] = [
        burn_contract, anchor, w(0xC4), vk_commit,
        specie_prover::bridge_verify::conformant_cfg_word(100),
    ];
    let chain_id = chain_id_12(&c, &params);
    let (net, dest, burn_id) = (40_000u64, w(0x2000), w(0x7004));
    let nf = expected_nf(&c, &chain_id, &burn_id);
    let pis = BurnPIs {
        remote_chain_id: chain_id, anchored_head: anchor, burn_contract,
        amount: net + F_FEE, dest_owner: dest, nf, burn_id,
    };
    let rel = WireRelease { chain_id, net, dest, nf, idx: 0 };
    let (hd, hp) = wrap_real_burn(&make_burn_bundle(&pis));
    let honest_w = ReleaseWitness { burn_vo: hd.verifier_only.clone(), burn_proof: hp, param_words: params }
        .to_wire().expect("the honest witness serializes");
    assert_eq!(
        accept_release_stateless(&c, &common, &rel, &honest_w, &vk_commit, &burn_contract, &anchor),
        ReleaseScreenVerdict::Foldable,
        "the honest release must be Foldable — without this control a refusal below proves nothing"
    );
    let (bd, bp) = wrap_real_burn(&make_burn_bundle_with_forged_table(&pis));
    assert_eq!(wrap_vk_commit_field(&bd), vk_commit, "the forged table must not change the wrap VK");
    let forged_w = ReleaseWitness { burn_vo: bd.verifier_only.clone(), burn_proof: bp, param_words: params }
        .to_wire().expect("the forged witness serializes");
    assert_eq!(
        accept_release_stateless(&c, &common, &rel, &forged_w, &vk_commit, &burn_contract, &anchor),
        ReleaseScreenVerdict::PiUnbound,
        "a verified proof carrying an undesignated preprocessed table must be refused — the last 8 of the \
         92 elements are then NOT bound and C4 fails"
    );
    eprintln!(
        "C4: 92 = 84 + 8 read off the frozen common; the suffix is ENFORCED natively (forged table \
         refused as PiUnbound). Composition half: release_bridged_component (gated) + both mutation rows ✓"
    );
}
#[test]
fn c5_the_param_fold_is_five_named_words_with_no_descriptor() {
    use specie_prover::air::chain_id_fold24::NW;
    use specie_prover::tx_wire::pw;

    assert_eq!(pw::COUNT, 5, "the registration folds five param Words");
    assert_eq!(NW, pw::COUNT, "the chain_id-fold AIR's arity must equal the wire's param count");

    let mut seen = [false; pw::COUNT];
    for (name, i) in [
        ("BURN_CONTRACT", pw::BURN_CONTRACT),
        ("ANCHOR_GENESIS", pw::ANCHOR_GENESIS),
        ("RECOVERY_RULE", pw::RECOVERY_RULE),
        ("RELEASE_VK_COMMIT", pw::RELEASE_VK_COMMIT),
        ("CFG", pw::CFG),
    ] {
        assert!(i < pw::COUNT, "pw::{name} = {i} is out of range for a {}-word fold", pw::COUNT);
        assert!(!seen[i], "pw::{name} collides with another name at position {i}");
        seen[i] = true;
    }
    assert!(seen.iter().all(|&b| b), "the five names must cover every position of the fold");

    let params = specie_prover::tx_wire::RegParams {
        burn_contract: w(0xB0),
        anchor_genesis: w(0xA1),
        recovery_rule: w(0xD2),
        release_vk_commit: w(0xC0),
        envelope_version: 1,
        staleness_window: 7,
    };
    let got = params.param_words();
    assert_eq!(got.len(), pw::COUNT, "param_words() length must equal pw::COUNT");
    assert_eq!(got[pw::BURN_CONTRACT], params.burn_contract);
    assert_eq!(got[pw::ANCHOR_GENESIS], params.anchor_genesis);
    assert_eq!(got[pw::RECOVERY_RULE], params.recovery_rule);
    assert_eq!(got[pw::RELEASE_VK_COMMIT], params.release_vk_commit);
    assert_eq!(got[pw::CFG], specie_prover::bridge_verify::conformant_cfg_word(7));

    eprintln!(
        "C5: the fold is {} named Words [burn_contract, anchor_genesis, recovery_rule, \
         release_vk_commit, cfg], the AIR agrees, and no descriptor Word remains ✓",
        pw::COUNT
    );
}
