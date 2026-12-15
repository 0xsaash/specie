//! Exports production's registration eligibility decision for the Lean comparison.
//!
//! Writes `formal/kat/envelope_vectors.json`: the `apply_registrations_12` verdict on a conformant
//! registration and on one targeted malformation per conjunct of the rule. The Lean
//! `Specie.Block.BridgeEnvelope.EnvelopeOk` must agree case by case.
//!
//! Registration admits a chain when its `envelope_version` is in `SUPPORTED_ENVELOPE_VERSIONS`,
//! its `chain_id` is new, and it burns the full `REGISTRATION_FEE`. Versions are probed on both
//! sides of the admitted set so a one-way comparison cannot pass. Each case uses a fresh registry
//! so a `Duplicate` verdict cannot be mistaken for an `EnvelopeViolation`.

use specie_prover::bridge_register::{
    apply_registrations_12, RegisterError, Registration12, REGISTRATION_FEE, SUPPORTED_ENVELOPE_VERSIONS,
};
use specie_prover::bridge_verify::ENVELOPE_VERSION_V1;
use specie_prover::poseidon2_w24::{hexw, Consts24, Word12, ZERO12};
use specie_prover::registry_w24::Registry;

use p3_field::AbstractField;

type F = specie_prover::poseidon2::F;

fn wq(w: &Word12) -> String {
    format!("\"{}\"", hexw(w))
}

fn reg_with(chain_tag: u32, envelope_version: u32, fee: u64) -> Registration12 {
    let mut chain_id = ZERO12;
    chain_id[0] = F::from_canonical_u32(0x5000 + chain_tag);
    let mut anchor_genesis = ZERO12;
    anchor_genesis[0] = F::from_canonical_u32(0x6000 + chain_tag);
    Registration12 { chain_id, anchor_genesis, envelope_version, fee_burned: fee }
}

#[test]
fn export_envelope_vectors_for_the_lean_comparison() {
    let c = Consts24::frozen();

    assert_eq!(
        SUPPORTED_ENVELOPE_VERSIONS,
        &[ENVELOPE_VERSION_V1],
        "this export's version cases are built around a single admitted profile; widening the set must \
         widen them (the pair of negatives below brackets the admitted set, so it would otherwise silently \
         start probing an admitted version)"
    );

    let mut cases: Vec<String> = Vec::new();
    let mut run = |name: &str, r: Registration12| {
        let mut reg = Registry::seeded();
        let v = apply_registrations_12(&c, &mut reg, &[r]);
        let verdict = match v {
            Ok(()) => "Ok".to_string(),
            Err(e) => format!("{e:?}"),
        };
        cases.push(format!(
            "{{\"case\":\"{name}\",\"verdict\":\"{verdict}\",\"chain_id\":{},\"anchor_genesis\":{},\
              \"envelope_version\":{},\"fee_burned\":{}}}",
            wq(&r.chain_id),
            wq(&r.anchor_genesis),
            r.envelope_version,
            r.fee_burned
        ));
        v
    };

    assert_eq!(
        run("conformant", reg_with(1, ENVELOPE_VERSION_V1, REGISTRATION_FEE)),
        Ok(()),
        "the launch profile with the full fee must be accepted"
    );

    for (tag, v, why) in [
        (2u32, ENVELOPE_VERSION_V1 + 1, "above the admitted set"),
        (3, ENVELOPE_VERSION_V1 - 1, "below the admitted set (no profile is frozen at 0)"),
    ] {
        let name = format!("envelope_version {v} — {why}");
        let e = run(&name, reg_with(tag, v, REGISTRATION_FEE));
        assert_eq!(e, Err(RegisterError::EnvelopeViolation), "{name} must be an EnvelopeViolation");
    }

    let aliased = ENVELOPE_VERSION_V1 + 0x7f00_0001;
    let e = run("envelope_version aliasing the admitted one mod p", reg_with(4, aliased, REGISTRATION_FEE));
    assert_eq!(
        e,
        Err(RegisterError::EnvelopeViolation),
        "an aliased version must be refused as an integer, not accepted via its field reduction"
    );

    let e = run("fee one below REGISTRATION_FEE", reg_with(5, ENVELOPE_VERSION_V1, REGISTRATION_FEE - 1));
    assert_eq!(e, Err(RegisterError::FeeInsufficient), "a short fee is FeeInsufficient, not EnvelopeViolation");

    let dup = reg_with(1, ENVELOPE_VERSION_V1, REGISTRATION_FEE);
    let mut reg = Registry::seeded();
    let e = apply_registrations_12(&c, &mut reg, &[dup, dup]);
    assert_eq!(e, Err(RegisterError::Duplicate), "a chain_id repeated within one block is a Duplicate");
    cases.push(format!(
        "{{\"case\":\"duplicate within one block\",\"verdict\":\"Duplicate\",\"chain_id\":{},\
          \"anchor_genesis\":{},\"envelope_version\":{},\"fee_burned\":{}}}",
        wq(&dup.chain_id), wq(&dup.anchor_genesis), dup.envelope_version, dup.fee_burned
    ));

    let sev: Vec<String> = SUPPORTED_ENVELOPE_VERSIONS.iter().map(|v| v.to_string()).collect();
    let out = format!(
        "{{\n\"consts\": {{\"REGISTRATION_FEE\":{},\"SUPPORTED_ENVELOPE_VERSIONS\":[{}]}},\n\
         \"cases\": [{}]\n}}\n",
        REGISTRATION_FEE,
        sev.join(","),
        cases.join(",")
    );
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/envelope_vectors.json");
    std::fs::write(path, &out).expect("write envelope_vectors.json");
    eprintln!("wrote {path} ({} bytes, {} cases)", out.len(), cases.len());
}
