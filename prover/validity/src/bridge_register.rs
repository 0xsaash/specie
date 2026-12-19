//! Spend-layer registration (def:register, rule:bridgeregister): the self-certifying `chain_id`
//! derivation for `BRIDGE_REGISTER` (txVersion 3, op-type 5).
//!
//! A chain's identity is the domain-separated Merkle-Damgard fold of its five parameter Words
//! (burn_contract, anchor_genesis, recovery_rule, release_vk_commit, config), seeded with
//! [DOM_CHAIN_ID, 0^11]. The config Word carries `envelope_version`, which selects one frozen
//! verifier profile; the chain's actual verifier is bound by `release_vk_commit`. Registration's
//! envelope conformance (rule:bridgeregister.2) is therefore the version check alone.
//! This module also applies registrations to the registry atomically and emits the KAT vectors.

use p3_field::AbstractField;

use crate::poseidon2::F;

pub const DOM_CHAIN_ID: u32 = 0x4348_4944;

// spec: rule:bridgeregister
/// Minimum fee a registration transaction must burn.
pub const REGISTRATION_FEE: u64 = 210_000;

// spec: def:envelope, rule:bridgeregister
/// Proof-envelope versions this consensus release admits; each names one frozen verifier profile.
pub const SUPPORTED_ENVELOPE_VERSIONS: &[u32] = &[1];



// spec: def:registry
fn seed_word_12() -> crate::poseidon2_w24::Word12 {
    let mut w = crate::poseidon2_w24::ZERO12;
    w[0] = F::from_canonical_u32(DOM_CHAIN_ID);
    w
}

// spec: def:registry
/// Width-24 chain_id: Merkle-Damgard fold of the parameter Words from the DOM_CHAIN_ID seed.
pub fn chain_id_12(
    c: &crate::poseidon2_w24::Consts24,
    param_words: &[crate::poseidon2_w24::Word12],
) -> crate::poseidon2_w24::Word12 {
    let mut acc = seed_word_12();
    for w in param_words {
        acc = crate::poseidon2_w24::hash_two_n12(c, &acc, w);
    }
    acc
}



#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegisterError {
    // spec: rule:bridgeregister
    EnvelopeViolation,
    // spec: rule:bridgeregister
    Duplicate,
    FeeInsufficient,
}








use crate::poseidon2_w24::{Consts24, Word12, ZERO12};

/// KAT hex display of a 12-limb Word: per-limb big-endian u32.
pub use crate::poseidon2_w24::hexw as hexw_12;

/// Builds sample parameter Words from small integers placed in limb 0.
pub fn param_words_of_12(xs: &[u32]) -> Vec<Word12> {
    xs.iter()
        .map(|&x| {
            let mut w = ZERO12;
            w[0] = F::from_canonical_u32(x);
            w
        })
        .collect()
}

/// Emits the chain_id derivation KAT, derived from the production parameter encoding.
pub fn chain_id_kat_json_12(c: &Consts24) -> String {
    let sample_word = |x: u32| -> Word12 {
        let mut w = ZERO12;
        w[0] = F::from_canonical_u32(x);
        w
    };
    let sample = crate::tx_wire::RegParams {
        burn_contract: sample_word(0x03),
        anchor_genesis: sample_word(0x04),
        recovery_rule: sample_word(0x05),
        release_vk_commit: sample_word(0x06),
        envelope_version: 1,
        staleness_window: 0,
    };
    let pw = sample.param_words();
    let cid = chain_id_12(c, &pw);
    let pw_json: Vec<String> = pw.iter().map(|w| format!("\"{}\"", hexw_12(w))).collect();
    format!(
        "{{  \"dom_chain_id\": \"0x43484944\", \"param_words\": [{pw}], \"chain_id\": \"{cid}\" }}",
        pw = pw_json.join(","),
        cid = hexw_12(&cid),
    )
}

// spec: rule:bridgeregister
/// A width-24 registration: chain_id, anchor_genesis, envelope_version and the fee burned.
#[derive(Clone, Copy, Debug)]
pub struct Registration12 {
    pub chain_id: Word12,
    pub anchor_genesis: Word12,
    pub envelope_version: u32,
    pub fee_burned: u64,
}

/// Applies registrations with reject order envelope, duplicate, fee; any reject reverts all.
pub fn apply_registrations_12(
    _c: &Consts24,
    registry: &mut crate::registry_w24::Registry,
    regs: &[Registration12],
) -> Result<(), RegisterError> {
    // Checkpoint before the loop: a failure on any entry reverts the whole block's registrations.
    let cp = registry.checkpoint();
    let result = (|| {
        for r in regs {
            // spec: rule:bridgeregister
            if !SUPPORTED_ENVELOPE_VERSIONS.contains(&r.envelope_version) {
                return Err(RegisterError::EnvelopeViolation);
            }
            if registry.contains(&r.chain_id) {
                return Err(RegisterError::Duplicate);
            }
            if r.fee_burned < REGISTRATION_FEE {
                return Err(RegisterError::FeeInsufficient);
            }
            registry
                .register(&r.chain_id, &r.anchor_genesis)
                .map_err(|_| RegisterError::Duplicate)?;
        }
        Ok(())
    })();
    if result.is_err() {
        registry.revert_to(cp);
    }
    result
}

fn kreg_12(chain_id: Word12, anchor_genesis: Word12, envelope_version: u32, fee_burned: u64) -> Registration12 {
    Registration12 { chain_id, anchor_genesis, envelope_version, fee_burned }
}

/// Emits registration_kats.json at the 372-bit digest, including atomic reject cases.
pub fn kat_json_12(c: &Consts24, spec_version: &str) -> String {
    use crate::registry_w24::Registry;
    let ag = |x: u32| { let mut w = ZERO12; w[0] = F::from_canonical_u32(x); w };

    let mut registry = Registry::seeded();
    let cid_pre = chain_id_12(c, &param_words_of_12(&[0xA0, 0xA1]));
    apply_registrations_12(c, &mut registry, &[kreg_12(cid_pre, ag(0xA9), 1, REGISTRATION_FEE)]).unwrap();
    let pre_root = hexw_12(&registry.root(c));

    let cid1 = chain_id_12(c, &param_words_of_12(&[0xB0, 0xB1]));
    let cid2 = chain_id_12(c, &param_words_of_12(&[0xC0, 0xC1]));
    let block = [kreg_12(cid1, ag(0xB9), 1, REGISTRATION_FEE), kreg_12(cid2, ag(0xC9), 1, REGISTRATION_FEE)];
    apply_registrations_12(c, &mut registry, &block).unwrap();
    let post_root = hexw_12(&registry.root(c));
    let r_post = registry.root(c);

    let cid3 = chain_id_12(c, &param_words_of_12(&[0xD0, 0xD1]));
    let cid4 = chain_id_12(c, &param_words_of_12(&[0xE0, 0xE1]));
    let cid6 = chain_id_12(c, &param_words_of_12(&[0x60, 0x61]));
    let cases: [(&str, Registration12, &str); 4] = [
        ("duplicate", kreg_12(cid1, ag(0xB9), 1, REGISTRATION_FEE), "Duplicate"),
        ("envelope_version_above_admitted", kreg_12(cid3, ag(0xD9), 2, REGISTRATION_FEE), "EnvelopeViolation"),
        ("envelope_version_zero", kreg_12(cid6, ag(0xA1), 0, REGISTRATION_FEE), "EnvelopeViolation"),
        ("fee_insufficient", kreg_12(cid4, ag(0xE9), 1, REGISTRATION_FEE - 1), "FeeInsufficient"),
    ];
    let reject_json: Vec<String> = cases
        .iter()
        .map(|(name, r, expect)| {
            let mut clone = registry.clone();
            let err = apply_registrations_12(c, &mut clone, std::slice::from_ref(r));
            let unchanged = clone.root(c) == r_post;
            assert!(err.is_err() && unchanged, "reject case {name} must Err atomically");
            format!(
                "    {{ \"name\": \"{name}\", \"chain_id\": \"{cid}\", \"anchor_genesis\": \"{ag}\", \"envelope_version\": {ev}, \"fee_burned\": {fee}, \"expect\": \"{expect}\", \"root_unchanged\": {uc} }}",
                cid = hexw_12(&r.chain_id), ag = hexw_12(&r.anchor_genesis), ev = r.envelope_version, fee = r.fee_burned, uc = unchanged,
            )
        })
        .collect();

    let reg_json = |r: &Registration12| format!(
        "    {{ \"chain_id\": \"{}\", \"anchor_genesis\": \"{}\", \"envelope_version\": {}, \"fee_burned\": {} }}",
        hexw_12(&r.chain_id), hexw_12(&r.anchor_genesis), r.envelope_version, r.fee_burned,
    );
    let sev: Vec<String> = SUPPORTED_ENVELOPE_VERSIONS.iter().map(|v| v.to_string()).collect();

    format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"digest_width\": 24,\n  \"registration_fee\": {fee},\n  \"supported_envelope_versions\": [{sev}],\n  \"envelope_conformance\": {{ \"release_trace_width\": {rw}, \"release_num_pis\": {rn}, \"min_log_blowup\": {mlb}, \"min_num_queries\": {mnq}, \"min_pow_bits\": {mpb} }},\n  \"pre_registration\": {{ \"chain_id\": \"{cidp}\", \"anchor_genesis\": \"{agp}\" }},\n  \"pre_root\": \"{prer}\",\n  \"block\": [\n{block}\n  ],\n  \"post_root\": \"{postr}\",\n  \"rejects\": [\n{rej}\n  ]\n}}\n",
        spec = spec_version,
        fee = REGISTRATION_FEE,
        sev = sev.join(","),
        rw = crate::bridge_verify::BATCH_WIDTH as u32,
        rn = crate::bridge_verify::BATCH_WRAP_NUM_PIS as u32,
        mlb = crate::config::PROD_LOG_BLOWUP as u32,
        mnq = crate::config::PROD_NUM_QUERIES as u32,
        mpb = crate::config::PROD_POW_BITS as u32,
        cidp = hexw_12(&cid_pre), agp = hexw_12(&ag(0xA9)),
        prer = pre_root,
        block = block.iter().map(reg_json).collect::<Vec<_>>().join(",\n"),
        postr = post_root,
        rej = reject_json.join(",\n"),
    )
}

#[cfg(test)]
mod tests {
    use super::*;


    #[test]
    fn w24_registration_admits_the_launch_profile_and_rejects_atomically() {
        use crate::registry_w24::Registry;
        let ev = crate::bridge_verify::ENVELOPE_VERSION_V1;
        let c = Consts24::frozen();
        let mut reg = Registry::seeded();
        let cid = chain_id_12(&c, &param_words_of_12(&[0x11, 0x22]));
        let ag = |x: u32| { let mut w = ZERO12; w[0] = F::from_canonical_u32(x); w };

        let good = kreg_12(cid, ag(0x99), ev, REGISTRATION_FEE);
        assert!(apply_registrations_12(&c, &mut reg, &[good]).is_ok());
        let root_after = reg.root(&c);

        let cid_b = chain_id_12(&c, &param_words_of_12(&[0x33, 0x44]));
        for (tag, v) in [(0x9A, ev + 1), (0x9B, ev - 1)] {
            let r = kreg_12(cid_b, ag(tag), v, REGISTRATION_FEE);
            assert_eq!(
                apply_registrations_12(&c, &mut reg, &[r]),
                Err(RegisterError::EnvelopeViolation),
                "envelope_version {v} is outside {SUPPORTED_ENVELOPE_VERSIONS:?} and must be refused"
            );
        }

        let short_fee = kreg_12(cid_b, ag(0x9C), ev, REGISTRATION_FEE - 1);
        assert_eq!(apply_registrations_12(&c, &mut reg, &[short_fee]), Err(RegisterError::FeeInsufficient));

        let dup = kreg_12(cid, ag(0x9D), ev, REGISTRATION_FEE);
        assert_eq!(apply_registrations_12(&c, &mut reg, &[dup]), Err(RegisterError::Duplicate));

        let cid_f1 = chain_id_12(&c, &param_words_of_12(&[0x55, 0x66]));
        let cid_f2 = chain_id_12(&c, &param_words_of_12(&[0x77, 0x88]));
        let block = [
            kreg_12(cid_f1, ag(0x9E), ev, REGISTRATION_FEE),
            kreg_12(cid_f2, ag(0x9F), ev + 1, REGISTRATION_FEE),
        ];
        assert_eq!(apply_registrations_12(&c, &mut reg, &block), Err(RegisterError::EnvelopeViolation));
        assert!(!reg.contains(&cid_f1), "the first entry's insert must be REVERTED with the block");

        assert_eq!(reg.root(&c), root_after, "every reject left registryRoot untouched (atomic)");
    }
}
