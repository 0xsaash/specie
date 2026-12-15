//! Canonical aggregate encoding: the wire object for an aggregate proof.
//! A versioned envelope, MAGIC | VERSION | plonky2 proof bytes, with a hard size cap enforced at
//! decode as a consensus denial-of-service bound. No circuit semantics live here; the body is
//! exactly ProofWithPublicInputs::to_bytes().

use p3_koala_bear::KoalaBear;
use plonky2::plonk::circuit_data::CommonCircuitData;
use plonky2::plonk::proof::ProofWithPublicInputs;

use crate::*;

/// Wire magic for an aggregate: the ASCII bytes SAGG.
pub const AGG_MAGIC: [u8; 4] = *b"SAGG";
/// Encoding version; any envelope or proof serialization change bumps it.
pub const AGG_VERSION: u8 = 1;
/// Hard cap on an encoded aggregate; larger input is refused before parsing.
pub const MAX_AGG_SIZE: usize = 524_288;

/// Envelope length: magic plus version byte.
pub const AGG_HEADER_LEN: usize = 5;

/// Reasons an aggregate fails to decode.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AggDecodeError {
    BadMagic,
    BadVersion,
    BadProofBytes,
    TooLarge,
}

/// Encodes an aggregate as magic, version and proof bytes.
pub fn encode_aggregate(proof: &ProofWithPublicInputs<KoalaBear, C, D, NHO>) -> Vec<u8> {
    let body = proof.to_bytes();
    let mut out = Vec::with_capacity(AGG_HEADER_LEN + body.len());
    out.extend_from_slice(&AGG_MAGIC);
    out.push(AGG_VERSION);
    out.extend_from_slice(&body);
    out
}

/// Decodes an aggregate: size cap, magic, version, then proof body, against the fold common data.
pub fn decode_aggregate(
    bytes: &[u8],
    common: &CommonCircuitData<KoalaBear, D, NHO>,
) -> Result<ProofWithPublicInputs<KoalaBear, C, D, NHO>, AggDecodeError> {
    if bytes.len() > MAX_AGG_SIZE {
        return Err(AggDecodeError::TooLarge);
    }
    if bytes.len() < AGG_HEADER_LEN || bytes[0..4] != AGG_MAGIC {
        return Err(AggDecodeError::BadMagic);
    }
    if bytes[AGG_HEADER_LEN - 1] != AGG_VERSION {
        return Err(AggDecodeError::BadVersion);
    }
    decode_proof_canonical(&bytes[AGG_HEADER_LEN..], common).ok_or(AggDecodeError::BadProofBytes)
}

/// Parses proof bytes and accepts them only in canonical form: re-encoding the parsed proof must
/// give back the input exactly. The plonky2 reader ignores trailing bytes and reduces field limbs
/// at or above p, so without this check many byte strings parse to the same proof. A panic in the
/// reader is a parse failure.
pub fn decode_proof_canonical(
    bytes: &[u8],
    common: &CommonCircuitData<KoalaBear, D, NHO>,
) -> Option<ProofWithPublicInputs<KoalaBear, C, D, NHO>> {
    let proof = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        ProofWithPublicInputs::<KoalaBear, C, D, NHO>::from_bytes(bytes.to_vec(), common).ok()
    }))
    .ok()
    .flatten()?;
    (proof.to_bytes() == bytes).then_some(proof)
}

#[cfg(test)]
mod tests {
    use super::MAX_AGG_SIZE;

    #[test]
    fn max_agg_size_matches_the_exported_consensus_constant() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../conformance/consensus_constants.json");
        let txt = std::fs::read_to_string(path).expect("conformance/consensus_constants.json is readable");
        let js: serde_json::Value = serde_json::from_str(&txt).expect("consensus_constants.json parses");
        let exported = js["aggregate_consensus"]["max_agg_size"]
            .as_u64()
            .expect("aggregate_consensus.max_agg_size is present and numeric");
        assert_eq!(
            exported, MAX_AGG_SIZE as u64,
            "MAX_AGG_SIZE ({MAX_AGG_SIZE}) != exported aggregate_consensus.max_agg_size ({exported}). \
             The cap is hand-typed in gen_conformance.rs (crate-cycle boundary); update it and regenerate \
             the conformance export, or revert the constant."
        );
    }
}

/// A real proof from the regtest aggregate KAT and the edits used by the canonical-form tests.
#[cfg(test)]
pub(crate) mod canonical_fixture {
    use p3_field::PrimeField32;
    use p3_koala_bear::KoalaBear;
    use plonky2::plonk::circuit_data::VerifierCircuitData;

    use crate::gate_serializer::SpecieGateSerializer;
    use crate::*;

    mod kat {
        include!(concat!(env!("OUT_DIR"), "/aggregate_kat_fixture.rs"));
    }

    /// The KAT verifier data and the full SAGG envelope.
    pub(crate) fn kat() -> (VerifierCircuitData<KoalaBear, C, D, NHO>, Vec<u8>) {
        let vk = VerifierCircuitData::<KoalaBear, C, D, NHO>::from_bytes(kat::regtest::VK.to_vec(), &SpecieGateSerializer)
            .expect("regtest KAT VK parses");
        (vk, kat::regtest::AGG.to_vec())
    }

    /// Replaces the 4-byte field limb at `at` (value v < p) with v + p, the same value non-canonically.
    pub(crate) fn add_p_at(bytes: &[u8], at: usize) -> Vec<u8> {
        let p = KoalaBear::ORDER_U32;
        let v = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
        assert!(v < p, "limb at {at} must be canonical in the fixture");
        let mut out = bytes.to_vec();
        out[at..at + 4].copy_from_slice(&(v + p).to_le_bytes());
        out
    }
}

#[cfg(test)]
mod canonical_tests {
    use super::canonical_fixture::{add_p_at, kat};
    use super::*;

    #[test]
    fn decode_aggregate_accepts_the_exact_kat_bytes() {
        let (vk, agg) = kat();
        let proof = decode_aggregate(&agg, &vk.common).expect("exact KAT bytes decode");
        assert_eq!(encode_aggregate(&proof), agg);
        assert!(vk.verify(proof).is_ok(), "KAT aggregate verifies");
    }

    #[test]
    fn decode_aggregate_refuses_a_trailing_byte() {
        let (vk, mut agg) = kat();
        agg.push(0);
        assert_eq!(decode_aggregate(&agg, &vk.common), Err(AggDecodeError::BadProofBytes));
    }

    #[test]
    fn decode_aggregate_refuses_one_byte_short() {
        let (vk, agg) = kat();
        assert_eq!(decode_aggregate(&agg[..agg.len() - 1], &vk.common), Err(AggDecodeError::BadProofBytes));
    }

    #[test]
    fn decode_aggregate_refuses_v_plus_p_in_a_cap_limb() {
        let (vk, agg) = kat();
        let proof = decode_aggregate(&agg, &vk.common).expect("exact KAT bytes decode");
        // First limb of the wires cap: the plain reader maps v + p back to v, so it is the same proof.
        let aliased = add_p_at(&agg, AGG_HEADER_LEN);
        let raw = ProofWithPublicInputs::<KoalaBear, C, D, NHO>::from_bytes(aliased[AGG_HEADER_LEN..].to_vec(), &vk.common)
            .expect("plain reader accepts the aliased limb");
        assert_eq!(raw, proof, "aliased limb parses to the same proof");
        assert_eq!(decode_aggregate(&aliased, &vk.common), Err(AggDecodeError::BadProofBytes));
    }

    #[test]
    fn decode_aggregate_refuses_v_plus_p_in_a_public_input() {
        let (vk, agg) = kat();
        let aliased = add_p_at(&agg, agg.len() - 4);
        assert_eq!(decode_aggregate(&aliased, &vk.common), Err(AggDecodeError::BadProofBytes));
    }
}
