//! Verifier-key pinning and bridge-release verification for the fold and wrap circuits.
//! The fold circuit's verifier key is a consensus constant: its derivation is deterministic, it is
//! serialized with the fork's gate serializer, and its digest is pinned in
//! conformance/mainnet/fold_vk.json (the aggregate-proof rule anchor), so any AIR change forces a
//! visible constant bump.
//! The cyclic common-data convergence loop lives here; the classed variant produces the deployed key.
//! The file also holds the bounded verification of a chain-supplied wrap proof and VK, and the
//! gate that applies a verified bridge release to the state.

use p3_koala_bear::KoalaBear;
use plonky2::plonk::circuit_data::{CircuitData, CommonCircuitData, VerifierCircuitData, VerifierOnlyCircuitData};
use crate::gate_serializer::SpecieGateSerializer;
use sha2::{Digest, Sha256};

use crate::*;

/// Byte-hash (sha256) commitment to a wrap circuit's verifier data; kept for registration blob checks.
pub fn wrap_vk_commit(data: &CircuitData<KoalaBear, C, D, NHO>) -> [u8; 32] {
    fold_vk_digest(data)
}

/// Domain selector (ASCII "VKCM") seeding the field-native VK commitment.
pub const DOM_VK_COMMIT: u32 = 0x564B_434D;

/// Field-native Poseidon2 commitment (Word12) to a wrap circuit's verifier-only data.
pub fn wrap_vk_commit_field(data: &CircuitData<KoalaBear, C, D, NHO>) -> specie_prover::poseidon2_w24::Word12 {
    verifier_only_commit_field(&data.verifier_only)
}

/// Same commitment computed from a bare verifier-only value, as the release gate has it.
pub fn verifier_only_commit_field(vo: &VerifierOnlyCircuitData<C, D, NHO>) -> specie_prover::poseidon2_w24::Word12 {
    use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, F, N2, ZERO12};
    let c = Consts24::frozen();
    let mut flat: Vec<F> = Vec::with_capacity((vo.constants_sigmas_cap.0.len() + 1) * NHO);
    for leaf in &vo.constants_sigmas_cap.0 {
        flat.extend_from_slice(&leaf.elements);
    }
    flat.extend_from_slice(&vo.circuit_digest.elements);
    let mut acc: Word12 = ZERO12;
    acc[0] = F::new(DOM_VK_COMMIT);
    acc[1] = F::new(vo.constants_sigmas_cap.0.len() as u32);
    for chunk in flat.chunks(N2) {
        let mut w: Word12 = ZERO12;
        w[..chunk.len()].copy_from_slice(chunk);
        acc = hash_two_n12(&c, &acc, &w);
    }
    acc
}

/// Parses verifier-only bytes and accepts them only in canonical form: re-encoding the parsed value
/// must give back the input exactly. The plonky2 reader ignores trailing bytes and reduces hash limbs
/// mod p, so without this check many byte strings parse to the same VK. A panic in the reader is a
/// parse failure.
pub fn decode_verifier_only_canonical(bytes: &[u8]) -> Option<VerifierOnlyCircuitData<C, D, NHO>> {
    let vo = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        VerifierOnlyCircuitData::<C, D, NHO>::from_bytes(bytes.to_vec()).ok()
    }))
    .ok()
    .flatten()?;
    (vo.to_bytes().ok()? == bytes).then_some(vo)
}

/// Verifies a chain-supplied wrap proof against its registered VK commitment and the canonical common.
pub fn verify_supplied_wrap(
    vk_bytes: &[u8],
    proof: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    vk_commit: &specie_prover::poseidon2_w24::Word12,
    canonical_common: &CommonCircuitData<KoalaBear, D, NHO>,
) -> bool {
    if vk_bytes.len() > MAX_WRAP_VK_BYTES || vk_bytes.len() < 8 {
        return false;
    }
    let claimed_h = u64::from_le_bytes(vk_bytes[0..8].try_into().unwrap()) as usize;
    if claimed_h != canonical_common.config.fri_config.cap_height {
        return false;
    }
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        // Only the canonical encoding is accepted, so the commit below covers exactly these bytes.
        let Some(verifier_only) = decode_verifier_only_canonical(vk_bytes) else {
            return false;
        };
        if &verifier_only_commit_field(&verifier_only) != vk_commit {
            return false;
        }
        let vd = VerifierCircuitData::<KoalaBear, C, D, NHO> { verifier_only, common: canonical_common.clone() };
        vd.verify(proof.clone()).is_ok()
    }))
    .unwrap_or(false)
}

/// Relay-only check that a proof validates against its own carried VK; never an accept check.
pub fn verify_against_witnessed_wrap(
    vk_bytes: &[u8],
    proof: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    canonical_common: &CommonCircuitData<KoalaBear, D, NHO>,
) -> bool {
    if vk_bytes.len() > MAX_WRAP_VK_BYTES || vk_bytes.len() < 8 {
        return false;
    }
    let claimed_h = u64::from_le_bytes(vk_bytes[0..8].try_into().unwrap()) as usize;
    if claimed_h != canonical_common.config.fri_config.cap_height {
        return false;
    }
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let Some(verifier_only) = decode_verifier_only_canonical(vk_bytes) else {
            return false;
        };
        let vd = VerifierCircuitData::<KoalaBear, C, D, NHO> { verifier_only, common: canonical_common.clone() };
        vd.verify(proof.clone()).is_ok()
    }))
    .unwrap_or(false)
}

/// Panic-contained proof verification against an already parsed verifier-only value.
pub fn verify_proof_against_vo(
    burn_vo: &VerifierOnlyCircuitData<C, D, NHO>,
    proof: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    canonical_common: &CommonCircuitData<KoalaBear, D, NHO>,
) -> bool {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let vd = VerifierCircuitData::<KoalaBear, C, D, NHO> {
            verifier_only: burn_vo.clone(),
            common: canonical_common.clone(),
        };
        vd.verify(proof.clone()).is_ok()
    }))
    .unwrap_or(false)
}

/// Maximum byte length of a chain-supplied wrap VK (256 KiB).
pub const MAX_WRAP_VK_BYTES: usize = 1 << 18;

/// Maximum byte length of a chain-supplied wrap proof (512 KiB), separate from the VK cap.
pub const MAX_WRAP_PROOF_BYTES: usize = 1 << 19;

/// Parses a wrap proof against the trusted canonical common; None if malformed, non-canonical or
/// oversized.
pub fn deserialize_wrap_proof(
    bytes: &[u8],
    canonical_common: &CommonCircuitData<KoalaBear, D, NHO>,
) -> Option<plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>> {
    if bytes.len() > MAX_WRAP_PROOF_BYTES {
        return None;
    }
    crate::encoding::decode_proof_canonical(bytes, canonical_common)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WrapReleaseError {
    BadProofOrVk,
    PiUnbound,
    BelowFee,
    Apply,
    Unregistered,
    AmountRange,
    AmountLimitExceeded,
}

pub struct WrapRelease<'a> {
    pub chain_id: &'a specie_prover::poseidon2_w24::Word12,
    pub amount: u64,
    pub dest: &'a specie_prover::poseidon2_w24::Word12,
    pub nf: &'a specie_prover::poseidon2_w24::Word12,
    pub vk_bytes: &'a [u8],
    pub proof: &'a plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
}

/// Verifies one 57-PI batch release proof against the registered VK, common data and statement.
#[allow(clippy::too_many_arguments)]
pub fn verify_batch_burn_wrap(
    c: &specie_prover::poseidon2_w24::Consts24,
    canonical_common: &CommonCircuitData<KoalaBear, D, NHO>,
    reg_vk_commit: &specie_prover::poseidon2_w24::Word12,
    reg_burn_contract: &specie_prover::poseidon2_w24::Word12,
    anchor_state: &specie_prover::poseidon2_w24::Word12,
    chain_id: &specie_prover::poseidon2_w24::Word12,
    items: &[specie_prover::bridge_verify::BurnItem],
    domain: [u32; 4],
    vk_bytes: &[u8],
    proof: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) -> Result<(), WrapReleaseError> {
    use p3_field::PrimeField32;
    use specie_prover::bridge_verify::{
        batch_statement_digest, BATCH_NUM_PIS, BATCH_PI_ANCHOR, BATCH_PI_BURN, BATCH_PI_CHAIN,
        BATCH_PI_COUNT, BATCH_PI_DIGEST, BATCH_WRAP_NUM_PIS,
    };
    if items.is_empty() || items.len() > specie_prover::registry_w24::MAX_BRIDGE_PROOFS as usize {
        return Err(WrapReleaseError::PiUnbound);
    }
    for it in items {
        if it.gross_amount > u32::MAX as u64 {
            return Err(WrapReleaseError::AmountRange);
        }
        if it.gross_amount > specie_prover::state_machine::MAX_RELEASE_AMOUNT {
            return Err(WrapReleaseError::AmountLimitExceeded);
        }
    }
    if !verify_supplied_wrap(vk_bytes, proof, reg_vk_commit, canonical_common) {
        return Err(WrapReleaseError::BadProofOrVk);
    }
    let pis = &proof.public_inputs;
    if pis.len() != BATCH_WRAP_NUM_PIS {
        return Err(WrapReleaseError::PiUnbound);
    }
    let d_release = crate::pipeline::batch_release_preproc_commitment();
    let suffix_ok = d_release
        .iter()
        .enumerate()
        .all(|(k, &limb)| pis[BATCH_NUM_PIS + k].as_canonical_u32() == limb.as_canonical_u32());
    let eq = |off: usize, want: &specie_prover::poseidon2_w24::Word12| -> bool {
        (0..12).all(|i| pis[off + i].as_canonical_u32() == want[i].as_canonical_u32())
    };
    let want_digest = batch_statement_digest(c, items, domain);
    if !(suffix_ok
        && eq(BATCH_PI_CHAIN, chain_id)
        && eq(BATCH_PI_ANCHOR, anchor_state)
        && eq(BATCH_PI_BURN, reg_burn_contract)
        && eq(BATCH_PI_DIGEST, &want_digest)
        && pis[BATCH_PI_COUNT].as_canonical_u32() == items.len() as u32)
    {
        return Err(WrapReleaseError::PiUnbound);
    }
    Ok(())
}

/// Verifies a wrap release, binds its public inputs, then applies it; rejects before any mutation.
pub fn verify_and_apply_wrap_release(
    c: &specie_prover::poseidon2_w24::Consts24,
    tree: &mut specie_prover::indexed_tree_w24::BlockStateTree,
    registry: &mut specie_prover::registry_w24::Registry,
    nullifier: &mut specie_prover::nullifier_w24::Nullifier,
    canonical_common: &CommonCircuitData<KoalaBear, D, NHO>,
    chain_params: impl Fn(&specie_prover::poseidon2_w24::Word12) -> Option<(specie_prover::poseidon2_w24::Word12, specie_prover::poseidon2_w24::Word12)>,
    r: &WrapRelease,
) -> Result<(), WrapReleaseError> {
    use p3_field::PrimeField32;
    use specie_prover::bridge_verify::{NUM_PIS, PI_AMOUNT, PI_ANCHOR, PI_BURN, PI_CHAIN, PI_DEST, PI_NF};
    let (reg_vk_commit, reg_burn_contract) = chain_params(r.chain_id).ok_or(WrapReleaseError::Unregistered)?;
    let anchor_state = registry.anchor(r.chain_id).map(|(a, _)| a).ok_or(WrapReleaseError::Unregistered)?;
    if !verify_supplied_wrap(r.vk_bytes, r.proof, &reg_vk_commit, canonical_common) {
        return Err(WrapReleaseError::BadProofOrVk);
    }
    if r.amount > u32::MAX as u64 {
        return Err(WrapReleaseError::AmountRange);
    }
    if r.amount > specie_prover::state_machine::MAX_RELEASE_AMOUNT {
        return Err(WrapReleaseError::AmountLimitExceeded);
    }
    let pis = &r.proof.public_inputs;
    if pis.len() < NUM_PIS {
        return Err(WrapReleaseError::PiUnbound);
    }
    let want_amount = specie_prover::hash::amount_word_12(r.amount);
    let eq = |off: usize, want: &specie_prover::poseidon2_w24::Word12| -> bool {
        (0..12).all(|i| pis[off + i].as_canonical_u32() == want[i].as_canonical_u32())
    };
    let d_release = crate::pipeline::release_preproc_commitment();
    let suffix_ok = pis.len() >= NUM_PIS + d_release.len()
        && d_release.iter().enumerate().all(|(k, &limb)| pis[NUM_PIS + k].as_canonical_u32() == limb.as_canonical_u32());
    if !(suffix_ok
        && eq(PI_AMOUNT, &want_amount)
        && eq(PI_DEST, r.dest)
        && eq(PI_NF, r.nf)
        && eq(PI_CHAIN, r.chain_id)
        && eq(PI_ANCHOR, &anchor_state)
        && eq(PI_BURN, &reg_burn_contract))
    {
        return Err(WrapReleaseError::PiUnbound);
    }
    if r.amount < specie_prover::state_machine::F_FEE + specie_prover::state_machine::FLOOR {
        return Err(WrapReleaseError::BelowFee);
    }
    let net = r.amount - specie_prover::state_machine::F_FEE;
    // spec: rule:releaseheight
    let post_ramp_h = specie_prover::state_machine::AGG_LAG + 1;
    specie_prover::bridge_release::apply_releases_12(
        c,
        registry,
        nullifier,
        &[specie_prover::bridge_release::Release12 { chain_id: *r.chain_id, amount: r.amount, nf: *r.nf }],
        post_ramp_h,
    )
    .map_err(|_| WrapReleaseError::Apply)?;
    tree.insert(specie_prover::hash::bridge_released_coin_12(c, net, r.dest, r.nf));
    Ok(())
}

/// Iterates the unclassed cyclic fold circuit until its common data reaches a fixed point.
pub fn derive_fold_fixed_point(
    block_common: &CommonCircuitData<KoalaBear, D, NHO>,
    work_common: &CommonCircuitData<KoalaBear, D, NHO>,
) -> (CircuitData<KoalaBear, C, D, NHO>, CycCanonDirectTargets) {
    let mut common = common_data_for_recursion_kb();
    let mut iters = 0;
    let (cyc, tgts) = loop {
        let (data, tgts) = build_cyclic_ivc_canonicity_direct(&common, block_common, work_common);
        iters += 1;
        if data.common == common {
            break (data, tgts);
        }
        assert!(iters < 12, "direct canonicity cyclic common did not converge in {iters} iterations");
        common = data.common;
    };
    println!(
        "derive_fold_fixed_point: cyclic common fixed point in {iters} iteration(s); fold 2^{}",
        cyc.common.degree_bits()
    );
    (cyc, tgts)
}

/// Canonical serialized bytes of the fold circuit's verifier data.
pub fn fold_verifier_bytes(data: &CircuitData<KoalaBear, C, D, NHO>) -> Vec<u8> {
    data.verifier_data()
        .to_bytes(&SpecieGateSerializer)
        .expect("fold verifier circuit data must serialize")
}

/// The pinned consensus constant: sha256 of the fold verifier bytes.
pub fn fold_vk_digest(data: &CircuitData<KoalaBear, C, D, NHO>) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(fold_verifier_bytes(data));
    h.finalize().into()
}

/// Fixed-point derivation over the class-multiplexed fold circuit; the production VK path.
pub fn derive_fold_fixed_point_classed(
    class_commons: &[CommonCircuitData<KoalaBear, D, NHO>],
    work_common: &CommonCircuitData<KoalaBear, D, NHO>,
    ring_common: &CommonCircuitData<KoalaBear, D, NHO>,
    class_set: &ClassSet,
    ring_depth: usize,
    bridge: Option<&crate::canonicity::BridgeClassedInputs>,
) -> (CircuitData<KoalaBear, C, D, NHO>, CycCanonClassedTargets) {
    let mut common = common_data_for_recursion_kb();
    let mut iters = 0;
    let (cyc, tgts) = loop {
        let (data, tgts) = build_cyclic_ivc_canonicity_classed(&common, class_commons, work_common, ring_common, class_set, ring_depth, bridge);
        iters += 1;
        if data.common == common {
            break (data, tgts);
        }
        assert!(iters < 12, "classed canonicity cyclic common did not converge in {iters} iterations");
        common = data.common;
    };
    println!(
        "derive_fold_fixed_point_classed: cyclic common fixed point in {iters} iteration(s); fold 2^{} ({} classes)",
        cyc.common.degree_bits(),
        class_commons.len()
    );
    (cyc, tgts)
}

#[cfg(test)]
mod export_pin {
    use super::DOM_VK_COMMIT;

    #[test]
    fn dom_vk_commit_matches_the_exported_consensus_constant() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../conformance/consensus_constants.json");
        let txt = std::fs::read_to_string(path).expect("conformance/consensus_constants.json is readable");
        let js: serde_json::Value = serde_json::from_str(&txt).expect("consensus_constants.json parses");
        let hex = js["registration"]["dom_vk_commit"]
            .as_str()
            .expect("registration.dom_vk_commit is present and a string");
        let exported = u32::from_str_radix(hex.trim_start_matches("0x"), 16)
            .expect("registration.dom_vk_commit is 0x-prefixed hex");
        assert_eq!(
            exported, DOM_VK_COMMIT,
            "DOM_VK_COMMIT (0x{DOM_VK_COMMIT:08x}) != exported registration.dom_vk_commit ({hex}). The tag is \
             hand-typed in gen_conformance.rs (crate-cycle boundary); update it and regenerate the conformance \
             export, or revert the constant."
        );
    }
}

#[cfg(test)]
mod wrap_proof_canonical_tests {
    use super::deserialize_wrap_proof;
    use crate::encoding::canonical_fixture::{add_p_at, kat};
    use crate::encoding::AGG_HEADER_LEN;
    use crate::{C, D, NHO};
    use p3_koala_bear::KoalaBear;
    use plonky2::plonk::circuit_data::VerifierCircuitData;

    /// Proof bytes from the regtest aggregate KAT, parsed against the KAT common data.
    fn proof_bytes() -> (VerifierCircuitData<KoalaBear, C, D, NHO>, Vec<u8>) {
        let (vk, agg) = kat();
        (vk, agg[AGG_HEADER_LEN..].to_vec())
    }

    #[test]
    fn deserialize_wrap_proof_accepts_the_exact_bytes() {
        let (vk, bytes) = proof_bytes();
        let proof = deserialize_wrap_proof(&bytes, &vk.common).expect("exact proof bytes parse");
        assert_eq!(proof.to_bytes(), bytes);
    }

    #[test]
    fn deserialize_wrap_proof_refuses_a_trailing_byte() {
        let (vk, mut bytes) = proof_bytes();
        bytes.push(0);
        assert!(deserialize_wrap_proof(&bytes, &vk.common).is_none());
    }

    #[test]
    fn deserialize_wrap_proof_refuses_one_byte_short() {
        let (vk, bytes) = proof_bytes();
        assert!(deserialize_wrap_proof(&bytes[..bytes.len() - 1], &vk.common).is_none());
    }

    #[test]
    fn deserialize_wrap_proof_refuses_v_plus_p_in_a_cap_limb() {
        let (vk, bytes) = proof_bytes();
        assert!(deserialize_wrap_proof(&add_p_at(&bytes, 0), &vk.common).is_none());
    }

    #[test]
    fn deserialize_wrap_proof_refuses_v_plus_p_in_a_public_input() {
        let (vk, bytes) = proof_bytes();
        assert!(deserialize_wrap_proof(&add_p_at(&bytes, bytes.len() - 4), &vk.common).is_none());
    }
}

#[cfg(test)]
mod vk_canonical_tests {
    use super::{decode_verifier_only_canonical, verifier_only_commit_field, verify_against_witnessed_wrap, verify_supplied_wrap};
    use crate::encoding::canonical_fixture::{add_p_at, kat};
    use crate::encoding::decode_aggregate;

    /// Checks the canonical decoder and both chain-facing VK entry points on `vk_bytes`, using the
    /// regtest aggregate KAT as the proof and its verifier-only data as the VK.
    fn accepted(edit: impl Fn(&[u8]) -> Vec<u8>) -> [bool; 3] {
        let (vk, agg) = kat();
        let proof = decode_aggregate(&agg, &vk.common).expect("exact KAT bytes decode");
        let vk_bytes = edit(&vk.verifier_only.to_bytes().expect("verifier-only data encodes"));
        let commit = verifier_only_commit_field(&vk.verifier_only);
        [
            decode_verifier_only_canonical(&vk_bytes).is_some(),
            verify_supplied_wrap(&vk_bytes, &proof, &commit, &vk.common),
            verify_against_witnessed_wrap(&vk_bytes, &proof, &vk.common),
        ]
    }

    #[test]
    fn exact_vk_bytes_are_accepted() {
        assert_eq!(accepted(|b| b.to_vec()), [true; 3]);
    }

    #[test]
    fn vk_with_a_trailing_byte_is_refused() {
        assert_eq!(accepted(|b| [b, &[0u8]].concat()), [false; 3]);
    }

    #[test]
    fn vk_one_byte_short_is_refused() {
        assert_eq!(accepted(|b| b[..b.len() - 1].to_vec()), [false; 3]);
    }

    #[test]
    fn vk_with_v_plus_p_in_a_cap_limb_is_refused() {
        // The cap starts after the 8-byte cap height; the plain reader maps v + p back to v.
        assert_eq!(accepted(|b| add_p_at(b, 8)), [false; 3]);
    }

    #[test]
    fn vk_with_v_plus_p_in_a_digest_limb_is_refused() {
        // The circuit digest is the last hash in the encoding.
        assert_eq!(accepted(|b| add_p_at(b, b.len() - 4)), [false; 3]);
    }
}
