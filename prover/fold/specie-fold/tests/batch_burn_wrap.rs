//! Integration and soundness of the 57-PI `Π_meta` batch-release Plonky2 wrapper.
//! Proves and verifies batches of 1, 4, and 32 burns through `wrap_real_batch_burn_cached`
//! under one verifying key and CommonCircuitData, and reports proof size, degree, and times.
//! The `D_release` pin rejects a forged preprocessed table that keeps the 49 statement
//! public inputs and tampers with limbs `[49, 57)`. `verify_batch_burn_wrap` also
//! rejects a wrong `vk_commit`, a stale `anchor`, a wrong `burn_contract`, swapped
//! item order, and a 21,249 vs 21,250 gross mutation.

use std::time::Instant;

use p3_field::AbstractField;
use specie_fold::gate_serializer::SpecieGateSerializer;
use specie_fold::pipeline::{
    batch_release_preproc_commitment, burn_proof_preproc_commitment, make_batch_burn_bundle,
    make_batch_burn_bundle_with_forged_table, wrap_real_batch_burn_cached,
};
use specie_fold::vk::{verify_batch_burn_wrap, wrap_vk_commit_field, WrapReleaseError};
use specie_prover::bridge_verify::{
    BatchBurnWitness, BurnItem, BATCH_NUM_PIS, BATCH_WRAP_NUM_PIS,
};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};

struct Sm(u64);
impl Sm {
    fn u32(&mut self) -> u32 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        ((z ^ (z >> 31)) as u32) % 0x7F00_0001
    }
    fn word(&mut self) -> Word12 {
        core::array::from_fn(|_| F::new(self.u32()))
    }
}

fn mk_burns(r: &mut Sm, n: usize) -> Vec<BatchBurnWitness> {
    (0..n)
        .map(|i| BatchBurnWitness::new(21_249 + (i as u64) * 10_000, r.word(), r.word()))
        .collect()
}

#[test]
fn batch_burn_wrap_1_4_32_and_soundness() {
    let c = Consts24::frozen();
    let mut r = Sm(0x3B_B47C);
    let chain_id = r.word();
    let anchor = r.word();
    let burn_contract = r.word();

    let mut canonical_vk_bytes: Option<Vec<u8>> = None;
    let mut canonical_vk_commit: Option<Word12> = None;

    for b_cnt in [1usize, 4, 32] {
        let burns = mk_burns(&mut r, b_cnt);
        let items: Vec<BurnItem> = burns.iter().map(|b| b.to_item(&c, &chain_id)).collect();

        let t_stark = Instant::now();
        let (bundle, pis_struct) = make_batch_burn_bundle(chain_id, anchor, burn_contract, &burns);
        let stark_ms = t_stark.elapsed().as_secs_f64() * 1e3;

        assert_eq!(
            burn_proof_preproc_commitment(&bundle),
            batch_release_preproc_commitment(),
            "D_release must equal real BatchBurnAttestAir preprocessed commitment"
        );
        assert_eq!(pis_struct.batch_count, b_cnt as u32);

        let t_wrap = Instant::now();
        let (data, proof) = wrap_real_batch_burn_cached(&bundle);
        let wrap_ms = t_wrap.elapsed().as_secs_f64() * 1e3;
        assert_eq!(proof.public_inputs.len(), BATCH_WRAP_NUM_PIS);
        assert_eq!(proof.public_inputs.len(), 57);

        let vk_bytes = data.verifier_only.to_bytes().expect("verifier_only serialize");
        let vk_commit = wrap_vk_commit_field(data);
        if let Some(ref prev) = canonical_vk_commit {
            assert_eq!(*prev, vk_commit, "VK must be invariant across batch sizes 1..=32");
        } else {
            canonical_vk_bytes = Some(vk_bytes.clone());
            canonical_vk_commit = Some(vk_commit);
        }

        let proof_bytes = proof.to_bytes();
        let common_bytes = data
            .common
            .to_bytes(&SpecieGateSerializer)
            .expect("common serialize");

        let t_ver = Instant::now();
        verify_batch_burn_wrap(
            &c,
            &data.common,
            &vk_commit,
            &burn_contract,
            &anchor,
            &chain_id,
            &items,
            specie_prover::signing_domain::trace_signing_domain(),
            &vk_bytes,
            &proof,
        )
        .expect("honest Π_meta batch wrap must verify");
        let ver_ms = t_ver.elapsed().as_secs_f64() * 1e3;

        eprintln!(
            "[Π_meta] b_cnt={b_cnt:>2}: deg=2^{} | proof={} B ({:.1} KB) | common={} B | vk={} B | stark={stark_ms:.1} ms | wrap={wrap_ms:.1} ms | native_verify={ver_ms:.2} ms",
            data.common.degree_bits(),
            proof_bytes.len(),
            proof_bytes.len() as f64 / 1024.0,
            common_bytes.len(),
            vk_bytes.len(),
        );

        if b_cnt == 4 {
            let mut wrong_vk = vk_commit;
            wrong_vk[0] += F::one();
            assert_eq!(
                verify_batch_burn_wrap(
                    &c, &data.common, &wrong_vk, &burn_contract, &anchor, &chain_id, &items, specie_prover::signing_domain::trace_signing_domain(), &vk_bytes, &proof
                ),
                Err(WrapReleaseError::BadProofOrVk)
            );
            let mut wrong_anchor = anchor;
            wrong_anchor[0] += F::one();
            assert_eq!(
                verify_batch_burn_wrap(
                    &c, &data.common, &vk_commit, &burn_contract, &wrong_anchor, &chain_id, &items, specie_prover::signing_domain::trace_signing_domain(), &vk_bytes, &proof
                ),
                Err(WrapReleaseError::PiUnbound)
            );
            let mut wrong_bc = burn_contract;
            wrong_bc[0] += F::one();
            assert_eq!(
                verify_batch_burn_wrap(
                    &c, &data.common, &vk_commit, &wrong_bc, &anchor, &chain_id, &items, specie_prover::signing_domain::trace_signing_domain(), &vk_bytes, &proof
                ),
                Err(WrapReleaseError::PiUnbound)
            );
            let mut swapped = items.clone();
            swapped.swap(0, 1);
            assert_eq!(
                verify_batch_burn_wrap(
                    &c, &data.common, &vk_commit, &burn_contract, &anchor, &chain_id, &swapped, specie_prover::signing_domain::trace_signing_domain(), &vk_bytes, &proof
                ),
                Err(WrapReleaseError::PiUnbound)
            );
            let mut bumped = items.clone();
            bumped[0].gross_amount += 1;
            assert_eq!(
                verify_batch_burn_wrap(
                    &c, &data.common, &vk_commit, &burn_contract, &anchor, &chain_id, &bumped, specie_prover::signing_domain::trace_signing_domain(), &vk_bytes, &proof
                ),
                Err(WrapReleaseError::PiUnbound)
            );
            let (forged_bundle, _) =
                make_batch_burn_bundle_with_forged_table(chain_id, anchor, burn_contract, &burns);
            let (_, forged_proof) = wrap_real_batch_burn_cached(&forged_bundle);
            assert_eq!(
                forged_proof.public_inputs[..BATCH_NUM_PIS],
                proof.public_inputs[..BATCH_NUM_PIS],
                "forged-table proof carries identical 49 statement PIs"
            );
            assert_ne!(
                forged_proof.public_inputs[BATCH_NUM_PIS..],
                proof.public_inputs[BATCH_NUM_PIS..],
                "forged-table proof carries different [49, 57) preprocessed commitment"
            );
            assert_eq!(
                verify_batch_burn_wrap(
                    &c, &data.common, &vk_commit, &burn_contract, &anchor, &chain_id, &items, specie_prover::signing_domain::trace_signing_domain(), &vk_bytes, &forged_proof
                ),
                Err(WrapReleaseError::PiUnbound),
                "D_release pin must reject forged preprocessed table"
            );
        }
    }
    let _ = canonical_vk_bytes;
}
