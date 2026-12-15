//! Test: the burn-verify component circuit, standalone, before it is composed into the release
//! aggregate.
//!
//! The circuit joins two pieces: a recursive verify of a witnessed burn-wrap proof against the fixed
//! frozen-envelope common data (the recursion shape is generic over verifying-key values), and a fold
//! of the witnessed verifying key to its field-native vk_commit. It exposes vk_commit followed by the
//! burn public inputs (amount, dest, nf, chain, anchor, burn contract), which the release aggregate
//! binds to the chain's registered commit and to the release effect.
//!
//! The test checks that a valid burn verifies and exposes the right commit and inputs, and that a
//! corrupted verifying key makes the recursion unsatisfiable. Run with --release.

use specie_fold::*;

use p3_koala_bear::KoalaBear;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use specie_fold::gadgets::c_vk_commit_field;
use specie_prover::bridge_verify::{expected_nf, BurnPIs, NUM_PIS, PI_AMOUNT, PI_NF};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s + i as u32))
}

fn build_component(
    c: &Consts24,
    common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
) {
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let proof_t = b.add_virtual_proof_with_pis(common);
    let vd_t = b.add_virtual_verifier_data(common.config.fri_config.cap_height);
    b.verify_proof::<C>(&proof_t, &vd_t, common);
    let commit_t = c_vk_commit_field(&mut b, c, &vd_t);
    for t in &commit_t {
        b.register_public_input(*t);
    }
    for i in 0..NUM_PIS {
        b.register_public_input(proof_t.public_inputs[i]);
    }
    let circ = b.build::<C>();
    (circ, vd_t, proof_t)
}

#[test]
fn burn_verify_component_verifies_and_exposes_commit_and_pis() {
    let c = Consts24::frozen();
    let dest = w(0x2000);
    let burn_id = w(0x7001);
    let nf = expected_nf(&c, &w(0x1000), &burn_id);
    let pis = BurnPIs { remote_chain_id: w(0x1000), anchored_head: w(0x11), burn_contract: w(0x9), amount: 25_000, dest_owner: dest, nf, burn_id };
    let (data, proof) = wrap_real_burn(&make_burn_bundle(&pis));
    let native_commit = wrap_vk_commit_field(&data);

    let (circ, vd_t, proof_t) = build_component(&c, &data.common);

    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&proof_t, &proof);
    pw.set_cap_target(&vd_t.constants_sigmas_cap, &data.verifier_only.constants_sigmas_cap);
    pw.set_hash_target(vd_t.circuit_digest, data.verifier_only.circuit_digest);
    let cp = circ.prove(pw).expect("component must prove a valid burn against its witnessed VK");
    circ.verify(cp.clone()).expect("component must verify");

    for i in 0..12 {
        assert_eq!(cp.public_inputs[i], native_commit[i], "exposed vk_commit limb {i} != native");
    }
    let exposed_pis = &cp.public_inputs[12..12 + NUM_PIS];
    let full = pis.to_pis();
    assert_eq!(exposed_pis[PI_AMOUNT], full[PI_AMOUNT], "exposed amount PI must equal the burn's");
    for i in 0..12 {
        assert_eq!(exposed_pis[PI_NF + i], nf[i], "exposed nf PI must equal the burn's nf");
    }
    eprintln!("BURN-VERIFY COMPONENT: witnessed burn wrap verified + VK folded + commit/PIs exposed ✓");

    let bad = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut pw2 = PartialWitness::new();
        pw2.set_proof_with_pis_target(&proof_t, &proof);
        pw2.set_cap_target(&vd_t.constants_sigmas_cap, &data.verifier_only.constants_sigmas_cap);
        let mut d = data.verifier_only.circuit_digest;
        d.elements[0] = d.elements[0] + KoalaBear::new(1);
        pw2.set_hash_target(vd_t.circuit_digest, d);
        circ.prove(pw2).map(|p| circ.verify(p)).is_ok()
    }))
    .unwrap_or(false);
    assert!(!bad, "a WRONG witnessed VK must NOT yield a verifying component proof");
    eprintln!("BURN-VERIFY COMPONENT NEG: wrong witnessed VK REJECTED ✓");
}
