//! Differential test: the in-circuit wrap-VK commitment (`gadgets::c_vk_commit_field`) equals the
//! native one (`vk::wrap_vk_commit_field`) limb for limb.
//! The light-client bridge-in binds a witnessed verifier key to the chain's registered `vk_commit` by
//! connecting the in-circuit fold to the registered Word12, so any divergence in limb, chunk or
//! padding handling between the two folds would silently mis-bind the verifier. A second check
//! confirms a different verifier folds to a different commit. Run with `--release`.

use specie_fold::*;

use p3_koala_bear::KoalaBear;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use specie_fold::gadgets::c_vk_commit_field;
use specie_prover::bridge_verify::{expected_nf, BurnPIs};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s + i as u32))
}

#[test]
fn in_circuit_vk_commit_matches_native() {
    let c = Consts24::frozen();
    let dest = w(0x2000);
    let burn_id = w(0x7001);
    let nf = expected_nf(&c, &w(0x1000), &burn_id);
    let pis = BurnPIs { remote_chain_id: w(0x1000), anchored_head: w(0x11), burn_contract: w(0x9), amount: 25_000, dest_owner: dest, nf, burn_id };
    let (data, _proof) = wrap_real_burn(&make_burn_bundle(&pis));

    let native = wrap_vk_commit_field(&data);

    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let vd_t = b.add_virtual_verifier_data(data.common.config.fri_config.cap_height);
    let commit_t = c_vk_commit_field(&mut b, &c, &vd_t);
    for t in &commit_t {
        b.register_public_input(*t);
    }
    let circ = b.build::<C>();

    let mut pw = PartialWitness::new();
    pw.set_cap_target(&vd_t.constants_sigmas_cap, &data.verifier_only.constants_sigmas_cap);
    pw.set_hash_target(vd_t.circuit_digest, data.verifier_only.circuit_digest);
    let proof = circ.prove(pw).expect("vk-commit gadget must prove");
    circ.verify(proof.clone()).expect("vk-commit gadget must verify");

    for i in 0..12 {
        assert_eq!(
            proof.public_inputs[i], native[i],
            "in-circuit c_vk_commit_field limb {i} != native wrap_vk_commit_field — the VK binding would be broken"
        );
    }

    let (data2, _p2) = wrap_real_work24(&make_work24_bundle(HP_NBITS));
    if data2.common.config.fri_config.cap_height == data.common.config.fri_config.cap_height {
        let native2 = wrap_vk_commit_field(&data2);
        assert_ne!(native, native2, "a different verifier MUST fold to a different commit");
    }
    eprintln!("VK-COMMIT GADGET: in-circuit c_vk_commit_field == native wrap_vk_commit_field ✓");
}
