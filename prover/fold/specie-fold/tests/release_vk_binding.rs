//! Tests that a light-client release binds a witnessed burn VK to the chain's registered verifier.
//! One circuit verifies a burn wrap proof against the frozen common circuit and folds its VK to a
//! `vk_commit`, and verifies a `chain_id_fold24` proof that `chain_id = fold(5 RegParams words)`.
//! It connects `vk_commit` to `release_vk_commit` (param word 5), and `chain_id` to the burn's
//! `remote_chain_id`. A chain therefore cannot swap its verifier, because `chain_id` self-certifies
//! `release_vk_commit`. A wrong VK breaks both connects, so the binding is unprovable.
//! Run with `--release`.

use specie_fold::*;

use p3_koala_bear::KoalaBear;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use specie_fold::gadgets::c_vk_commit_field;
use specie_fold::testkit::{make_real_chain_id_fold_proof24, wrap_real_cidfold24};
use specie_prover::bridge_register::chain_id_12;
use specie_prover::bridge_verify::{expected_nf, BurnPIs, PI_CHAIN};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Word12;

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s.wrapping_mul(0x9E37).wrapping_add(i as u32).wrapping_add(1)))
}

fn reg_param_words(vk_commit: &Word12, tag: u32) -> [[KoalaBear; 12]; 5] {
    [w(tag + 2), w(tag + 3), w(tag + 4), *vk_commit, specie_prover::bridge_verify::conformant_cfg_word(100)]
}

#[test]
fn release_binds_witnessed_vk_to_registered_chain() {
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let probe = wrap_real_burn(&make_burn_bundle(&BurnPIs {
        remote_chain_id: w(1), anchored_head: w(2), burn_contract: w(3), amount: 1, dest_owner: w(4), nf: expected_nf(&c, &w(1), &w(6)), burn_id: w(6),
    })).0;
    let vk_commit = wrap_vk_commit_field(&probe);

    let param_words = reg_param_words(&vk_commit, 0x1000);
    let chain_id = chain_id_12(&c, &param_words);

    let (dest, burn_id, amount) = (w(0x2000), w(0x7001), 25_000u64);
    let nf = expected_nf(&c, &chain_id, &burn_id);
    let pis = BurnPIs { remote_chain_id: chain_id, anchored_head: param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS], burn_contract: param_words[specie_prover::tx_wire::pw::BURN_CONTRACT], amount, dest_owner: dest, nf, burn_id };
    let (data, proof) = wrap_real_burn(&make_burn_bundle(&pis));
    assert_eq!(wrap_vk_commit_field(&data), vk_commit, "the burn wrap VK is witness-independent (frozen envelope)");

    let (cf_d, cf_p) = wrap_real_cidfold24(&make_real_chain_id_fold_proof24(&param_words));

    let build = |burn_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
                 cf_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>| {
        let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
        let bp = b.add_virtual_proof_with_pis(burn_common);
        let bvd = b.add_virtual_verifier_data(burn_common.config.fri_config.cap_height);
        b.verify_proof::<C>(&bp, &bvd, burn_common);
        let commit = c_vk_commit_field(&mut b, &c, &bvd);
        let cfp = b.add_virtual_proof_with_pis(cf_common);
        let cfvd = b.constant_verifier_data::<C>(&cf_d.verifier_only);
        b.verify_proof::<C>(&cfp, &cfvd, cf_common);
        for i in 0..12 {
            b.connect(commit[i], cfp.public_inputs[specie_prover::air::chain_id_fold24::RELEASE_VK_COMMIT_OFF + i]);
            b.connect(cfp.public_inputs[specie_prover::air::chain_id_fold24::CHAIN_ID_OFF + i], bp.public_inputs[PI_CHAIN + i]);
        }
        (b.build::<C>(), bp, bvd, cfp)
    };
    let (circ, bp, bvd, cfp) = build(&data.common, &cf_d.common);

    let set_all = |pw: &mut PartialWitness<KoalaBear>,
                   burn: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>, burn_vo: &plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>| {
        pw.set_proof_with_pis_target(&bp, burn);
        pw.set_cap_target(&bvd.constants_sigmas_cap, &burn_vo.constants_sigmas_cap);
        pw.set_hash_target(bvd.circuit_digest, burn_vo.circuit_digest);
        pw.set_proof_with_pis_target(&cfp, &cf_p);
    };

    let mut pw = PartialWitness::new();
    set_all(&mut pw, &proof, &data.verifier_only);
    let p = circ.prove(pw).expect("a burn verified against the REGISTERED VK must bind + prove");
    circ.verify(p).expect("verifies");
    eprintln!("RELEASE VK BINDING: witnessed burn VK bound to the registered chain (vk_commit==param5, chain_id==remote) ✓");

    let wrong_params = reg_param_words(&w(0xDEAD), 0x1000);
    let wrong_chain = chain_id_12(&c, &wrong_params);
    let wrong_nf = expected_nf(&c, &wrong_chain, &burn_id);
    let wrong_burn = wrap_real_burn(&make_burn_bundle(&BurnPIs { remote_chain_id: wrong_chain, anchored_head: wrong_params[specie_prover::tx_wire::pw::ANCHOR_GENESIS], burn_contract: wrong_params[specie_prover::tx_wire::pw::BURN_CONTRACT], amount, dest_owner: dest, nf: wrong_nf, burn_id }));
    let (_wcf_d, wcf_p) = wrap_real_cidfold24(&make_real_chain_id_fold_proof24(&wrong_params));
    let bad = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut pw2 = PartialWitness::new();
        pw2.set_proof_with_pis_target(&bp, &wrong_burn.1);
        pw2.set_cap_target(&bvd.constants_sigmas_cap, &wrong_burn.0.verifier_only.constants_sigmas_cap);
        pw2.set_hash_target(bvd.circuit_digest, wrong_burn.0.verifier_only.circuit_digest);
        pw2.set_proof_with_pis_target(&cfp, &wcf_p);
        circ.prove(pw2).map(|pr| circ.verify(pr)).is_ok()
    }))
    .unwrap_or(false);
    assert!(!bad, "a chain whose registered release_vk_commit != the burn VK's commit MUST NOT bind (unprovable)");
    eprintln!("RELEASE VK BINDING NEG: registered commit != witnessed VK's commit REJECTED ✓");
}
