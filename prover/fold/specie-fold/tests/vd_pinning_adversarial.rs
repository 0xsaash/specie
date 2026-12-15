//! Shows why each local component of a wrap composition is verified against a verifier identity
//! baked in at build time instead of one supplied by the prover.
//! A witnessed verifier-data lets a rogue producer prove a same-shape rewire of a component (its
//! public-input cells disconnected from their gates) under its own identity and still have the
//! composition accept it. Pinning the identity as a constant makes such a proof unprovable.
//! The tests run the plonky2 primitive behind the pinned-component helper on a real balance-weld wrap:
//! the pinned verify accepts the real proof, rejects a foreign baked identity, and the witnessed
//! verify accepts any matching prover-chosen pair (the freedom the pin removes). Run with `--release`.

use specie_fold::*;

use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;

type Wrap = (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
);

/// Builds a real balance-weld wrap (credit) to use as a stand-in local component.
fn real_balance_wrap() -> Wrap {
    wrap_real_balance24(&make_real_balance_proof24(100, 150, 50, false))
}

#[test]
fn honest_pinned_verify_proves() {
    let (wd, wp) = real_balance_wrap();
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let p = b.add_virtual_proof_with_pis(&wd.common);
    let vd = b.constant_verifier_data::<C>(&wd.verifier_only);
    b.verify_proof::<C>(&p, &vd, &wd.common);
    let data = b.build::<C>();
    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&p, &wp);
    let proof = data.prove(pw).expect("PINNED verify must PROVE the real component proof");
    data.verify(proof).expect("PINNED verify must VERIFY the real component proof");
}

#[test]
fn pinned_vd_rejects_foreign_identity() {
    let (wd, wp) = real_balance_wrap();
    let mut foreign = wd.verifier_only.clone();
    foreign.circuit_digest.elements[0] = foreign.circuit_digest.elements[0] + KoalaBear::one();

    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let p = b.add_virtual_proof_with_pis(&wd.common);
    let vd = b.constant_verifier_data::<C>(&foreign);
    b.verify_proof::<C>(&p, &vd, &wd.common);
    let data = b.build::<C>();

    let bad_ok = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut pw = PartialWitness::new();
        pw.set_proof_with_pis_target(&p, &wp);
        data.prove(pw).map(|pr| data.verify(pr).is_ok()).unwrap_or(false)
    }))
    .unwrap_or(false);
    assert!(
        !bad_ok,
        "a proof whose identity != the PINNED constant must be UNPROVABLE — this is the VK-axis the fix closes"
    );
}

#[test]
fn witnessed_vd_accepts_prover_chosen_identity() {
    let (wd, wp) = real_balance_wrap();
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let p = b.add_virtual_proof_with_pis(&wd.common);
    let vd = b.add_virtual_verifier_data(wd.common.config.fri_config.cap_height);
    b.verify_proof::<C>(&p, &vd, &wd.common);
    let data = b.build::<C>();

    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&p, &wp);
    pw.set_cap_target(&vd.constants_sigmas_cap, &wd.verifier_only.constants_sigmas_cap);
    pw.set_hash_target(vd.circuit_digest, wd.verifier_only.circuit_digest);
    let proof = data.prove(pw).expect("witnessed verify accepts a prover-chosen matching pair");
    data.verify(proof).expect("prover-chosen matching pair verifies — the freedom the pin removes");
}
