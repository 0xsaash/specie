//! Spike: verify an inner KoalaBear wrap proof inside a circuit against a WITNESSED verifier key.
//! The verifier data is supplied at prove time rather than baked in as a constant, while the circuit
//! shape stays fixed. A real work24 wrap proof stands in for a burn-inclusion wrap proof, since the
//! recursion shape is the same. The positive case proves and verifies; the negative case corrupts the
//! witnessed circuit digest and requires that no verifying proof results, showing verification is bound
//! to the supplied key.

use specie_fold::*;

use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;

#[test]
fn spike_witnessed_vk_verify_inner_wrap() {
    let bundle = make_work24_bundle(HP_NBITS);
    let (wd, wp) = wrap_real_work24(&bundle);

    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let proof_t = b.add_virtual_proof_with_pis(&wd.common);
    let vd_t = b.add_virtual_verifier_data(wd.common.config.fri_config.cap_height);
    b.verify_proof::<C>(&proof_t, &vd_t, &wd.common);
    let data = b.build::<C>();
    println!(
        "SPIKE: witnessed-VK verifier built; inner wrap 2^{}, verifier 2^{}",
        wd.common.degree_bits(),
        data.common.degree_bits()
    );

    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&proof_t, &wp);
    pw.set_cap_target(&vd_t.constants_sigmas_cap, &wd.verifier_only.constants_sigmas_cap);
    pw.set_hash_target(vd_t.circuit_digest, wd.verifier_only.circuit_digest);
    let proof = data.prove(pw).expect("witnessed-VK verify must PROVE");
    data.verify(proof).expect("witnessed-VK verify must VERIFY");
    eprintln!("SPIKE POS: inner KoalaBear wrap verified against a WITNESSED VK — prove+verify GREEN");

    let bad_ok = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut pw2 = PartialWitness::new();
        pw2.set_proof_with_pis_target(&proof_t, &wp);
        pw2.set_cap_target(&vd_t.constants_sigmas_cap, &wd.verifier_only.constants_sigmas_cap);
        let mut bad = wd.verifier_only.circuit_digest;
        bad.elements[0] = bad.elements[0] + KoalaBear::one();
        pw2.set_hash_target(vd_t.circuit_digest, bad);
        data.prove(pw2).map(|pr| data.verify(pr)).is_ok()
    }))
    .unwrap_or(false);
    assert!(!bad_ok, "a WRONG witnessed VK must NOT yield a verifying proof (verify is VK-bound)");
    eprintln!("SPIKE NEG: wrong witnessed VK REJECTED — verification is bound to the supplied VK");
}
