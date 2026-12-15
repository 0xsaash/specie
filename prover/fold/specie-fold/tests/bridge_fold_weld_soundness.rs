//! Adversarial soundness of `c_bridge_fold_weld`, the conditional bridge socket.
//! Honest bridge-bearing blocks (`block_digest != ZERO12`) prove on both the base
//! (`condition = 0`) and fold (`condition = 1`) steps; a bridge-free block after
//! registry and nullifier leave genesis ignores a dummy aggregate and keeps
//! `inner_reg_latest` / `inner_null_latest`.
//! A non-zero limb of `block_digest` (index 0 or 11) cannot take the dummy-identity
//! path; stale `agg.reg_in` / `agg.null_in`, a non-zero `agg.bd_in`, and a genesis
//! pin that is not the circuit constants are unsatisfiable. Forged aggregate
//! outputs on a bridge-free block never become the public outputs.

use p3_field::{AbstractField, PrimeField32};
use p3_koala_bear::KoalaBear;
use plonky2::iop::target::Target;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::{CircuitConfig, CircuitData};
use specie_fold::gadgets::c_bridge_fold_weld;
use specie_fold::{C, D, NHO};
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};

struct WeldCircuit {
    data: CircuitData<KoalaBear, C, D, NHO>,
    agg_pis: Vec<Target>,
    reg_initial: [Target; 12],
    null_initial: [Target; 12],
    inner_reg_latest: [Target; 12],
    inner_null_latest: [Target; 12],
    condition: Target,
    block_digest: [Target; 12],
}

fn word(seed: u32) -> Word12 {
    core::array::from_fn(|i| KoalaBear::from_canonical_u32(seed + i as u32))
}

fn build_weld_circuit(reg_genesis: &Word12, null_genesis: &Word12) -> WeldCircuit {
    let c24 = Consts24::frozen();
    let cfg = CircuitConfig::standard_recursion_config_kb();
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(cfg);

    let agg_pis = b.add_virtual_targets(72);
    let reg_initial: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    let null_initial: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    let inner_reg_latest: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    let inner_null_latest: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    let condition = b.add_virtual_target();
    let block_digest: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());

    let (reg_latest, null_latest, bridge_root) = c_bridge_fold_weld(
        &mut b,
        &c24,
        &agg_pis,
        &reg_initial,
        &null_initial,
        &inner_reg_latest,
        &inner_null_latest,
        condition,
        &block_digest,
        reg_genesis,
        null_genesis,
    );

    b.register_public_inputs(&reg_latest);
    b.register_public_inputs(&null_latest);
    b.register_public_inputs(&bridge_root);

    let data = b.build::<C>();
    WeldCircuit {
        data,
        agg_pis,
        reg_initial,
        null_initial,
        inner_reg_latest,
        inner_null_latest,
        condition,
        block_digest,
    }
}

#[allow(clippy::too_many_arguments)]
fn make_witness(
    wc: &WeldCircuit,
    agg_reg_in: &Word12,
    agg_null_in: &Word12,
    agg_bd_in: &Word12,
    agg_reg_out: &Word12,
    agg_null_out: &Word12,
    agg_bd_out: &Word12,
    reg_initial: &Word12,
    null_initial: &Word12,
    inner_reg_latest: &Word12,
    inner_null_latest: &Word12,
    condition: u32,
    block_digest: &Word12,
) -> PartialWitness<KoalaBear> {
    let mut pw = PartialWitness::new();
    for i in 0..12 {
        pw.set_target(wc.agg_pis[i], agg_reg_in[i]);
        pw.set_target(wc.agg_pis[12 + i], agg_null_in[i]);
        pw.set_target(wc.agg_pis[24 + i], agg_bd_in[i]);
        pw.set_target(wc.agg_pis[36 + i], agg_reg_out[i]);
        pw.set_target(wc.agg_pis[48 + i], agg_null_out[i]);
        pw.set_target(wc.agg_pis[60 + i], agg_bd_out[i]);
        pw.set_target(wc.reg_initial[i], reg_initial[i]);
        pw.set_target(wc.null_initial[i], null_initial[i]);
        pw.set_target(wc.inner_reg_latest[i], inner_reg_latest[i]);
        pw.set_target(wc.inner_null_latest[i], inner_null_latest[i]);
        pw.set_target(wc.block_digest[i], block_digest[i]);
    }
    pw.set_target(wc.condition, KoalaBear::from_canonical_u32(condition));
    pw
}

fn try_prove_fails(wc: &WeldCircuit, pw: PartialWitness<KoalaBear>) -> bool {
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        wc.data.prove(pw).and_then(|p| wc.data.verify(p))
    }));
    match res {
        Ok(Ok(())) => false,
        Ok(Err(_)) | Err(_) => true,
    }
}

#[test]
fn bridge_fold_weld_conditional_socket_soundness() {
    let reg_gen = word(100);
    let null_gen = word(200);
    let reg_1 = word(300);
    let null_1 = word(400);
    let reg_2 = word(500);
    let null_2 = word(600);
    let bd_real = word(700);

    let wc = build_weld_circuit(&reg_gen, &null_gen);

    let pw_base = make_witness(
        &wc,
        &reg_gen, &null_gen, &ZERO12, &reg_1, &null_1, &bd_real,
        &reg_gen, &null_gen, &reg_2, &null_2,
        0,
        &bd_real,
    );
    let proof_base = wc.data.prove(pw_base).expect("honest bridge-bearing base step (condition=0) must prove");
    wc.data.verify(proof_base.clone()).expect("honest bridge-bearing base step must verify");
    for i in 0..12 {
        assert_eq!(proof_base.public_inputs[i].as_canonical_u32(), reg_1[i].as_canonical_u32());
        assert_eq!(proof_base.public_inputs[12 + i].as_canonical_u32(), null_1[i].as_canonical_u32());
    }

    let pw = make_witness(
        &wc,
        &reg_1, &null_1, &ZERO12, &reg_2, &null_2, &bd_real,
        &reg_gen, &null_gen, &reg_1, &null_1,
        1,
        &bd_real,
    );
    let proof = wc.data.prove(pw).expect("honest bridge-bearing fold step must prove");
    wc.data.verify(proof.clone()).expect("honest bridge-bearing fold step must verify");
    for i in 0..12 {
        assert_eq!(proof.public_inputs[i].as_canonical_u32(), reg_2[i].as_canonical_u32());
        assert_eq!(proof.public_inputs[12 + i].as_canonical_u32(), null_2[i].as_canonical_u32());
    }

    let pw_bad_reg_gen = make_witness(
        &wc,
        &reg_1, &null_gen, &ZERO12, &reg_2, &null_1, &bd_real,
        &reg_1, &null_gen, &reg_1, &null_gen,
        0,
        &bd_real,
    );
    assert!(
        try_prove_fails(&wc, pw_bad_reg_gen),
        "SECURITY REGRESSION: reg_initial != reg_genesis accepted on base step"
    );
    let pw_bad_null_gen = make_witness(
        &wc,
        &reg_1, &null_1, &ZERO12, &reg_2, &null_2, &bd_real,
        &reg_gen, &null_1, &reg_1, &null_1,
        1,
        &bd_real,
    );
    assert!(
        try_prove_fails(&wc, pw_bad_null_gen),
        "SECURITY REGRESSION: null_initial != null_genesis accepted on fold step"
    );

    let forged_reg = word(999);
    let forged_null = word(1111);
    let forged_bd = word(1234);
    let pw = make_witness(
        &wc,
        &reg_gen, &null_gen, &forged_bd, &forged_reg, &forged_null, &forged_bd,
        &reg_gen, &null_gen, &reg_1, &null_1,
        1,
        &ZERO12,
    );
    let proof = wc.data.prove(pw).expect("honest bridge-free fold step with stale dummy agg must prove");
    wc.data.verify(proof.clone()).expect("honest bridge-free fold step must verify");
    for i in 0..12 {
        assert_eq!(
            proof.public_inputs[i].as_canonical_u32(),
            reg_1[i].as_canonical_u32(),
            "bridge-free block must preserve inner_reg_latest and ignore dummy agg_reg_out"
        );
        assert_eq!(
            proof.public_inputs[12 + i].as_canonical_u32(),
            null_1[i].as_canonical_u32(),
            "bridge-free block must preserve inner_null_latest and ignore dummy agg_null_out"
        );
    }

    for nonzero_limb in [0usize, 11usize] {
        let mut bd_single = ZERO12;
        bd_single[nonzero_limb] = KoalaBear::from_canonical_u32(1);
        let pw_bypass = make_witness(
            &wc,
            &reg_1, &null_1, &ZERO12, &reg_1, &null_1, &ZERO12,
            &reg_gen, &null_gen, &reg_1, &null_1,
            1,
            &bd_single,
        );
        assert!(
            try_prove_fails(&wc, pw_bypass),
            "SECURITY REGRESSION: bridge-bearing block (limb {nonzero_limb} != 0) bypassed via dummy identity agg"
        );
    }

    let pw_stale_reg = make_witness(
        &wc,
        &reg_gen, &null_1, &ZERO12, &reg_2, &null_2, &bd_real,
        &reg_gen, &null_gen, &reg_1, &null_1,
        1,
        &bd_real,
    );
    assert!(
        try_prove_fails(&wc, pw_stale_reg),
        "SECURITY REGRESSION: bridge-bearing block accepted stale agg_reg_in != inner_reg_latest"
    );

    let pw_stale_null = make_witness(
        &wc,
        &reg_1, &null_gen, &ZERO12, &reg_2, &null_2, &bd_real,
        &reg_gen, &null_gen, &reg_1, &null_1,
        1,
        &bd_real,
    );
    assert!(
        try_prove_fails(&wc, pw_stale_null),
        "SECURITY REGRESSION: bridge-bearing block accepted stale agg_null_in != inner_null_latest"
    );

    let mut nonzero_bd_in = ZERO12;
    nonzero_bd_in[5] = KoalaBear::from_canonical_u32(42);
    let pw_bad_bd_in = make_witness(
        &wc,
        &reg_1, &null_1, &nonzero_bd_in, &reg_2, &null_2, &bd_real,
        &reg_gen, &null_gen, &reg_1, &null_1,
        1,
        &bd_real,
    );
    assert!(
        try_prove_fails(&wc, pw_bad_bd_in),
        "SECURITY REGRESSION: bridge-bearing block accepted non-zero agg_bd_in"
    );
}
