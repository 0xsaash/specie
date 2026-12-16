//! Cyclic IVC canonicity circuits: the fold's consensus glue.
//! Each fold step verifies the block, work and coinbase-ring proofs and welds their public inputs
//! to the header fields: state root, previous hash, height, ring root, the preprocessed
//! operation-structure pin, the executionRoot op-digest and the proof-of-work combiner.
//! It also carries the chain's network id as a public input and decides it in-circuit from the
//! genesis identifier. The classed variant is the production shape: it bakes the per-class
//! verifier keys as constants and selects exactly one class per step. The direct and wrapped
//! variants are for tests and measurement.

use std::collections::BTreeMap;
use std::time::Instant;

use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_challenger::{
    CanObserve, CanSample, CanSampleBits, DuplexChallenger, FieldChallenger, GrindingChallenger,
};
use p3_commit::{ExtensionMmcs, PolynomialSpace, TwoAdicMultiplicativeCoset};
use p3_dft::Radix2DitParallel;
use p3_field::extension::BinomialExtensionField;
use p3_field::{AbstractExtensionField, AbstractField, Field, TwoAdicField};
use p3_fri::{FriConfig, TwoAdicFriPcs};
use p3_koala_bear::KoalaBear;
use p3_matrix::dense::{RowMajorMatrix, RowMajorMatrixView};
use p3_matrix::stack::VerticalPair;
use p3_matrix::Matrix;
use p3_merkle_tree::MerkleTreeMmcs;
use p3_symmetric::{CryptographicPermutation, PaddingFreeSponge, Permutation, TruncatedPermutation};
use p3_uni_stark::{
    get_log_quotient_degree, get_symbolic_constraints, prove, verify, Entry, StarkConfig,
    SymbolicExpression, VerifierConstraintFolder,
};

use plonky2::hash::hash_types::RichField;
use plonky2::hash::hashing::PlonkyPermutation;
use plonky2::hash::poseidon2_koalabear::{permute16, Poseidon2KoalaBearHash, Poseidon31Permutation};
use plonky2::iop::ext_target::ExtensionTarget;
use plonky2::iop::target::{BoolTarget, Target};
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use plonky2::plonk::config::{AlgebraicHasher, Poseidon2KoalaBearConfig};


use crate::*;

fn c_pin_header_limb(builder: &mut CircuitBuilder<KoalaBear, D, NHO>, limb: Target, value: u32) {
    const PIN_OFFSET: u32 = 1 << 22;
    let shifted = builder.add_const(limb, KoalaBear::from_canonical_u32(PIN_OFFSET));
    let pinned = builder.constant(KoalaBear::from_canonical_u32(PIN_OFFSET + value));
    builder.connect(shifted, pinned);
}


// Network is decided here from the pinned genesis table, not carried as a free parameter:
// carrying it unchanged would be consistency without a base case.
fn c_pin_network_from_genesis(
    builder: &mut CircuitBuilder<KoalaBear, D, NHO>,
    id_initial: &[Target],
    network: &[Target],
) -> Vec<BoolTarget> {
    use p3_field::AbstractField as _;
    let rows: Vec<(u32, [KoalaBear; 16])> = crate::network_pins::genesis_network_table()
        .into_iter()
        .filter_map(|(n, h)| {
            let id: [u8; 32] = crate::network_pins::dehex(h?).try_into().expect("a 32-byte genesis pin");
            Some((n.network_id(), crate::pipeline::id_groups_kb(&id)))
        })
        .collect();
    assert!(!rows.is_empty(), "no genesis is pinned, so no chain could satisfy the base step");
    crate::network_pins::genesis_network_table_is_well_formed()
        .expect("the genesis table is a consensus constant");
    let one = builder.one();
    let mut sel_sum = builder.zero();
    let (mut net_lo, mut net_hi) = (builder.zero(), builder.zero());
    let mut sels: Vec<BoolTarget> = Vec::with_capacity(rows.len());
    for (net_id, gid) in &rows {
        let sel = builder.add_virtual_bool_target_safe();
        sels.push(sel);
        for g in 0..gid.len() {
            let c = builder.constant(gid[g]);
            let d = builder.sub(id_initial[g], c);
            let t = builder.mul(sel.target, d);
            builder.assert_zero(t);
        }
        sel_sum = builder.add(sel_sum, sel.target);
        let lo = builder.constant(KoalaBear::from_canonical_u32(net_id & 0xffff));
        let hi = builder.constant(KoalaBear::from_canonical_u32(net_id >> 16));
        net_lo = builder.mul_add(sel.target, lo, net_lo);
        net_hi = builder.mul_add(sel.target, hi, net_hi);
    }
    builder.connect(sel_sum, one);
    let d_lo = builder.sub(network[0], net_lo);
    builder.assert_zero(d_lo);
    let d_hi = builder.sub(network[1], net_hi);
    builder.assert_zero(d_hi);
    sels
}

/// Public-input offset of the network block in the classed fold with bridge.
pub const NET_OFF_CLASSED: usize = 2 * 12 + 2 * 16 + 16 + 1 + 2 * 12 + 4 * 12 + 4;
/// Public-input offset of the network block in the classed fold without bridge.
pub const NET_OFF_CLASSED_NO_BRIDGE: usize = 2 * 12 + 2 * 16 + 16 + 1 + 2 * 12 + 4;
/// Public-input offset of the network block in the direct fold.
pub const NET_OFF_DIRECT: usize = 2 * 12 + 2 * 16 + 16 + 1 + 4;
/// Number of public inputs the network block occupies: lo16 and hi16 of the network id.
pub const NET_LIMBS: usize = 2;
pub const HIST_OFF_CLASSED: usize = NET_OFF_CLASSED + NET_LIMBS;
pub const HIST_OFF_CLASSED_NO_BRIDGE: usize = NET_OFF_CLASSED_NO_BRIDGE + NET_LIMBS;
pub const HIST_OFF_DIRECT: usize = NET_OFF_DIRECT + NET_LIMBS;
pub struct CycBlockTargets {
    pub condition: BoolTarget,
    pub inner: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub block: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub block_vd: plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    pub verifier_data_target: plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    pub common: plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
}

/// Targets of the bridge-welded cyclic step, which adds a per-block bridge aggregate.
pub struct CycBridgeTargets {
    pub condition: BoolTarget,
    pub inner: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub block: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub block_vd: plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    pub agg: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub agg_vd: plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    pub verifier_data_target: plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    pub common: plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
}

/// Builds the 12-wide cyclic step that verifies a block and a bridge aggregate and welds them.
#[allow(clippy::too_many_arguments)]
pub fn build_cyclic_ivc_transition_bridge_n12(
    input_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    block_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    agg_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    old_off: usize,
    new_off: usize,
    bind_expiry_height: bool,
    reg_genesis: &[KoalaBear; 12],
    null_genesis: &[KoalaBear; 12],
) -> (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, CycBridgeTargets) {
    const RW: usize = 12;
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let one = builder.one();
    let block = builder.add_virtual_proof_with_pis(block_common);
    let block_vd = builder.add_virtual_verifier_data(block_common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&block, &block_vd, block_common);
    let agg = builder.add_virtual_proof_with_pis(agg_common);
    let agg_vd = builder.add_virtual_verifier_data(agg_common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&agg, &agg_vd, agg_common);
    let old_root: Vec<Target> = block.public_inputs[old_off..old_off + RW].to_vec();
    let new_root: Vec<Target> = block.public_inputs[new_off..new_off + RW].to_vec();
    let initial_root: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    builder.register_public_inputs(&initial_root);
    let r_latest: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    for i in 0..RW { builder.connect(r_latest[i], new_root[i]); }
    builder.register_public_inputs(&r_latest);
    let height = builder.add_virtual_public_input();
    let reg_initial: [Target; 12] = core::array::from_fn(|_| builder.add_virtual_target());
    builder.register_public_inputs(&reg_initial);
    let reg_latest: [Target; 12] = core::array::from_fn(|_| builder.add_virtual_target());
    builder.register_public_inputs(&reg_latest);
    let null_initial: [Target; 12] = core::array::from_fn(|_| builder.add_virtual_target());
    builder.register_public_inputs(&null_initial);
    let null_latest: [Target; 12] = core::array::from_fn(|_| builder.add_virtual_target());
    builder.register_public_inputs(&null_latest);
    let bridge_root_pi: [Target; 12] = core::array::from_fn(|_| builder.add_virtual_target());
    builder.register_public_inputs(&bridge_root_pi);

    let mut common = input_common.clone();
    let verifier_data_target = builder.add_verifier_data_public_inputs();
    common.num_public_inputs = builder.num_public_inputs();
    let condition = builder.add_virtual_bool_target_safe();
    let inner = builder.add_virtual_proof_with_pis(&common);
    let inner_initial: Vec<Target> = inner.public_inputs[0..RW].to_vec();
    let inner_latest: Vec<Target> = inner.public_inputs[RW..2 * RW].to_vec();
    let inner_height = inner.public_inputs[2 * RW];
    let bi = 2 * RW + 1;
    let inner_reg_initial: [Target; 12] = core::array::from_fn(|i| inner.public_inputs[bi + i]);
    let inner_reg_latest: [Target; 12] = core::array::from_fn(|i| inner.public_inputs[bi + RW + i]);
    let inner_null_initial: [Target; 12] = core::array::from_fn(|i| inner.public_inputs[bi + 2 * RW + i]);
    let inner_null_latest: [Target; 12] = core::array::from_fn(|i| inner.public_inputs[bi + 3 * RW + i]);
    for i in 0..RW { builder.connect(initial_root[i], inner_initial[i]); }
    for i in 0..RW {
        let diff = builder.sub(inner_latest[i], initial_root[i]);
        let r_in = builder.mul_add(condition.target, diff, initial_root[i]);
        let delta = builder.sub(r_in, old_root[i]);
        builder.assert_zero(delta);
    }
    for i in 0..RW {
        builder.connect(reg_initial[i], inner_reg_initial[i]);
        builder.connect(null_initial[i], inner_null_initial[i]);
    }
    let block_digest: [Target; 12] =
        core::array::from_fn(|i| block.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]);
    let (reg_latest_out, null_latest_out, bridge_root) = c_bridge_fold_weld(
        &mut builder, &c24, &agg.public_inputs, &reg_initial, &null_initial,
        &inner_reg_latest, &inner_null_latest, condition.target, &block_digest, reg_genesis, null_genesis,
    );
    for i in 0..RW {
        builder.connect(reg_latest[i], reg_latest_out[i]);
        builder.connect(null_latest[i], null_latest_out[i]);
        builder.connect(bridge_root_pi[i], bridge_root[i]);
    }
    {
        let pn = specie_prover::air::block_tx24::PI_NETWORK;
        let ph = specie_prover::air::block_tx24::PI_HEIGHT;
        let net = [block.public_inputs[pn], block.public_inputs[pn + 1]];
        crate::gadgets::c_bind_bridge_domain(
            &mut builder,
            &agg.public_inputs,
            &net,
            block.public_inputs[ph],
            block.public_inputs[ph + 1],
            &block_digest,
        );
    }
    let new_height = builder.mul_add(condition.target, inner_height, one);
    builder.connect(height, new_height);
    if bind_expiry_height {
        let two16 = builder.constant(KoalaBear::from_canonical_u32(1 << 16));
        let h_lo = block.public_inputs[specie_prover::air::block_tx24::PI_HEIGHT];
        let h_hi = block.public_inputs[specie_prover::air::block_tx24::PI_HEIGHT + 1];
        let recon = builder.mul_add(h_hi, two16, h_lo);
        builder.connect(recon, new_height);
    }
    force_constant_gate(&mut builder);
    builder.conditionally_verify_cyclic_proof_or_dummy::<C>(condition, &inner, &common).unwrap();
    let (data, _s) = builder.try_build_with_options::<C>(true);
    (data, CycBridgeTargets { condition, inner, block, block_vd, agg, agg_vd, verifier_data_target, common })
}

/// Targets of the two-root cyclic step, one transition proof per reduced-state root.
pub struct CycBlock2Targets {
    pub condition: BoolTarget,
    pub inner: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub block_a: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub block_a_vd: plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    pub block_b: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub block_b_vd: plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    pub verifier_data_target: plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    pub common: plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
}
pub fn build_cyclic_ivc_transition_n12(
    input_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    block_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    old_off: usize,
    new_off: usize,
    bind_expiry_height: bool,
) -> (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, CycBlockTargets) {
    const RW: usize = 12;
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let one = builder.one();
    let block = builder.add_virtual_proof_with_pis(block_common);
    let block_vd = builder.add_virtual_verifier_data(block_common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&block, &block_vd, block_common);
    let old_root: Vec<Target> = block.public_inputs[old_off..old_off + RW].to_vec();
    let new_root: Vec<Target> = block.public_inputs[new_off..new_off + RW].to_vec();
    let initial_root: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    builder.register_public_inputs(&initial_root);
    let r_latest: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    for i in 0..RW { builder.connect(r_latest[i], new_root[i]); }
    builder.register_public_inputs(&r_latest);
    let height = builder.add_virtual_public_input();
    let mut common = input_common.clone();
    let verifier_data_target = builder.add_verifier_data_public_inputs();
    common.num_public_inputs = builder.num_public_inputs();
    let condition = builder.add_virtual_bool_target_safe();
    let inner = builder.add_virtual_proof_with_pis(&common);
    let inner_initial: Vec<Target> = inner.public_inputs[0..RW].to_vec();
    let inner_latest: Vec<Target> = inner.public_inputs[RW..2 * RW].to_vec();
    let inner_height = inner.public_inputs[2 * RW];
    for i in 0..RW { builder.connect(initial_root[i], inner_initial[i]); }
    for i in 0..RW {
        let diff = builder.sub(inner_latest[i], initial_root[i]);
        let r_in = builder.mul_add(condition.target, diff, initial_root[i]);
        let delta = builder.sub(r_in, old_root[i]);
        builder.assert_zero(delta);
    }
    let new_height = builder.mul_add(condition.target, inner_height, one);
    builder.connect(height, new_height);
    if bind_expiry_height {
        let two16 = builder.constant(KoalaBear::from_canonical_u32(1 << 16));
        let h_lo = block.public_inputs[specie_prover::air::block_tx24::PI_HEIGHT];
        let h_hi = block.public_inputs[specie_prover::air::block_tx24::PI_HEIGHT + 1];
        let recon = builder.mul_add(h_hi, two16, h_lo);
        builder.connect(recon, new_height);
    }
    force_constant_gate(&mut builder);
    builder.conditionally_verify_cyclic_proof_or_dummy::<C>(condition, &inner, &common).unwrap();
    let (data, _s) = builder.try_build_with_options::<C>(true);
    (data, CycBlockTargets { condition, inner, block, block_vd, verifier_data_target, common })
}

/// Builds the 12-wide two-root cyclic step over two distinct block commons.
pub fn build_cyclic_ivc_transition2_n12(
    input_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    a_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    b_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    a_old: usize, a_new: usize, b_old: usize, b_new: usize,
) -> (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, CycBlock2Targets) {
    const RW: usize = 12;
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let one = builder.one();

    let block_a = builder.add_virtual_proof_with_pis(a_common);
    let block_a_vd = builder.add_virtual_verifier_data(a_common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&block_a, &block_a_vd, a_common);
    let old_a: Vec<Target> = block_a.public_inputs[a_old..a_old + RW].to_vec();
    let new_a: Vec<Target> = block_a.public_inputs[a_new..a_new + RW].to_vec();

    let block_b = builder.add_virtual_proof_with_pis(b_common);
    let block_b_vd = builder.add_virtual_verifier_data(b_common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&block_b, &block_b_vd, b_common);
    let old_b: Vec<Target> = block_b.public_inputs[b_old..b_old + RW].to_vec();
    let new_b: Vec<Target> = block_b.public_inputs[b_new..b_new + RW].to_vec();

    let initial_a: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    builder.register_public_inputs(&initial_a);
    let latest_a: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    for i in 0..RW { builder.connect(latest_a[i], new_a[i]); }
    builder.register_public_inputs(&latest_a);
    let initial_b: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    builder.register_public_inputs(&initial_b);
    let latest_b: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    for i in 0..RW { builder.connect(latest_b[i], new_b[i]); }
    builder.register_public_inputs(&latest_b);
    let height = builder.add_virtual_public_input();

    let mut common = input_common.clone();
    let verifier_data_target = builder.add_verifier_data_public_inputs();
    common.num_public_inputs = builder.num_public_inputs();

    let condition = builder.add_virtual_bool_target_safe();
    let inner = builder.add_virtual_proof_with_pis(&common);
    let inner_initial_a: Vec<Target> = inner.public_inputs[0..RW].to_vec();
    let inner_latest_a: Vec<Target> = inner.public_inputs[RW..2 * RW].to_vec();
    let inner_initial_b: Vec<Target> = inner.public_inputs[2 * RW..3 * RW].to_vec();
    let inner_latest_b: Vec<Target> = inner.public_inputs[3 * RW..4 * RW].to_vec();
    let inner_height = inner.public_inputs[4 * RW];

    for i in 0..RW {
        builder.connect(initial_a[i], inner_initial_a[i]);
        builder.connect(initial_b[i], inner_initial_b[i]);
        let diff_a = builder.sub(inner_latest_a[i], initial_a[i]);
        let in_a = builder.mul_add(condition.target, diff_a, initial_a[i]);
        let d_a = builder.sub(in_a, old_a[i]);
        builder.assert_zero(d_a);
        let diff_b = builder.sub(inner_latest_b[i], initial_b[i]);
        let in_b = builder.mul_add(condition.target, diff_b, initial_b[i]);
        let d_b = builder.sub(in_b, old_b[i]);
        builder.assert_zero(d_b);
    }
    let new_height = builder.mul_add(condition.target, inner_height, one);
    builder.connect(height, new_height);

    force_constant_gate(&mut builder);
    builder.conditionally_verify_cyclic_proof_or_dummy::<C>(condition, &inner, &common).unwrap();
    let (data, _s) = builder.try_build_with_options::<C>(true);
    (data, CycBlock2Targets { condition, inner, block_a, block_a_vd, block_b, block_b_vd, verifier_data_target, common })
}

pub struct CycCanonDirectTargets {
    pub net_sel: Vec<BoolTarget>,
    pub network: Vec<Target>,
    pub condition: BoolTarget,
    pub inner: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub block: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub block_vd: plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    pub work: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub work_vd: plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    pub pow_words: Vec<Target>,
    pub verifier_data_target: plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    pub common: plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
}
// spec: def:powdigest
/// Builds the direct canonicity step; test and demo only, since its verifier keys are witnessed.
pub fn build_cyclic_ivc_canonicity_direct(
    input_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    block_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    work_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
) -> (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, CycCanonDirectTargets) {
    use specie_prover::header::{DOM_POW, POW_LIMBS, POW_WORDS, PW_OFF_BASEFEE, PW_OFF_BRIDGEROOT, PW_OFF_EXECROOT, PW_OFF_HASHPREV, PW_OFF_RINGROOT, PW_OFF_RULESVERSION, PW_OFF_STATEROOT};
    const RW: usize = 12;
    const GW: usize = 16;
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let one = builder.one();

    let block = builder.add_virtual_proof_with_pis(block_common);
    let block_vd = builder.add_virtual_verifier_data(block_common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&block, &block_vd, block_common);
    let old_root: Vec<Target> = block.public_inputs[0..RW].to_vec();
    let new_root: Vec<Target> = block.public_inputs[RW..2 * RW].to_vec();

    let work = builder.add_virtual_proof_with_pis(work_common);
    let work_vd = builder.add_virtual_verifier_data(work_common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&work, &work_vd, work_common);

    let pow_words: Vec<Target> = (0..POW_WORDS * 12).map(|_| builder.add_virtual_target()).collect();
    let dom = builder.constant(KoalaBear::from_canonical_u32(DOM_POW));
    builder.connect(pow_words[0], dom);
    for i in POW_LIMBS..POW_WORDS * 12 {
        let z = builder.zero();
        builder.connect(pow_words[i], z);
    }
    for i in (1..PW_OFF_STATEROOT).chain(PW_OFF_RULESVERSION..PW_OFF_RINGROOT)
        .chain(PW_OFF_BASEFEE..POW_LIMBS) {
        let _ = builder.split_le(pow_words[i], 16);
    }
    {
        use specie_prover::header::{PW_OFF_RULESVERSION, RULES_VERSION};
        c_pin_header_limb(&mut builder, pow_words[PW_OFF_RULESVERSION], RULES_VERSION & 0xFFFF);
        c_pin_header_limb(&mut builder, pow_words[PW_OFF_RULESVERSION + 1], RULES_VERSION >> 16);
    }
    {
        use specie_prover::header::{FORMAT_VERSION, PW_OFF_NVERSION};
        c_pin_header_limb(&mut builder, pow_words[PW_OFF_NVERSION], FORMAT_VERSION & 0xFFFF);
        c_pin_header_limb(&mut builder, pow_words[PW_OFF_NVERSION + 1], FORMAT_VERSION >> 16);
    }
    const EXEC_OFF: usize = 42;
    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c24);
    let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
    let bridge_root_native = specie_prover::hash::bridge_root_12(&c24, &reg_genesis, &null_genesis, &specie_prover::poseidon2_w24::ZERO12);
    for i in 0..RW {
        builder.connect(pow_words[PW_OFF_STATEROOT + i], new_root[i]);
        builder.connect(pow_words[PW_OFF_EXECROOT + i], block.public_inputs[EXEC_OFF + i]);
        let br = builder.constant(bridge_root_native[i]);
        builder.connect(pow_words[PW_OFF_BRIDGEROOT + i], br);
    }
    for i in 0..4 {
        builder.connect(pow_words[PW_OFF_BASEFEE + i], block.public_inputs[specie_prover::air::block_tx24::PI_FEE + i]);
    }
    let tgt_pi = c_nbits_to_target(
        &mut builder,
        pow_words[specie_prover::header::PW_OFF_NBITS],
        pow_words[specie_prover::header::PW_OFF_NBITS + 1],
    );
    for s in 0..256 {
        builder.connect(tgt_pi[s], work.public_inputs[specie_prover::air::work24::PI_TARGET + s]);
    }
    // spec: def:pow
    let out = c_pow_hash_combiner(&mut builder, &c24, &pow_words);
    let id_groups: Vec<Target> = (0..GW)
        .map(|g| builder.le_sum(out[g / 2][16 * (g % 2)..16 * (g % 2) + 16].iter()))
        .collect();
    let mut eq_run = one;
    let mut lt_acc = builder.zero();
    for s in 0..256 {
        let byte = 31 - s / 8;
        let (w_i, k) = (byte / 4, byte % 4);
        let hb = out[w_i][8 * k + 7 - (s % 8)].target;
        let tb = work.public_inputs[specie_prover::air::work24::PI_TARGET + s];
        let hb_tb = builder.mul(hb, tb);
        let sum = builder.add(hb, tb);
        let two = builder.two();
        let ne = builder.mul_add(two, hb_tb, sum);
        let _ = ne;
        let ne = builder.arithmetic(-KoalaBear::two(), KoalaBear::one(), hb, tb, sum);
        let eq_here = builder.sub(one, ne);
        let not_hb = builder.sub(one, hb);
        let lt_here = builder.mul(not_hb, tb);
        let step_lt = builder.mul(eq_run, lt_here);
        lt_acc = builder.add(lt_acc, step_lt);
        eq_run = builder.mul(eq_run, eq_here);
    }
    let le = builder.add(lt_acc, eq_run);
    builder.assert_one(le); // spec: def:pow

    let initial_root: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    builder.register_public_inputs(&initial_root);
    let r_latest: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    for i in 0..RW { builder.connect(r_latest[i], new_root[i]); }
    builder.register_public_inputs(&r_latest);
    let id_initial: Vec<Target> = (0..GW).map(|_| builder.add_virtual_target()).collect();
    builder.register_public_inputs(&id_initial);
    let id_latest: Vec<Target> = (0..GW).map(|_| builder.add_virtual_target()).collect();
    for g in 0..GW { builder.connect(id_latest[g], id_groups[g]); }
    builder.register_public_inputs(&id_latest);
    let cum_latest: Vec<Target> = (0..GW).map(|_| builder.add_virtual_target()).collect();
    builder.register_public_inputs(&cum_latest);
    let height = builder.add_virtual_public_input();
    let bf_lo_latest = builder.add_virtual_public_input();
    let bf_hi_latest = builder.add_virtual_public_input();
    let pl_latest = builder.add_virtual_public_input();
    let load_latest = builder.add_virtual_public_input();
    let net_off = {
        let off = builder.num_public_inputs();
        assert_eq!(off, NET_OFF_DIRECT,
                   "the network PIs must sit right after the parent base-fee load_latest (direct lane) — the offset table drifted");
        off
    };
    let network: Vec<Target> = (0..NET_LIMBS).map(|_| builder.add_virtual_public_input()).collect();
    #[cfg(feature = "history")]
    let (hist_off, hist_anchor, hist_peaks_latest): (usize, [Target; 12], [[Target; 12]; crate::gadgets::HIST_PEAKS]) = {
        let off = builder.num_public_inputs();
        assert_eq!(off, HIST_OFF_DIRECT, "history PIs must sit right after the network block (direct lane) — the offset table drifted");
        let anchor: [Target; 12] = core::array::from_fn(|_| builder.add_virtual_public_input());
        let peaks: [[Target; 12]; crate::gadgets::HIST_PEAKS] =
            core::array::from_fn(|_| core::array::from_fn(|_| builder.add_virtual_public_input()));
        (off, anchor, peaks)
    };

    let mut common = input_common.clone();
    let verifier_data_target = builder.add_verifier_data_public_inputs();
    common.num_public_inputs = builder.num_public_inputs();

    let condition = builder.add_virtual_bool_target_safe();
    let inner = builder.add_virtual_proof_with_pis(&common);
    let inner_initial: Vec<Target> = inner.public_inputs[0..RW].to_vec();
    let inner_latest: Vec<Target> = inner.public_inputs[RW..2 * RW].to_vec();
    let inner_id_initial: Vec<Target> = inner.public_inputs[2 * RW..2 * RW + GW].to_vec();
    let inner_id_latest: Vec<Target> = inner.public_inputs[2 * RW + GW..2 * RW + 2 * GW].to_vec();
    let inner_cum: Vec<Target> = inner.public_inputs[2 * RW + 2 * GW..2 * RW + 3 * GW].to_vec();
    let inner_height = inner.public_inputs[2 * RW + 3 * GW];
    let bf_off = 2 * RW + 3 * GW + 1;
    let inner_bf_lo = inner.public_inputs[bf_off];
    let inner_bf_hi = inner.public_inputs[bf_off + 1];
    let inner_pl = inner.public_inputs[bf_off + 2];
    let inner_load = inner.public_inputs[bf_off + 3];

    for i in 0..RW {
        builder.connect(initial_root[i], inner_initial[i]);
        let diff = builder.sub(inner_latest[i], initial_root[i]);
        let r_in = builder.mul_add(condition.target, diff, initial_root[i]);
        let delta = builder.sub(r_in, old_root[i]);
        builder.assert_zero(delta);
    }
    for g in 0..GW {
        builder.connect(id_initial[g], inner_id_initial[g]);
        let diff = builder.sub(inner_id_latest[g], id_initial[g]);
        let id_in = builder.mul_add(condition.target, diff, id_initial[g]);
        let delta = builder.sub(id_in, pow_words[PW_OFF_HASHPREV + g]);
        builder.assert_zero(delta);
    }
    let inner_network: Vec<Target> = inner.public_inputs[net_off..net_off + NET_LIMBS].to_vec();
    for l in 0..NET_LIMBS {
        builder.connect(network[l], inner_network[l]);
    }
    let net_sel = c_pin_network_from_genesis(&mut builder, &id_initial, &network);
    for l in 0..NET_LIMBS {
        builder.connect(network[l], block.public_inputs[specie_prover::air::block_tx24::PI_NETWORK + l]);
    }
    let mut carry = builder.zero();
    for g in 0..GW {
        let cum_in = builder.mul(condition.target, inner_cum[g]);
        let s1 = builder.add(cum_in, work.public_inputs[specie_prover::air::work24::PI_WORK + g]);
        let s = builder.add(s1, carry);
        let bits = builder.split_le(s, 17);
        let lo = builder.le_sum(bits[0..16].iter());
        carry = bits[16].target;
        builder.connect(cum_latest[g], lo);
    }
    builder.assert_zero(carry);
    let new_height = builder.mul_add(condition.target, inner_height, one);
    builder.connect(height, new_height);
    #[cfg(feature = "history")]
    {
        use crate::gadgets::{c_hist_append, c_hist_leaf, c_hist_root, c_select12, c_zero12, W12T, HIST_PEAKS};
        let inner_peaks: [W12T; HIST_PEAKS] =
            core::array::from_fn(|s| core::array::from_fn(|i| inner.public_inputs[hist_off + 12 + s * 12 + i]));
        let hbits: [BoolTarget; HIST_PEAKS] = crate::gadgets::c_hist_height_bits(&mut builder, new_height);
        let gid: [Target; 16] = core::array::from_fn(|g| id_initial[g]);
        let leaf0 = c_hist_leaf(&mut builder, &c24, &gid);
        let zero12 = c_zero12(&mut builder);
        let f1: [W12T; HIST_PEAKS] = core::array::from_fn(|s| if s == 0 { leaf0 } else { zero12 });
        let entering: [W12T; HIST_PEAKS] = core::array::from_fn(|s| c_select12(&mut builder, condition, &inner_peaks[s], &f1[s]));
        let lid: [Target; 16] = core::array::from_fn(|g| id_latest[g]);
        let leaf_h = c_hist_leaf(&mut builder, &c24, &lid);
        let exit = c_hist_append(&mut builder, &c24, &entering, &hbits, &leaf_h);
        for s in 0..HIST_PEAKS { for i in 0..12 { builder.connect(hist_peaks_latest[s][i], exit[s][i]); } }
        let one_bits: [BoolTarget; HIST_PEAKS] = core::array::from_fn(|i| builder.constant_bool(i == 0));
        let one_t = builder.one();
        let derived_anchor = c_hist_root(&mut builder, &c24, &f1, &one_bits, one_t);
        for i in 0..12 { builder.connect(hist_anchor[i], derived_anchor[i]); }
    }
    {
        let two16 = builder.constant(KoalaBear::from_canonical_u32(1 << 16));
        let ph = specie_prover::air::block_tx24::PI_HEIGHT;
        let recon = builder.mul_add(block.public_inputs[ph + 1], two16, block.public_inputs[ph]);
        builder.connect(recon, new_height);
    }

    {
        use specie_prover::air::block_tx24::{PI_BLOCK_LOAD, PI_PARENT_BF, PI_PARENT_LD, PI_PARENT_PL, PI_PAYLOAD_LEN};
        use specie_prover::state_machine::BASE_FEE_GENESIS;
        let gen_lo = builder.constant(KoalaBear::from_canonical_u64(BASE_FEE_GENESIS & 0xffff));
        let gen_hi = builder.constant(KoalaBear::from_canonical_u64((BASE_FEE_GENESIS >> 16) & 0xffff));
        let zero = builder.zero();
        let par_lo = builder.select(condition, inner_bf_lo, gen_lo);
        let par_hi = builder.select(condition, inner_bf_hi, gen_hi);
        let par_pl = builder.select(condition, inner_pl, zero);
        let par_ld = builder.select(condition, inner_load, zero);
        builder.connect(block.public_inputs[PI_PARENT_BF], par_lo);
        builder.connect(block.public_inputs[PI_PARENT_BF + 1], par_hi);
        builder.connect(block.public_inputs[PI_PARENT_PL], par_pl);
        builder.connect(block.public_inputs[PI_PARENT_LD], par_ld);
        builder.assert_zero(pow_words[PW_OFF_BASEFEE + 2]);
        builder.assert_zero(pow_words[PW_OFF_BASEFEE + 3]);
        builder.connect(bf_lo_latest, pow_words[PW_OFF_BASEFEE]);
        builder.connect(bf_hi_latest, pow_words[PW_OFF_BASEFEE + 1]);
        builder.connect(pl_latest, block.public_inputs[PI_PAYLOAD_LEN]);
        builder.connect(load_latest, block.public_inputs[PI_BLOCK_LOAD]);
    }

    force_constant_gate(&mut builder);
    builder.conditionally_verify_cyclic_proof_or_dummy::<C>(condition, &inner, &common).unwrap();
    let (data, _s) = builder.try_build_with_options::<C>(true);
    (data, CycCanonDirectTargets { net_sel, network, condition, inner, block, block_vd, work, work_vd, pow_words, verifier_data_target, common })
}

/// The consensus verifier-key set baked into the classed fold, one block wrap per class plus work.
pub struct ClassSet {
    pub block_wrap_vds: Vec<plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>>,
    pub work_wrap_vd: plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>,
    pub ring_wrap_vd: plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>,
    pub canonical_preproc: Vec<[KoalaBear; 8]>,
    pub ring_canonical_preproc: [KoalaBear; 8],
}
/// Bridge inputs the classed fold bakes in: aggregate verifier key and genesis roots.
pub struct BridgeClassedInputs<'a> {
    pub agg_common: &'a plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    pub agg_vd: &'a plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>,
    pub reg_genesis: [KoalaBear; 12],
    pub null_genesis: [KoalaBear; 12],
}
pub struct BenchRingTargets { pub statement: Vec<Target>, pub siblings: Vec<Target> }
impl BenchRingTargets {
    pub fn statement(&self) -> &[Target] { &self.statement }
}

pub struct CycCanonClassedTargets {
    pub condition: BoolTarget,
    pub inner: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub bridge_agg: Option<plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>>,
    pub ring: BenchRingTargets,
    pub q_initial: Vec<Target>,
    pub class_sel: Vec<BoolTarget>,
    pub net_sel: Vec<BoolTarget>,
    pub network: Vec<Target>,
    pub class_blocks: Vec<plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>>,
    pub work: crate::work_inline_lab::WorkTargets,
    pub pow_words: Vec<Target>,
    pub verifier_data_target: plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    pub common: plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
}
pub fn lab_selected_block_key(
    builder: &mut CircuitBuilder<KoalaBear, D, NHO>,
    selectors: &[BoolTarget],
    keys: &[plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>],
) -> plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO> {
    assert_eq!(selectors.len(), keys.len(), "one selector per baked class key");
    let mut chosen = builder.constant_verifier_data::<C>(&keys[0]);
    for (&sel, key) in selectors.iter().zip(keys).skip(1) {
        let other = builder.constant_verifier_data::<C>(key);
        assert_eq!(
            chosen.constants_sigmas_cap.0.len(),
            other.constants_sigmas_cap.0.len(),
            "class keys disagree on cap height — a zip would silently mux only the shared prefix",
        );
        for (dst, src) in chosen.constants_sigmas_cap.0.iter_mut().zip(other.constants_sigmas_cap.0.iter()) {
            for (x, y) in dst.elements.iter_mut().zip(src.elements.iter()) {
                *x = builder.select(sel, *y, *x);
            }
        }
        for (x, y) in chosen.circuit_digest.elements.iter_mut().zip(other.circuit_digest.elements.iter()) {
            *x = builder.select(sel, *y, *x);
        }
    }
    chosen
}

/// Builds the production canonicity step with baked class keys and one-hot class selection.
pub fn build_cyclic_ivc_canonicity_classed(
    input_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    class_commons: &[plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>],
    _work_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    _ring_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    class_set: &ClassSet,
    ring_depth: usize,
    bridge: Option<&BridgeClassedInputs>,
) -> (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, CycCanonClassedTargets) {
    use specie_prover::header::{DOM_POW, POW_LIMBS, POW_WORDS, PW_OFF_BASEFEE, PW_OFF_BRIDGEROOT, PW_OFF_EXECROOT, PW_OFF_HASHPREV, PW_OFF_RINGROOT, PW_OFF_RULESVERSION, PW_OFF_STATEROOT};
    const RW: usize = 12;
    const GW: usize = 16;
    assert_eq!(class_commons.len(), class_set.block_wrap_vds.len(), "one common per class VK");
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let one = builder.one();

    let mut class_sel: Vec<BoolTarget> = Vec::with_capacity(class_commons.len());
    let mut class_blocks = Vec::with_capacity(class_commons.len());
    {
        assert!(
            class_commons.iter().all(|c| c == &class_commons[0]),
            "the selected class keys must share common circuit data",
        );
        class_sel.extend((0..class_commons.len()).map(|_| builder.add_virtual_bool_target_safe()));
        let chosen = lab_selected_block_key(&mut builder, &class_sel, &class_set.block_wrap_vds);
        let p = builder.add_virtual_proof_with_pis(&class_commons[0]);
        builder.verify_proof::<C>(&p, &chosen, &class_commons[0]);
        class_blocks.resize(class_commons.len(), p);
    }
    let mut sel_sum = builder.zero();
    for s in &class_sel {
        sel_sum = builder.add(sel_sum, s.target);
    }
    builder.connect(sel_sum, one);
    let mut old_root: Vec<Target> = Vec::with_capacity(RW);
    let mut new_root: Vec<Target> = Vec::with_capacity(RW);
    for j in 0..2 * RW {
        let mut acc = builder.zero();
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(s.target, p.public_inputs[j], acc);
        }
        if j < RW { old_root.push(acc) } else { new_root.push(acc) }
    }
    let blk_payload_len = {
        let mut acc = builder.zero();
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(s.target, p.public_inputs[specie_prover::air::block_tx24::PI_PAYLOAD_LEN], acc);
        }
        acc
    };
    let blk_block_load = {
        let mut acc = builder.zero();
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(s.target, p.public_inputs[specie_prover::air::block_tx24::PI_BLOCK_LOAD], acc);
        }
        acc
    };
    let blk_parent_bf_lo = {
        let mut acc = builder.zero();
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(s.target, p.public_inputs[specie_prover::air::block_tx24::PI_PARENT_BF], acc);
        }
        acc
    };
    let blk_parent_bf_hi = {
        let mut acc = builder.zero();
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(s.target, p.public_inputs[specie_prover::air::block_tx24::PI_PARENT_BF + 1], acc);
        }
        acc
    };
    let blk_parent_pl = {
        let mut acc = builder.zero();
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(s.target, p.public_inputs[specie_prover::air::block_tx24::PI_PARENT_PL], acc);
        }
        acc
    };
    let blk_parent_ld = {
        let mut acc = builder.zero();
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(s.target, p.public_inputs[specie_prover::air::block_tx24::PI_PARENT_LD], acc);
        }
        acc
    };
    let ccb_off = 2 * RW + 2;
    let mut ccb: Vec<Target> = Vec::with_capacity(RW);
    for j in 0..RW {
        let mut acc = builder.zero();
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(s.target, p.public_inputs[ccb_off + j], acc);
        }
        ccb.push(acc);
    }
    let ccb1_off = specie_prover::air::block_tx24::PI_CCB1;
    let has2_off = specie_prover::air::block_tx24::PI_HAS2;
    let mut ccb1: Vec<Target> = Vec::with_capacity(RW);
    for j in 0..RW {
        let mut acc = builder.zero();
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(s.target, p.public_inputs[ccb1_off + j], acc);
        }
        ccb1.push(acc);
    }
    let mut has2 = builder.zero();
    for (s, p) in class_sel.iter().zip(&class_blocks) {
        has2 = builder.mul_add(s.target, p.public_inputs[has2_off], has2);
    }
    let matured_off = 8 * RW + 10;
    let mut matured_leaf: Vec<Target> = Vec::with_capacity(RW);
    for j in 0..RW {
        let mut acc = builder.zero();
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(s.target, p.public_inputs[matured_off + j], acc);
        }
        matured_leaf.push(acc);
    }
    let mcb1_off = specie_prover::air::block_tx24::PI_MCB1;
    let has2mat_off = specie_prover::air::block_tx24::PI_HAS2MAT;
    let mut mcb1: Vec<Target> = Vec::with_capacity(RW);
    for j in 0..RW {
        let mut acc = builder.zero();
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(s.target, p.public_inputs[mcb1_off + j], acc);
        }
        mcb1.push(acc);
    }
    let mut has2_mat = builder.zero();
    for (s, p) in class_sel.iter().zip(&class_blocks) {
        has2_mat = builder.mul_add(s.target, p.public_inputs[has2mat_off], has2_mat);
    }

    let opdig_off = 3 * RW + 6;
    let mut op_digest: Vec<Target> = Vec::with_capacity(RW);
    for j in 0..RW {
        let mut acc = builder.zero();
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(s.target, p.public_inputs[opdig_off + j], acc);
        }
        op_digest.push(acc);
    }

    let (bridge_agg_target, bridge_block_digest) = if let Some(bi) = bridge {
        let agg = builder.add_virtual_proof_with_pis(bi.agg_common);
        let agg_vd = builder.constant_verifier_data::<C>(bi.agg_vd);
        builder.verify_proof::<C>(&agg, &agg_vd, bi.agg_common);
        let bdig_off = specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST;
        let mut block_digest = [builder.zero(); 12];
        for (j, bd) in block_digest.iter_mut().enumerate() {
            let mut acc = builder.zero();
            for (s, p) in class_sel.iter().zip(&class_blocks) {
                acc = builder.mul_add(s.target, p.public_inputs[bdig_off + j], acc);
            }
            *bd = acc;
        }
        (Some(agg), Some(block_digest))
    } else {
        (None, None)
    };

    for k in 0..8 {
        let mut sel_witnessed = builder.zero();
        let mut sel_canonical = builder.zero();
        for (i, (s, p)) in class_sel.iter().zip(&class_blocks).enumerate() {
            let off = p.public_inputs.len() - 8;
            sel_witnessed = builder.mul_add(s.target, p.public_inputs[off + k], sel_witnessed);
            let cst = builder.constant(class_set.canonical_preproc[i][k]);
            sel_canonical = builder.mul_add(s.target, cst, sel_canonical);
        }
        builder.connect(sel_witnessed, sel_canonical);
    }

    let work = crate::work_inline_lab::direct(&mut builder);

    let ring = {
        let statement = builder.add_virtual_targets(4 * RW + 1);
        let siblings = builder.add_virtual_targets(RW * ring_depth);
        let bits = builder.split_le(statement[4 * RW], ring_depth);
        let mut old: [Target; RW] = statement[..RW].try_into().unwrap();
        let mut new: [Target; RW] = statement[RW..2 * RW].try_into().unwrap();
        for (bit, sibling) in bits.iter().zip(siblings.chunks_exact(RW)) {
            for node in [&mut old, &mut new] {
                let input = std::array::from_fn(|j| {
                    let k = j % RW;
                    if j < RW { builder.select(*bit, sibling[k], node[k]) }
                    else { builder.select(*bit, node[k], sibling[k]) }
                });
                *node = crate::gadgets::c_perm24(&mut builder, &c24, input);
            }
        }
        for i in 0..RW {
            builder.connect(old[i], statement[2 * RW + i]);
            builder.connect(new[i], statement[3 * RW + i]);
        }
        BenchRingTargets { statement, siblings }
    };
    let ring_leaf_old: Vec<Target> = ring.statement()[0..RW].to_vec();
    let ring_leaf_new: Vec<Target> = ring.statement()[RW..2 * RW].to_vec();
    let ring_q: Vec<Target> = ring.statement()[2 * RW..3 * RW].to_vec();
    let ring_q_new: Vec<Target> = ring.statement()[3 * RW..4 * RW].to_vec();
    let ccb1_masked: Vec<Target> = (0..RW).map(|i| builder.mul(has2, ccb1[i])).collect();
    let two_in: [Target; 24] =
        core::array::from_fn(|i| if i < RW { ccb[i] } else { ccb1_masked[i - RW] });
    let leaf_new_fold = c_perm24(&mut builder, &c24, two_in);
    let mcb1_masked: Vec<Target> = (0..RW).map(|i| builder.mul(has2_mat, mcb1[i])).collect();
    let two_in_mat: [Target; 24] =
        core::array::from_fn(|i| if i < RW { matured_leaf[i] } else { mcb1_masked[i - RW] });
    let leaf_old_fold = c_perm24(&mut builder, &c24, two_in_mat);
    for i in 0..RW {
        builder.connect(ring_leaf_new[i], leaf_new_fold[i]);
        builder.connect(ring_leaf_old[i], leaf_old_fold[i]);
    }

    let pow_words: Vec<Target> = (0..POW_WORDS * 12).map(|_| builder.add_virtual_target()).collect();
    let dom = builder.constant(KoalaBear::from_canonical_u32(DOM_POW));
    builder.connect(pow_words[0], dom);
    for i in POW_LIMBS..POW_WORDS * 12 {
        let z = builder.zero();
        builder.connect(pow_words[i], z);
    }
    for i in (1..PW_OFF_STATEROOT).chain(PW_OFF_RULESVERSION..PW_OFF_RINGROOT)
        .chain(PW_OFF_BASEFEE..POW_LIMBS) {
        let _ = builder.split_le(pow_words[i], 16);
    }
    {
        use specie_prover::header::{PW_OFF_RULESVERSION, RULES_VERSION};
        c_pin_header_limb(&mut builder, pow_words[PW_OFF_RULESVERSION], RULES_VERSION & 0xFFFF);
        c_pin_header_limb(&mut builder, pow_words[PW_OFF_RULESVERSION + 1], RULES_VERSION >> 16);
    }
    {
        use specie_prover::header::{FORMAT_VERSION, PW_OFF_NVERSION};
        c_pin_header_limb(&mut builder, pow_words[PW_OFF_NVERSION], FORMAT_VERSION & 0xFFFF);
        c_pin_header_limb(&mut builder, pow_words[PW_OFF_NVERSION + 1], FORMAT_VERSION >> 16);
    }
    for i in 0..RW {
        builder.connect(pow_words[PW_OFF_STATEROOT + i], new_root[i]);
        builder.connect(pow_words[PW_OFF_RINGROOT + i], ring_q_new[i]);
        builder.connect(pow_words[PW_OFF_EXECROOT + i], op_digest[i]);
        if bridge.is_none() {
            let z = builder.zero();
            builder.connect(pow_words[PW_OFF_BRIDGEROOT + i], z);
        }
    }
    let base_fee_off = specie_prover::air::block_tx24::PI_FEE;
    for i in 0..4 {
        let mut acc = builder.zero();
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(s.target, p.public_inputs[base_fee_off + i], acc);
        }
        builder.connect(pow_words[PW_OFF_BASEFEE + i], acc);
    }
    let tgt_pi = c_nbits_to_target(
        &mut builder,
        pow_words[specie_prover::header::PW_OFF_NBITS],
        pow_words[specie_prover::header::PW_OFF_NBITS + 1],
    );
    for s in 0..256 {
        builder.connect(tgt_pi[s], work.statement()[specie_prover::air::work24::PI_TARGET + s]);
    }
    // spec: def:pow
    let out = c_pow_hash_combiner(&mut builder, &c24, &pow_words);
    let id_groups: Vec<Target> = (0..GW)
        .map(|g| builder.le_sum(out[g / 2][16 * (g % 2)..16 * (g % 2) + 16].iter()))
        .collect();
    let mut eq_run = one;
    let mut lt_acc = builder.zero();
    for s in 0..256 {
        let byte = 31 - s / 8;
        let (w_i, k) = (byte / 4, byte % 4);
        let hb = out[w_i][8 * k + 7 - (s % 8)].target;
        let tb = work.statement()[specie_prover::air::work24::PI_TARGET + s];
        // This multiplication is part of the pinned circuit layout.
        builder.mul(hb, tb);
        let sum = builder.add(hb, tb);
        let ne = builder.arithmetic(-KoalaBear::two(), KoalaBear::one(), hb, tb, sum);
        let eq_here = builder.sub(one, ne);
        let not_hb = builder.sub(one, hb);
        let lt_here = builder.mul(not_hb, tb);
        let step_lt = builder.mul(eq_run, lt_here);
        lt_acc = builder.add(lt_acc, step_lt);
        eq_run = builder.mul(eq_run, eq_here);
    }
    let le = builder.add(lt_acc, eq_run);
    builder.assert_one(le); // spec: def:pow

    let initial_root: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    builder.register_public_inputs(&initial_root);
    let r_latest: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    for i in 0..RW { builder.connect(r_latest[i], new_root[i]); }
    builder.register_public_inputs(&r_latest);
    let id_initial: Vec<Target> = (0..GW).map(|_| builder.add_virtual_target()).collect();
    builder.register_public_inputs(&id_initial);
    let id_latest: Vec<Target> = (0..GW).map(|_| builder.add_virtual_target()).collect();
    for g in 0..GW { builder.connect(id_latest[g], id_groups[g]); }
    builder.register_public_inputs(&id_latest);
    let cum_latest: Vec<Target> = (0..GW).map(|_| builder.add_virtual_target()).collect();
    builder.register_public_inputs(&cum_latest);
    let height = builder.add_virtual_public_input();
    let q_initial: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    builder.register_public_inputs(&q_initial);
    {
        let q_genesis = specie_prover::ring_w24::q_genesis_at(&c24, ring_depth);
        for i in 0..RW {
            let g = builder.constant(q_genesis[i]);
            let d = builder.sub(q_initial[i], g);
            builder.assert_zero(d);
        }
    }
    let q_latest: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
    for i in 0..RW { builder.connect(q_latest[i], ring_q_new[i]); }
    builder.register_public_inputs(&q_latest);

    let bridge_carried: Option<([Target; 12], [Target; 12], [Target; 12], [Target; 12])> = if bridge.is_some() {
        let reg_initial: [Target; 12] = core::array::from_fn(|_| builder.add_virtual_target());
        builder.register_public_inputs(&reg_initial);
        let reg_latest: [Target; 12] = core::array::from_fn(|_| builder.add_virtual_target());
        builder.register_public_inputs(&reg_latest);
        let null_initial: [Target; 12] = core::array::from_fn(|_| builder.add_virtual_target());
        builder.register_public_inputs(&null_initial);
        let null_latest: [Target; 12] = core::array::from_fn(|_| builder.add_virtual_target());
        builder.register_public_inputs(&null_latest);
        Some((reg_initial, reg_latest, null_initial, null_latest))
    } else {
        None
    };

    let bf_lo_latest = builder.add_virtual_public_input();
    let bf_hi_latest = builder.add_virtual_public_input();
    let pl_latest = builder.add_virtual_public_input();
    let load_latest = builder.add_virtual_public_input();
    let net_off = {
        let off = builder.num_public_inputs();
        assert_eq!(off, if bridge.is_some() { NET_OFF_CLASSED } else { NET_OFF_CLASSED_NO_BRIDGE },
                   "the network PIs must sit right after the parent base-fee load_latest (classed lane) — the offset table drifted");
        off
    };
    let network: Vec<Target> = (0..NET_LIMBS).map(|_| builder.add_virtual_public_input()).collect();
    #[cfg(feature = "history")]
    let (hist_off, hist_anchor, hist_peaks_latest): (usize, [Target; 12], [[Target; 12]; crate::gadgets::HIST_PEAKS]) = {
        let off = builder.num_public_inputs();
        assert_eq!(off, if bridge.is_some() { HIST_OFF_CLASSED } else { HIST_OFF_CLASSED_NO_BRIDGE }, "history PIs must sit right after the network block (classed lane) — the offset table drifted");
        let anchor: [Target; 12] = core::array::from_fn(|_| builder.add_virtual_public_input());
        let peaks: [[Target; 12]; crate::gadgets::HIST_PEAKS] =
            core::array::from_fn(|_| core::array::from_fn(|_| builder.add_virtual_public_input()));
        (off, anchor, peaks)
    };

    let mut common = input_common.clone();
    let verifier_data_target = builder.add_verifier_data_public_inputs();
    common.num_public_inputs = builder.num_public_inputs();

    let condition = builder.add_virtual_bool_target_safe();
    let inner = builder.add_virtual_proof_with_pis(&common);
    let inner_initial: Vec<Target> = inner.public_inputs[0..RW].to_vec();
    let inner_latest: Vec<Target> = inner.public_inputs[RW..2 * RW].to_vec();
    let inner_id_initial: Vec<Target> = inner.public_inputs[2 * RW..2 * RW + GW].to_vec();
    let inner_id_latest: Vec<Target> = inner.public_inputs[2 * RW + GW..2 * RW + 2 * GW].to_vec();
    let inner_cum: Vec<Target> = inner.public_inputs[2 * RW + 2 * GW..2 * RW + 3 * GW].to_vec();
    let inner_height = inner.public_inputs[2 * RW + 3 * GW];
    let qi_off = 2 * RW + 3 * GW + 1;
    let inner_q_initial: Vec<Target> = inner.public_inputs[qi_off..qi_off + RW].to_vec();
    let inner_q_latest: Vec<Target> = inner.public_inputs[qi_off + RW..qi_off + 2 * RW].to_vec();

    for i in 0..RW {
        builder.connect(initial_root[i], inner_initial[i]);
        let diff = builder.sub(inner_latest[i], initial_root[i]);
        let r_in = builder.mul_add(condition.target, diff, initial_root[i]);
        let delta = builder.sub(r_in, old_root[i]);
        builder.assert_zero(delta);
    }
    for i in 0..RW {
        builder.connect(q_initial[i], inner_q_initial[i]);
        let diff = builder.sub(inner_q_latest[i], q_initial[i]);
        let q_in = builder.mul_add(condition.target, diff, q_initial[i]);
        let delta = builder.sub(q_in, ring_q[i]);
        builder.assert_zero(delta);
    }
    for g in 0..GW {
        builder.connect(id_initial[g], inner_id_initial[g]);
        let diff = builder.sub(inner_id_latest[g], id_initial[g]);
        let id_in = builder.mul_add(condition.target, diff, id_initial[g]);
        let delta = builder.sub(id_in, pow_words[PW_OFF_HASHPREV + g]);
        builder.assert_zero(delta);
    }
    let inner_network: Vec<Target> = inner.public_inputs[net_off..net_off + NET_LIMBS].to_vec();
    for l in 0..NET_LIMBS {
        builder.connect(network[l], inner_network[l]);
    }
    let net_sel = c_pin_network_from_genesis(&mut builder, &id_initial, &network);
    for l in 0..NET_LIMBS {
        let mut acc = builder.zero();
        for (sel, p) in class_sel.iter().zip(&class_blocks) {
            acc = builder.mul_add(sel.target, p.public_inputs[specie_prover::air::block_tx24::PI_NETWORK + l], acc);
        }
        builder.connect(network[l], acc);
    }
    let mut carry = builder.zero();
    for g in 0..GW {
        let cum_in = builder.mul(condition.target, inner_cum[g]);
        let s1 = builder.add(cum_in, work.statement()[specie_prover::air::work24::PI_WORK + g]);
        let s = builder.add(s1, carry);
        let bits = builder.split_le(s, 17);
        let lo = builder.le_sum(bits[0..16].iter());
        carry = bits[16].target;
        builder.connect(cum_latest[g], lo);
    }
    builder.assert_zero(carry);
    let new_height = builder.mul_add(condition.target, inner_height, one);
    builder.connect(height, new_height);
    #[cfg(feature = "history")]
    {
        use crate::gadgets::{c_hist_append, c_hist_leaf, c_hist_root, c_select12, c_zero12, W12T, HIST_PEAKS};
        let inner_peaks: [W12T; HIST_PEAKS] =
            core::array::from_fn(|s| core::array::from_fn(|i| inner.public_inputs[hist_off + 12 + s * 12 + i]));
        let hbits: [BoolTarget; HIST_PEAKS] = crate::gadgets::c_hist_height_bits(&mut builder, new_height);
        let gid: [Target; 16] = core::array::from_fn(|g| id_initial[g]);
        let leaf0 = c_hist_leaf(&mut builder, &c24, &gid);
        let zero12 = c_zero12(&mut builder);
        let f1: [W12T; HIST_PEAKS] = core::array::from_fn(|s| if s == 0 { leaf0 } else { zero12 });
        let entering: [W12T; HIST_PEAKS] = core::array::from_fn(|s| c_select12(&mut builder, condition, &inner_peaks[s], &f1[s]));
        let lid: [Target; 16] = core::array::from_fn(|g| id_latest[g]);
        let leaf_h = c_hist_leaf(&mut builder, &c24, &lid);
        let exit = c_hist_append(&mut builder, &c24, &entering, &hbits, &leaf_h);
        for s in 0..HIST_PEAKS { for i in 0..12 { builder.connect(hist_peaks_latest[s][i], exit[s][i]); } }
        let one_bits: [BoolTarget; HIST_PEAKS] = core::array::from_fn(|i| builder.constant_bool(i == 0));
        let one_t = builder.one();
        let derived_anchor = c_hist_root(&mut builder, &c24, &f1, &one_bits, one_t);
        for i in 0..12 { builder.connect(hist_anchor[i], derived_anchor[i]); }
    }
    let hcanon_bits = crate::gadgets::c_canonical_msg_word(&mut builder, new_height);
    {
        let ring_slot = ring.statement()[4 * RW];
        let slot_expected = builder.le_sum(hcanon_bits[0..ring_depth].iter());
        builder.connect(ring_slot, slot_expected);
    }
    {
        let ph = specie_prover::air::block_tx24::PI_HEIGHT;
        let (mut h_lo, mut h_hi) = (builder.zero(), builder.zero());
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            h_lo = builder.mul_add(s.target, p.public_inputs[ph], h_lo);
            h_hi = builder.mul_add(s.target, p.public_inputs[ph + 1], h_hi);
        }
        crate::gadgets::c_bind_height_limbs(&mut builder, &hcanon_bits, h_lo, h_hi);
    }

    if let (Some(bi), Some((reg_initial, reg_latest, null_initial, null_latest)), Some(agg), Some(block_digest)) =
        (bridge, bridge_carried, bridge_agg_target.as_ref(), bridge_block_digest)
    {
        let bo = qi_off + 2 * RW;
        let inner_reg_initial: [Target; 12] = core::array::from_fn(|i| inner.public_inputs[bo + i]);
        let inner_reg_latest: [Target; 12] = core::array::from_fn(|i| inner.public_inputs[bo + RW + i]);
        let inner_null_initial: [Target; 12] = core::array::from_fn(|i| inner.public_inputs[bo + 2 * RW + i]);
        let inner_null_latest: [Target; 12] = core::array::from_fn(|i| inner.public_inputs[bo + 3 * RW + i]);
        for i in 0..RW {
            builder.connect(reg_initial[i], inner_reg_initial[i]);
            builder.connect(null_initial[i], inner_null_initial[i]);
        }
        let (reg_latest_out, null_latest_out, bridge_root) = c_bridge_fold_weld(
            &mut builder, &c24, &agg.public_inputs, &reg_initial, &null_initial,
            &inner_reg_latest, &inner_null_latest, condition.target, &block_digest, &bi.reg_genesis, &bi.null_genesis,
        );
        for i in 0..RW {
            builder.connect(reg_latest[i], reg_latest_out[i]);
            builder.connect(null_latest[i], null_latest_out[i]);
            builder.connect(pow_words[PW_OFF_BRIDGEROOT + i], bridge_root[i]);
        }
        let ph = specie_prover::air::block_tx24::PI_HEIGHT;
        let (mut h_lo, mut h_hi) = (builder.zero(), builder.zero());
        for (s, p) in class_sel.iter().zip(&class_blocks) {
            h_lo = builder.mul_add(s.target, p.public_inputs[ph], h_lo);
            h_hi = builder.mul_add(s.target, p.public_inputs[ph + 1], h_hi);
        }
        crate::gadgets::c_bind_bridge_domain(
            &mut builder,
            &agg.public_inputs,
            &network,
            h_lo,
            h_hi,
            &block_digest,
        );
    }

    {
        use specie_prover::state_machine::BASE_FEE_GENESIS;
        let bf_inner_off = if bridge.is_some() { qi_off + 6 * RW } else { qi_off + 2 * RW };
        let inner_bf_lo = inner.public_inputs[bf_inner_off];
        let inner_bf_hi = inner.public_inputs[bf_inner_off + 1];
        let inner_pl = inner.public_inputs[bf_inner_off + 2];
        let inner_load = inner.public_inputs[bf_inner_off + 3];
        let gen_lo = builder.constant(KoalaBear::from_canonical_u64(BASE_FEE_GENESIS & 0xffff));
        let gen_hi = builder.constant(KoalaBear::from_canonical_u64((BASE_FEE_GENESIS >> 16) & 0xffff));
        let zero = builder.zero();
        let par_lo = builder.select(condition, inner_bf_lo, gen_lo);
        let par_hi = builder.select(condition, inner_bf_hi, gen_hi);
        let par_pl = builder.select(condition, inner_pl, zero);
        let par_ld = builder.select(condition, inner_load, zero);
        builder.connect(blk_parent_bf_lo, par_lo);
        builder.connect(blk_parent_bf_hi, par_hi);
        builder.connect(blk_parent_pl, par_pl);
        builder.connect(blk_parent_ld, par_ld);
        builder.assert_zero(pow_words[PW_OFF_BASEFEE + 2]);
        builder.assert_zero(pow_words[PW_OFF_BASEFEE + 3]);
        builder.connect(bf_lo_latest, pow_words[PW_OFF_BASEFEE]);
        builder.connect(bf_hi_latest, pow_words[PW_OFF_BASEFEE + 1]);
        builder.connect(pl_latest, blk_payload_len);
        builder.connect(load_latest, blk_block_load);
    }

    force_constant_gate(&mut builder);
    builder.conditionally_verify_cyclic_proof_or_dummy::<C>(condition, &inner, &common).unwrap();
    let rows = builder.num_gates();
    let (data, _s) = builder.try_build_with_options::<C>(true);
    {
        const MAX_DEGREE_BITS: usize = 17;
        let bits = data.common.degree_bits();
        let padded = 1usize << bits;
        let headroom = padded.saturating_sub(rows);
        eprintln!(
            "FOLD SIZE {rows} rows -> 2^{bits} ({padded}); headroom {headroom} ({:.2}%)",
            100.0 * headroom as f64 / padded as f64,
        );
        assert!(
            bits <= MAX_DEGREE_BITS,
            "the classed fold now pads to 2^{bits}, over the pinned 2^{MAX_DEGREE_BITS}: {rows} rows. \
             Crossing this boundary roughly DOUBLES fold prove cost with nothing failing — re-pin \
             MAX_DEGREE_BITS deliberately, or recover the rows.",
        );
    }
    (data, CycCanonClassedTargets { condition, inner, bridge_agg: bridge_agg_target, ring, q_initial, class_sel, net_sel, network, class_blocks, work, pow_words, verifier_data_target, common })
}
