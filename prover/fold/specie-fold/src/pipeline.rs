//! Wrap and bundle constructors for the canonicity lanes (block_tx24, header_pow24, work24,
//! wots24, registry24, ring24), the permissionless burn-inclusion wrap, and the capacity-class
//! dispatch for mixed-class chains.
//!
//! Each lane builds a native inner STARK proof (`MembershipBundle`), exposes its folded constraint
//! evaluation, and wraps it into a plonky2 proof for the fold circuit. Most items are fixture and
//! bake helpers used by tests, key generation and the prover, including header miners that pin
//! individual header fields so negative tests can exercise each in-circuit weld.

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
    get_log_quotient_degree, get_symbolic_constraints, prove_with_challenger as prove, verify_for_fold as verify, Entry, StarkConfig,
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


pub const RB_DEPTH: usize = 30;
pub const RB_PREP: usize = specie_prover::air::block_tx24::PRE;
pub const RB_EMISSION: u64 = 50;
pub fn fixed_block_air24() -> specie_prover::air::block_tx24::BlockAir {
    use specie_prover::air::block_tx24::{BlockAir as BA24, Op as O24};
    BA24 { c: specie_prover::poseidon2_w24::Consts24::frozen(), depth: 30, segs: 3,
        ops: vec![O24::CoinbaseInsert, O24::InputDelete, O24::OutputInsert], economics: true, derive_emission: true, height: 0 }
}
pub fn make_real_block_proof24(seed: u64) -> MembershipBundle {
    use specie_prover::air::block_tx24::{self as pb24, Op as O24, Seg as S24};
    use specie_prover::poseidon2_w24::Consts24 as C24;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL};
    let c = C24::frozen();
    let w = |k: u64| -> [KoalaBear; 12] { core::array::from_fn(|j| KoalaBear::from_canonical_u64(k * 12 + j as u64 + 1 + seed * 977)) };
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a_in = 10_000_001 + seed;
    let sec = specie_prover::state_machine::sec_fee(0, a_in);
    debug_assert!(sec > 0, "the fixture's input must pay a NONZERO security fee");
    let a_out = a_in - rfee - sec;
    let em = EMISSION_INITIAL;
    let segs = vec![
        S24 { op: O24::CoinbaseInsert, amount: em + sec, owner: w(1), salt: pb24::standalone_cb_salt(&c, 0) },
        S24 { op: O24::InputDelete, amount: a_in, owner: w(3), salt: w(4) },
        S24 { op: O24::OutputInsert, amount: a_out, owner: w(5), salt: w(6) },
    ];
    let (trace, r_old, r_new) = pb24::build_trace(&c, 30, em, &segs);
    let depth = trace.height();
    let air = fixed_block_air24();
    let pis = pb24::public_inputs(&c, &r_old, &r_new, em, &segs);
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut ch, &proof, &pis).expect("block_tx24 proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn real_block_tx24_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    use specie_prover::air::block_tx24::BlockAir as BA24;
    let air = fixed_block_air24();
    (
        get_log_quotient_degree::<KoalaBear, BA24>(&air, RB_PREP, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, BA24>(&air, RB_PREP, bundle.pis.len()),
    )
}
pub fn native_folded_block_tx24(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(RowMajorMatrixView::new_row(&ov.trace_local), RowMajorMatrixView::new_row(&ov.trace_next));
    let preprocessed = VerticalPair::new(RowMajorMatrixView::new_row(&ov.preprocessed_local), RowMajorMatrixView::new_row(&ov.preprocessed_next));
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main, preprocessed, public_values: &bundle.pis,
        is_first_row: sels.is_first_row, is_last_row: sels.is_last_row, is_transition: sels.is_transition,
        alpha, accumulator: Challenge2::zero(),
    };
    fixed_block_air24().eval(&mut folder);
    folder.accumulator
}
pub fn wrap_real_block_tx24(
    bundle: &MembershipBundle,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (lqd, cs) = real_block_tx24_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_block_tx24, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let data = bb.build::<C>();
    let proof = data.prove(bpw).expect("real block_tx24 wrap must prove");
    data.verify(proof.clone()).expect("real block_tx24 wrap must verify");
    (data, proof)
}

pub fn registry24_air() -> specie_prover::air::registry_transition24::RegistryTransition24Air {
    specie_prover::air::registry_transition24::RegistryTransition24Air {
        c: specie_prover::poseidon2_w24::Consts24::frozen(),
    }
}
pub fn native_folded_registry24(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(RowMajorMatrixView::new_row(&ov.trace_local), RowMajorMatrixView::new_row(&ov.trace_next));
    let preprocessed = VerticalPair::new(RowMajorMatrixView::new_row(&ov.preprocessed_local), RowMajorMatrixView::new_row(&ov.preprocessed_next));
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main, preprocessed, public_values: &bundle.pis,
        is_first_row: sels.is_first_row, is_last_row: sels.is_last_row, is_transition: sels.is_transition,
        alpha, accumulator: Challenge2::zero(),
    };
    registry24_air().eval(&mut folder);
    folder.accumulator
}
pub fn real_registry24_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    use specie_prover::air::registry_transition24::RegistryTransition24Air as RT;
    let air = registry24_air();
    (
        get_log_quotient_degree::<KoalaBear, RT>(&air, 0, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, RT>(&air, 0, bundle.pis.len()),
    )
}
pub fn wrap_real_registry24(
    bundle: &MembershipBundle,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (lqd, cs) = real_registry24_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_registry24, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let tb = std::time::Instant::now();
    let data = bb.build::<C>();
    let build_s = tb.elapsed().as_secs_f64();
    let tp = std::time::Instant::now();
    let proof = data.prove(bpw).expect("real registry wrap must prove");
    let prove_s = tp.elapsed().as_secs_f64();
    let tv = std::time::Instant::now();
    data.verify(proof.clone()).expect("real registry wrap must verify");
    let verify_s = tv.elapsed().as_secs_f64();
    crate::testkit::log_bridge_subprofile("wrap_real_registry24", data.common.degree_bits(), build_s, prove_s, verify_s);
    (data, proof)
}

// spec: def:chainagg, def:powdigest
pub const HP_NBITS: u32 = 0x207f_ffff;
pub const HP_ROWS: usize = 8;
pub const HP_PIS: usize = specie_prover::air::header_pow24::NUM_PIS;
pub fn fixed_header_pow24_air() -> specie_prover::air::header_pow24::HeaderPow24Air {
    specie_prover::air::header_pow24::HeaderPow24Air {
        c: specie_prover::poseidon2_w24::Consts24::frozen(),
    }
}
pub fn word_bytes12_kb(w: &[KoalaBear]) -> [u8; 48] {
    use p3_field::PrimeField32;
    let mut b = [0u8; 48];
    for i in 0..12 { b[i * 4..i * 4 + 4].copy_from_slice(&w[i].as_canonical_u32().to_le_bytes()); }
    b
}
/// Converts a 32-byte hashPow id to the 16 little-endian 16-bit groups the fold threads.
pub fn id_groups_kb(id: &[u8; 32]) -> [KoalaBear; 16] {
    core::array::from_fn(|g| KoalaBear::from_canonical_u32(id[2 * g] as u32 | (id[2 * g + 1] as u32) << 8))
}
/// Mines a canonicity-chain header over a state root, parent id and execution root.
pub fn mine_canonicity_header(prev_id: [u8; 32], state_root: [u8; 48], execution_root: [u8; 48], seed: u32) -> specie_prover::header::Header {
    mine_canonicity_header_ring(prev_id, state_root, [0u8; 48], execution_root, seed)
}

/// Mines a header with an explicit ring root, as required for any header that gets folded.
pub fn mine_canonicity_header_ring(prev_id: [u8; 32], state_root: [u8; 48], ring_root: [u8; 48], execution_root: [u8; 48], seed: u32) -> specie_prover::header::Header {
    mine_canonicity_header_ring_nbits(prev_id, state_root, ring_root, execution_root, seed, HP_NBITS)
}

/// Mines a ring header at an explicit nBits, to exercise the difficulty-target weld.
pub fn mine_canonicity_header_ring_nbits(prev_id: [u8; 32], state_root: [u8; 48], ring_root: [u8; 48], execution_root: [u8; 48], seed: u32, n_bits: u32) -> specie_prover::header::Header {
    use specie_prover::header::{meets_target, target_from_nbits, Header};
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let target = target_from_nbits(n_bits).expect("n_bits must decode to a canonical target");
    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c24);
    let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
    let bridge_root = word_bytes12_kb(&specie_prover::hash::bridge_root_12(&c24, &reg_genesis, &null_genesis, &specie_prover::poseidon2_w24::ZERO12));
    for nonce in 0..2_000_000u32 {
        let h = Header {
            n_version: 1, hash_prev: prev_id, payload_root: [7u8; 32], n_time: 1_700_000_000 + seed,
            n_bits, n_nonce: nonce, state_root, rules_version: specie_prover::header::RULES_VERSION,
            extra_nonce: 0, ring_root, execution_root,
            bridge_root, base_fee: specie_prover::state_machine::BASE_FEE_GENESIS,
        };
        if meets_target(&h.pow_hash(&c24).unwrap(), &target) { return h; }
    }
    panic!("mining must land within 2M nonces at n_bits={n_bits:#010x}");
}
/// Mines a ring header naming an explicit rules_version, for rule-set pin negatives.
pub fn mine_canonicity_header_ring_rules(prev_id: [u8; 32], state_root: [u8; 48], ring_root: [u8; 48], execution_root: [u8; 48], seed: u32, rules_version: u32) -> specie_prover::header::Header {
    use specie_prover::header::{meets_target, target_from_nbits, Header};
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let target = target_from_nbits(HP_NBITS).expect("n_bits must decode to a canonical target");
    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c24);
    let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
    let bridge_root = word_bytes12_kb(&specie_prover::hash::bridge_root_12(&c24, &reg_genesis, &null_genesis, &specie_prover::poseidon2_w24::ZERO12));
    for nonce in 0..2_000_000u32 {
        let h = Header {
            n_version: 1, hash_prev: prev_id, payload_root: [7u8; 32], n_time: 1_700_000_000 + seed,
            n_bits: HP_NBITS, n_nonce: nonce, state_root, rules_version,
            extra_nonce: 0, ring_root, execution_root, bridge_root, base_fee: specie_prover::state_machine::BASE_FEE_GENESIS,
        };
        if meets_target(&h.pow_hash(&c24).unwrap(), &target) { return h; }
    }
    panic!("mining must land within 2M nonces");
}
/// Mines a ring header with an explicit format version, for format-version pin negatives.
pub fn mine_canonicity_header_ring_nversion(prev_id: [u8; 32], state_root: [u8; 48], ring_root: [u8; 48], execution_root: [u8; 48], seed: u32, n_version: u32) -> specie_prover::header::Header {
    use specie_prover::header::{meets_target, target_from_nbits, Header};
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let target = target_from_nbits(HP_NBITS).expect("n_bits must decode to a canonical target");
    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c24);
    let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
    let bridge_root = word_bytes12_kb(&specie_prover::hash::bridge_root_12(&c24, &reg_genesis, &null_genesis, &specie_prover::poseidon2_w24::ZERO12));
    for nonce in 0..2_000_000u32 {
        let h = Header {
            n_version, hash_prev: prev_id, payload_root: [7u8; 32], n_time: 1_700_000_000 + seed,
            n_bits: HP_NBITS, n_nonce: nonce, state_root, rules_version: specie_prover::header::RULES_VERSION,
            extra_nonce: 0, ring_root, execution_root, bridge_root, base_fee: specie_prover::state_machine::BASE_FEE_GENESIS,
        };
        if meets_target(&h.pow_hash(&c24).unwrap(), &target) { return h; }
    }
    panic!("mining must land within 2M nonces");
}
/// Mines a ring header with an explicit base fee, for chains whose fee departs from genesis.
pub fn mine_canonicity_header_ring_basefee(prev_id: [u8; 32], state_root: [u8; 48], ring_root: [u8; 48], execution_root: [u8; 48], seed: u32, base_fee: u64) -> specie_prover::header::Header {
    use specie_prover::header::{meets_target, target_from_nbits, Header};
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let target = target_from_nbits(HP_NBITS).expect("n_bits must decode to a canonical target");
    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c24);
    let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
    let bridge_root = word_bytes12_kb(&specie_prover::hash::bridge_root_12(&c24, &reg_genesis, &null_genesis, &specie_prover::poseidon2_w24::ZERO12));
    for nonce in 0..2_000_000u32 {
        let h = Header {
            n_version: 1, hash_prev: prev_id, payload_root: [7u8; 32], n_time: 1_700_000_000 + seed,
            n_bits: HP_NBITS, n_nonce: nonce, state_root, rules_version: specie_prover::header::RULES_VERSION,
            extra_nonce: 0, ring_root, execution_root, bridge_root, base_fee,
        };
        if meets_target(&h.pow_hash(&c24).unwrap(), &target) { return h; }
    }
    panic!("mining must land within 2M nonces");
}
/// Mines a header with an explicit base fee, including rule-violating fees for negatives.
pub fn mine_canonicity_header_basefee(prev_id: [u8; 32], state_root: [u8; 48], execution_root: [u8; 48], seed: u32, base_fee: u64) -> specie_prover::header::Header {
    use specie_prover::header::{meets_target, target_from_nbits, Header};
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let target = target_from_nbits(HP_NBITS).expect("n_bits must decode to a canonical target");
    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c24);
    let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
    let bridge_root = word_bytes12_kb(&specie_prover::hash::bridge_root_12(&c24, &reg_genesis, &null_genesis, &specie_prover::poseidon2_w24::ZERO12));
    for nonce in 0..2_000_000u32 {
        let h = Header {
            n_version: 1, hash_prev: prev_id, payload_root: [7u8; 32], n_time: 1_700_000_000 + seed,
            n_bits: HP_NBITS, n_nonce: nonce, state_root, rules_version: specie_prover::header::RULES_VERSION,
            extra_nonce: 0, ring_root: [0u8; 48], execution_root, bridge_root, base_fee,
        };
        if meets_target(&h.pow_hash(&c24).unwrap(), &target) { return h; }
    }
    panic!("mining must land within 2M nonces");
}

/// Mines a ring header with an explicit bridge root for the bridge-root weld.
pub fn mine_canonicity_header_ring_bridge(prev_id: [u8; 32], state_root: [u8; 48], ring_root: [u8; 48], execution_root: [u8; 48], bridge_root: [u8; 48], seed: u32) -> specie_prover::header::Header {
    use specie_prover::header::{meets_target, target_from_nbits, Header};
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let target = target_from_nbits(HP_NBITS).expect("n_bits must decode to a canonical target");
    for nonce in 0..2_000_000u32 {
        let h = Header {
            n_version: 1, hash_prev: prev_id, payload_root: [7u8; 32], n_time: 1_700_000_000 + seed,
            n_bits: HP_NBITS, n_nonce: nonce, state_root, rules_version: specie_prover::header::RULES_VERSION,
            extra_nonce: 0, ring_root, execution_root,
            bridge_root, base_fee: specie_prover::state_machine::BASE_FEE_GENESIS,
        };
        if meets_target(&h.pow_hash(&c24).unwrap(), &target) { return h; }
    }
    panic!("mining must land within 2M nonces (bridge header)");
}
pub fn make_header_pow24_bundle(h: &specie_prover::header::Header) -> MembershipBundle {
    use specie_prover::air::header_pow24 as hp;
    use specie_prover::header::target_from_nbits;
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let target = target_from_nbits(h.n_bits).unwrap();
    let (trace, hash) = hp::build_trace(&c24, h, &target, HP_ROWS).unwrap();
    let pis = hp::public_inputs(&h.pow_words().unwrap(), &target, &hash);
    assert_eq!(pis.len(), HP_PIS);
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &fixed_header_pow24_air(), &mut ch, trace, &pis);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &fixed_header_pow24_air(), &mut ch, &proof, &pis)
        .expect("header_pow24 proof verifies natively under the fold config");
    MembershipBundle { proof, pis, depth: HP_ROWS }
}
pub fn real_header_pow24_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    use specie_prover::air::header_pow24::HeaderPow24Air as HP;
    let air = fixed_header_pow24_air();
    (
        get_log_quotient_degree::<KoalaBear, HP>(&air, 0, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, HP>(&air, 0, bundle.pis.len()),
    )
}
pub fn native_folded_header_pow24(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(RowMajorMatrixView::new_row(&ov.trace_local), RowMajorMatrixView::new_row(&ov.trace_next));
    let preprocessed = VerticalPair::new(RowMajorMatrixView::new_row(&ov.preprocessed_local), RowMajorMatrixView::new_row(&ov.preprocessed_next));
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main, preprocessed, public_values: &bundle.pis,
        is_first_row: sels.is_first_row, is_last_row: sels.is_last_row, is_transition: sels.is_transition,
        alpha, accumulator: Challenge2::zero(),
    };
    fixed_header_pow24_air().eval(&mut folder);
    folder.accumulator
}
pub fn wrap_real_header_pow24(
    bundle: &MembershipBundle,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (lqd, cs) = real_header_pow24_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_header_pow24, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let t_build = Instant::now();
    let data = bb.build::<C>();
    let t_build = t_build.elapsed();
    let t_prove = Instant::now();
    let proof = data.prove(bpw).expect("header_pow24 wrap must prove");
    let t_prove = t_prove.elapsed();
    println!("header_pow24 wrap phase split: build {t_build:?} (one-time) / prove {t_prove:?} (per-block)");
    data.verify(proof.clone()).expect("header_pow24 wrap must verify");
    (data, proof)
}
pub fn make_work24_bundle(n_bits: u32) -> MembershipBundle {
    use specie_prover::air::work24 as wk;
    let target = specie_prover::header::target_from_nbits(n_bits).unwrap();
    let work = specie_prover::mmr::work_from_target(&target);
    let trace = wk::build_trace(&target, &work, HP_ROWS);
    let pis = wk::public_inputs(&target, &work);
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &wk::Work24Air, &mut ch, trace, &pis);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &wk::Work24Air, &mut ch, &proof, &pis)
        .expect("work24 proof verifies natively under the fold config");
    MembershipBundle { proof, pis, depth: HP_ROWS }
}
pub fn real_work24_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    use specie_prover::air::work24::Work24Air as WK;
    (
        get_log_quotient_degree::<KoalaBear, WK>(&WK, 0, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, WK>(&WK, 0, bundle.pis.len()),
    )
}
pub fn native_folded_work24(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(RowMajorMatrixView::new_row(&ov.trace_local), RowMajorMatrixView::new_row(&ov.trace_next));
    let preprocessed = VerticalPair::new(RowMajorMatrixView::new_row(&ov.preprocessed_local), RowMajorMatrixView::new_row(&ov.preprocessed_next));
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main, preprocessed, public_values: &bundle.pis,
        is_first_row: sels.is_first_row, is_last_row: sels.is_last_row, is_transition: sels.is_transition,
        alpha, accumulator: Challenge2::zero(),
    };
    specie_prover::air::work24::Work24Air.eval(&mut folder);
    folder.accumulator
}
pub fn try_wrap_real_work24(
    bundle: &MembershipBundle,
) -> Result<
    (
        plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
        plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    ),
    WrapProveError,
> {
    let (lqd, cs) = real_work24_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_work24, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let data = bb.build::<C>();
    let proof = data.prove(bpw).map_err(|e| {
        if crate::is_transient_prover_err!(e) {
            WrapProveError::Transient
        } else {
            WrapProveError::Failed
        }
    })?;
    data.verify(proof.clone()).map_err(|_| WrapProveError::Failed)?;
    Ok((data, proof))
}
pub fn wrap_real_work24(
    bundle: &MembershipBundle,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    try_wrap_real_work24(bundle).expect("work24 wrap must prove")
}

pub const BURN_ROWS: usize = 2;

/// Returns the designated 8-limb preprocessed commitment of the release envelope.
pub fn release_preproc_commitment() -> [KoalaBear; 8] {
    static D_RELEASE: std::sync::OnceLock<[KoalaBear; 8]> = std::sync::OnceLock::new();
    *D_RELEASE.get_or_init(derive_release_preproc_commitment)
}

fn derive_release_preproc_commitment() -> [KoalaBear; 8] {
    use p3_commit::Pcs;
    let config = make_config2();
    let pcs = <MyConfig2 as p3_uni_stark::StarkGenericConfig>::pcs(&config);
    let domain = <Pcs2 as Pcs<Challenge2, Challenger2>>::natural_domain_for_degree(pcs, BURN_ROWS);
    let dummy = RowMajorMatrix::new(vec![KoalaBear::zero(); BURN_ROWS], 1);
    let (commit, _data) = <Pcs2 as Pcs<Challenge2, Challenger2>>::commit(pcs, vec![(domain, dummy)]);
    commit.into()
}

/// Builds a burn-attestation proof under the fold config as a bundle for wrapping.
pub fn make_burn_bundle(pis: &specie_prover::bridge_verify::BurnPIs) -> MembershipBundle {
    use specie_prover::bridge_verify::{build_trace, BurnAttestAir};
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let air = BurnAttestAir { c: c.clone() };
    let pi_vec = pis.to_pis();
    let trace = build_trace(&c, pis, BURN_ROWS);
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pi_vec);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut ch, &proof, &pi_vec).expect("burn proof verifies under the fold config");
    MembershipBundle { proof, pis: pi_vec, depth: BURN_ROWS }
}

/// Reads the 8-limb preprocessed commitment a burn proof actually carries.
pub fn burn_proof_preproc_commitment(bundle: &MembershipBundle) -> [KoalaBear; 8] {
    bundle.proof.commitments.preprocessed.into()
}

/// Test-only: builds a burn bundle at a chosen power-of-two trace height.
pub fn make_burn_bundle_at_rows(pis: &specie_prover::bridge_verify::BurnPIs, rows: usize) -> MembershipBundle {
    use specie_prover::bridge_verify::{build_trace, BurnAttestAir};
    assert!(rows.is_power_of_two() && rows >= 2, "rows must be a power of two >= 2");
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let air = BurnAttestAir { c: c.clone() };
    let pi_vec = pis.to_pis();
    let trace = build_trace(&c, pis, rows);
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pi_vec);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut ch, &proof, &pi_vec).expect("the burn proof verifies at the chosen height");
    MembershipBundle { proof, pis: pi_vec, depth: rows }
}

/// Burn AIR with a different preprocessed table but the same circuit shape, for pin negatives.
pub struct ForgedTableBurnAir {
    pub inner: specie_prover::bridge_verify::BurnAttestAir,
}
impl<F2: p3_field::Field> BaseAir<F2> for ForgedTableBurnAir {
    fn width(&self) -> usize {
        <specie_prover::bridge_verify::BurnAttestAir as BaseAir<F2>>::width(&self.inner)
    }
    fn preprocessed_trace(&self) -> Option<p3_matrix::dense::RowMajorMatrix<F2>> {
        Some(p3_matrix::dense::RowMajorMatrix::new(vec![F2::one(); BURN_ROWS], 1))
    }
}
impl<AB: AirBuilderWithPublicValues<F = KoalaBear>> Air<AB> for ForgedTableBurnAir
where
    specie_prover::bridge_verify::BurnAttestAir: Air<AB>,
{
    fn eval(&self, builder: &mut AB) {
        self.inner.eval(builder)
    }
}

/// Builds the adversarial bundle described on ForgedTableBurnAir; it verifies under the fold config.
pub fn make_burn_bundle_with_forged_table(pis: &specie_prover::bridge_verify::BurnPIs) -> MembershipBundle {
    use specie_prover::bridge_verify::build_trace;
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let air = ForgedTableBurnAir { inner: specie_prover::bridge_verify::BurnAttestAir { c: c.clone() } };
    let pi_vec = pis.to_pis();
    let trace = build_trace(&c, pis, BURN_ROWS);
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pi_vec);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut ch, &proof, &pi_vec)
        .expect("the forged-table burn proof must itself VERIFY — otherwise it tests nothing");
    MembershipBundle { proof, pis: pi_vec, depth: BURN_ROWS }
}

pub fn real_burn_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    use specie_prover::bridge_verify::BurnAttestAir;
    let air = BurnAttestAir { c: specie_prover::poseidon2_w24::Consts24::frozen() };
    (
        get_log_quotient_degree::<KoalaBear, BurnAttestAir>(&air, 0, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, BurnAttestAir>(&air, 0, bundle.pis.len()),
    )
}

pub fn native_folded_burn(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    use specie_prover::bridge_verify::BurnAttestAir;
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(RowMajorMatrixView::new_row(&ov.trace_local), RowMajorMatrixView::new_row(&ov.trace_next));
    let preprocessed = VerticalPair::new(RowMajorMatrixView::new_row(&ov.preprocessed_local), RowMajorMatrixView::new_row(&ov.preprocessed_next));
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main, preprocessed, public_values: &bundle.pis,
        is_first_row: sels.is_first_row, is_last_row: sels.is_last_row, is_transition: sels.is_transition,
        alpha, accumulator: Challenge2::zero(),
    };
    BurnAttestAir { c: specie_prover::poseidon2_w24::Consts24::frozen() }.eval(&mut folder);
    folder.accumulator
}

/// Wraps a burn-inclusion proof into plonky2 as the reference translator's compact-VK proof.
pub fn wrap_real_burn(
    bundle: &MembershipBundle,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (lqd, cs) = real_burn_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_burn, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let data = bb.build::<C>();
    let proof = data.prove(bpw).expect("burn wrap must prove");
    data.verify(proof.clone()).expect("burn wrap must verify");
    (data, proof)
}


pub const BATCH_BURN_ROWS: usize = specie_prover::bridge_verify::BATCH_BURN_ROWS;

pub fn batch_release_preproc_commitment() -> [KoalaBear; 8] {
    static D_BATCH_RELEASE: std::sync::OnceLock<[KoalaBear; 8]> = std::sync::OnceLock::new();
    *D_BATCH_RELEASE.get_or_init(|| {
        use p3_commit::Pcs;
        let config = make_config2();
        let pcs = <MyConfig2 as p3_uni_stark::StarkGenericConfig>::pcs(&config);
        let domain = <Pcs2 as Pcs<Challenge2, Challenger2>>::natural_domain_for_degree(pcs, BATCH_BURN_ROWS);
        let dummy = RowMajorMatrix::new(vec![KoalaBear::zero(); BATCH_BURN_ROWS], 1);
        let (commit, _data) = <Pcs2 as Pcs<Challenge2, Challenger2>>::commit(pcs, vec![(domain, dummy)]);
        commit.into()
    })
}

pub fn make_batch_burn_bundle(
    chain_id: specie_prover::poseidon2_w24::Word12,
    anchored_head: specie_prover::poseidon2_w24::Word12,
    burn_contract: specie_prover::poseidon2_w24::Word12,
    burns: &[specie_prover::bridge_verify::BatchBurnWitness],
) -> (MembershipBundle, specie_prover::bridge_verify::BatchBurnPIs) {
    use specie_prover::bridge_verify::{build_batch_trace_and_pis, BatchBurnAttestAir};
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let air = BatchBurnAttestAir { c: c.clone() };
    let (trace, pis_struct) = build_batch_trace_and_pis(&c, chain_id, anchored_head, burn_contract, burns);
    let pi_vec = pis_struct.to_pis();
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pi_vec);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut ch, &proof, &pi_vec).expect("batch burn proof verifies under fold config");
    (MembershipBundle { proof, pis: pi_vec, depth: BATCH_BURN_ROWS }, pis_struct)
}

pub struct ForgedTableBatchBurnAir {
    pub inner: specie_prover::bridge_verify::BatchBurnAttestAir,
}
impl<F2: p3_field::Field> BaseAir<F2> for ForgedTableBatchBurnAir {
    fn width(&self) -> usize {
        <specie_prover::bridge_verify::BatchBurnAttestAir as BaseAir<F2>>::width(&self.inner)
    }
    fn preprocessed_trace(&self) -> Option<p3_matrix::dense::RowMajorMatrix<F2>> {
        Some(p3_matrix::dense::RowMajorMatrix::new(vec![F2::one(); BATCH_BURN_ROWS], 1))
    }
}
impl<AB: AirBuilderWithPublicValues<F = KoalaBear>> Air<AB> for ForgedTableBatchBurnAir
where
    specie_prover::bridge_verify::BatchBurnAttestAir: Air<AB>,
{
    fn eval(&self, builder: &mut AB) {
        self.inner.eval(builder)
    }
}

pub fn make_batch_burn_bundle_with_forged_table(
    chain_id: specie_prover::poseidon2_w24::Word12,
    anchored_head: specie_prover::poseidon2_w24::Word12,
    burn_contract: specie_prover::poseidon2_w24::Word12,
    burns: &[specie_prover::bridge_verify::BatchBurnWitness],
) -> (MembershipBundle, specie_prover::bridge_verify::BatchBurnPIs) {
    use specie_prover::bridge_verify::{build_batch_trace_and_pis, BatchBurnAttestAir};
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let air = ForgedTableBatchBurnAir { inner: BatchBurnAttestAir { c: c.clone() } };
    let (trace, pis_struct) = build_batch_trace_and_pis(&c, chain_id, anchored_head, burn_contract, burns);
    let pi_vec = pis_struct.to_pis();
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pi_vec);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut ch, &proof, &pi_vec)
        .expect("forged-table batch burn proof must itself verify");
    (MembershipBundle { proof, pis: pi_vec, depth: BATCH_BURN_ROWS }, pis_struct)
}

pub fn real_batch_burn_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    use specie_prover::bridge_verify::BatchBurnAttestAir;
    let air = BatchBurnAttestAir { c: specie_prover::poseidon2_w24::Consts24::frozen() };
    (
        get_log_quotient_degree::<KoalaBear, BatchBurnAttestAir>(&air, 0, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, BatchBurnAttestAir>(&air, 0, bundle.pis.len()),
    )
}

pub fn native_folded_batch_burn(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    use specie_prover::bridge_verify::BatchBurnAttestAir;
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(RowMajorMatrixView::new_row(&ov.trace_local), RowMajorMatrixView::new_row(&ov.trace_next));
    let preprocessed = VerticalPair::new(RowMajorMatrixView::new_row(&ov.preprocessed_local), RowMajorMatrixView::new_row(&ov.preprocessed_next));
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main, preprocessed, public_values: &bundle.pis,
        is_first_row: sels.is_first_row, is_last_row: sels.is_last_row, is_transition: sels.is_transition,
        alpha, accumulator: Challenge2::zero(),
    };
    BatchBurnAttestAir { c: specie_prover::poseidon2_w24::Consts24::frozen() }.eval(&mut folder);
    folder.accumulator
}

pub fn wrap_real_batch_burn(
    bundle: &MembershipBundle,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (lqd, cs) = real_batch_burn_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_batch_burn, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let data = bb.build::<C>();
    let proof = data.prove(bpw).expect("batch burn wrap must prove");
    data.verify(proof.clone()).expect("batch burn wrap must verify");
    assert_eq!(proof.public_inputs.len(), specie_prover::bridge_verify::BATCH_WRAP_NUM_PIS);
    (data, proof)
}

pub fn wrap_real_batch_burn_cached(
    bundle: &MembershipBundle,
) -> (
    &'static plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    static CACHE: std::sync::OnceLock<plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>> =
        std::sync::OnceLock::new();
    let (lqd, cs) = real_batch_burn_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_batch_burn, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let data = CACHE.get_or_init(|| bb.build::<C>());
    let proof = data.prove(bpw).expect("cached batch burn wrap must prove");
    data.verify(proof.clone()).expect("cached batch burn wrap must verify");
    assert_eq!(proof.public_inputs.len(), specie_prover::bridge_verify::BATCH_WRAP_NUM_PIS);
    (data, proof)
}


pub const BRIDGE_BLOCK_ROWS: usize = specie_prover::air::bridge_block24::TOTAL_ROWS;

pub fn bridge_block_preproc_commitment() -> [KoalaBear; 8] {
    static D_BRIDGE_BLOCK: std::sync::OnceLock<[KoalaBear; 8]> = std::sync::OnceLock::new();
    *D_BRIDGE_BLOCK.get_or_init(|| {
        use p3_commit::Pcs;
        let config = make_config2();
        let pcs = <MyConfig2 as p3_uni_stark::StarkGenericConfig>::pcs(&config);
        let domain = <Pcs2 as Pcs<Challenge2, Challenger2>>::natural_domain_for_degree(pcs, BRIDGE_BLOCK_ROWS);
        let dummy = RowMajorMatrix::new(vec![KoalaBear::zero(); BRIDGE_BLOCK_ROWS], 1);
        let (commit, _data) = <Pcs2 as Pcs<Challenge2, Challenger2>>::commit(pcs, vec![(domain, dummy)]);
        commit.into()
    })
}

pub fn make_bridge_block_bundle(
    w: &specie_prover::air::bridge_block24::BridgeBlockWitness,
) -> Result<(MembershipBundle, specie_prover::air::bridge_block24::BridgeBlockPIs), String> {
    use specie_prover::air::bridge_block24::{build_trace_and_pis, BridgeBlock24Air};
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let air = BridgeBlock24Air { c: c.clone() };
    let (trace, pis_struct) = build_trace_and_pis(&c, w);
    let pi_vec = pis_struct.to_vec();
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pi_vec);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut ch, &proof, &pi_vec)
        .map_err(|e| format!("BridgeBlock24Air STARK verify failed: {e:?}"))?;
    Ok((MembershipBundle { proof, pis: pi_vec, depth: BRIDGE_BLOCK_ROWS }, pis_struct))
}

pub fn real_bridge_block_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    use specie_prover::air::bridge_block24::BridgeBlock24Air;
    let air = BridgeBlock24Air { c: specie_prover::poseidon2_w24::Consts24::frozen() };
    (
        get_log_quotient_degree::<KoalaBear, BridgeBlock24Air>(&air, 0, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, BridgeBlock24Air>(&air, 0, bundle.pis.len()),
    )
}

pub fn native_folded_bridge_block(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    use specie_prover::air::bridge_block24::BridgeBlock24Air;
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(RowMajorMatrixView::new_row(&ov.trace_local), RowMajorMatrixView::new_row(&ov.trace_next));
    let preprocessed = VerticalPair::new(RowMajorMatrixView::new_row(&ov.preprocessed_local), RowMajorMatrixView::new_row(&ov.preprocessed_next));
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main, preprocessed, public_values: &bundle.pis,
        is_first_row: sels.is_first_row, is_last_row: sels.is_last_row, is_transition: sels.is_transition,
        alpha, accumulator: Challenge2::zero(),
    };
    BridgeBlock24Air { c: specie_prover::poseidon2_w24::Consts24::frozen() }.eval(&mut folder);
    folder.accumulator
}

pub fn try_wrap_real_bridge_block_cached(
    bundle: &MembershipBundle,
) -> Result<
    (
        &'static plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
        plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    ),
    String,
> {
    static CACHE: std::sync::OnceLock<plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>> =
        std::sync::OnceLock::new();
    let (lqd, cs) = real_bridge_block_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_bridge_block, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let data = CACHE.get_or_init(|| bb.build::<C>());
    let proof = data.prove(bpw).map_err(|e| {
        if crate::is_transient_prover_err!(e) {
            format!("TRANSIENT: cached BridgeBlock24Air wrap prove error: {e:?}")
        } else {
            format!("cached BridgeBlock24Air wrap prove error: {e:?}")
        }
    })?;
    data.verify(proof.clone())
        .map_err(|e| format!("cached BridgeBlock24Air wrap verify error: {e:?}"))?;
    if proof.public_inputs.len() != specie_prover::air::bridge_block24::NUM_PIS + 8 {
        return Err(format!(
            "cached BridgeBlock24Air wrap PI count mismatch: got {}, want {}",
            proof.public_inputs.len(),
            specie_prover::air::bridge_block24::NUM_PIS + 8
        ));
    }
    Ok((data, proof))
}

pub fn wrap_real_bridge_block_cached(
    bundle: &MembershipBundle,
) -> (
    &'static plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    try_wrap_real_bridge_block_cached(bundle).expect("cached BridgeBlock24Air wrap must prove")
}

pub fn dummy_batch_burn_wrap() -> &'static (
    &'static plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    static DUMMY: std::sync::OnceLock<(
        &'static plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
        plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    )> = std::sync::OnceLock::new();
    DUMMY.get_or_init(|| {
        use specie_prover::bridge_verify::BatchBurnWitness;
        use specie_prover::poseidon2_w24::ZERO12;
        let mut cid = ZERO12;
        cid[0] = KoalaBear::one();
        let burn = BatchBurnWitness::new(specie_prover::state_machine::MIN_LOCK_AMOUNT, cid, cid);
        let (bundle, _) = make_batch_burn_bundle(cid, cid, cid, &[burn]);
        wrap_real_batch_burn_cached(&bundle)
    })
}

pub fn bridge_block_stage1_data() -> &'static plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO> {
    let reg = specie_prover::registry_w24::Registry::seeded();
    let nulls = specie_prover::nullifier_w24::Nullifier::seeded();
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let w = specie_prover::air::bridge_block24::BridgeBlockWitness { height: 0,
        reg_in: reg.root(&c),
        null_in: nulls.root(&c),
        bd_in: specie_prover::poseidon2_w24::ZERO12,
        ops: vec![],
    };
    let (bundle, _) = make_bridge_block_bundle(&w).expect("empty bridge block bundle must build");
    wrap_real_bridge_block_cached(&bundle).0
}

pub struct BridgeBlockUniformCircuit {
    pub data: plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    pub stage1_pt: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub batch_pts: [plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>; 4],
    pub batch_vds: [plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>; 4],
}

pub fn bridge_block_uniform_circuit() -> &'static BridgeBlockUniformCircuit {
    static UNIFORM: std::sync::OnceLock<BridgeBlockUniformCircuit> = std::sync::OnceLock::new();
    UNIFORM.get_or_init(|| {
        use plonky2::plonk::circuit_data::CircuitConfig;
        use specie_prover::air::bridge_block24::{
            pi_batch_off, BATCH_OFF_ACTIVE, BATCH_OFF_ANCHOR, BATCH_OFF_BURN_CONTRACT,
            BATCH_OFF_CHAIN_ID, BATCH_OFF_COUNT, BATCH_OFF_DIGEST, BATCH_OFF_VK_COMMIT,
            MAX_BATCHES, NUM_PIS as BB_STMT_PIS, PI_CORE_COUNT, PI_HEIGHT, PI_NETWORK,
        };
        use specie_prover::bridge_verify::{
            BATCH_NUM_PIS, BATCH_PI_ANCHOR, BATCH_PI_BURN, BATCH_PI_CHAIN, BATCH_PI_COUNT,
            BATCH_PI_DIGEST,
        };

        let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
        let stage1_data = bridge_block_stage1_data();
        let (batch_data, _) = dummy_batch_burn_wrap();
        let batch_common = &batch_data.common;
        let d_bb = bridge_block_preproc_commitment();
        let d_rel = batch_release_preproc_commitment();

        let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());

        let stage1_pt = b.add_virtual_proof_with_pis(&stage1_data.common);
        let stage1_vd = b.constant_verifier_data::<C>(&stage1_data.verifier_only);
        b.verify_proof::<C>(&stage1_pt, &stage1_vd, &stage1_data.common);
        for k in 0..8 {
            let dk = b.constant(d_bb[k]);
            b.connect(stage1_pt.public_inputs[BB_STMT_PIS + k], dk);
        }

        let mut batch_pts_v = Vec::with_capacity(MAX_BATCHES);
        let mut batch_vds_v = Vec::with_capacity(MAX_BATCHES);
        for m in 0..MAX_BATCHES {
            let bp = b.add_virtual_proof_with_pis(batch_common);
            let bvd = b.add_virtual_verifier_data(batch_common.config.fri_config.cap_height);
            b.verify_proof::<C>(&bp, &bvd, batch_common);
            let vk_commit = crate::gadgets::c_vk_commit_field(&mut b, &c24, &bvd);

            for k in 0..8 {
                let dk = b.constant(d_rel[k]);
                b.connect(bp.public_inputs[BATCH_NUM_PIS + k], dk);
            }

            let off = pi_batch_off(m);
            let active = stage1_pt.public_inputs[off + BATCH_OFF_ACTIVE];

            let mut gated_eq = |lhs: Target, rhs: Target| {
                let diff = b.sub(lhs, rhs);
                let prod = b.mul(active, diff);
                b.assert_zero(prod);
            };
            for i in 0..12 {
                gated_eq(vk_commit[i], stage1_pt.public_inputs[off + BATCH_OFF_VK_COMMIT + i]);
                gated_eq(bp.public_inputs[BATCH_PI_CHAIN + i], stage1_pt.public_inputs[off + BATCH_OFF_CHAIN_ID + i]);
                gated_eq(bp.public_inputs[BATCH_PI_ANCHOR + i], stage1_pt.public_inputs[off + BATCH_OFF_ANCHOR + i]);
                gated_eq(bp.public_inputs[BATCH_PI_BURN + i], stage1_pt.public_inputs[off + BATCH_OFF_BURN_CONTRACT + i]);
                gated_eq(bp.public_inputs[BATCH_PI_DIGEST + i], stage1_pt.public_inputs[off + BATCH_OFF_DIGEST + i]);
            }
            gated_eq(bp.public_inputs[BATCH_PI_COUNT], stage1_pt.public_inputs[off + BATCH_OFF_COUNT]);

            batch_pts_v.push(bp);
            batch_vds_v.push(bvd);
        }

        for i in 0..PI_CORE_COUNT {
            b.register_public_input(stage1_pt.public_inputs[i]);
        }
        for i in 0..2 {
            b.register_public_input(stage1_pt.public_inputs[PI_NETWORK + i]);
        }
        for i in 0..2 {
            b.register_public_input(stage1_pt.public_inputs[PI_HEIGHT + i]);
        }

        let data = b.build::<C>();
        BridgeBlockUniformCircuit {
            data,
            stage1_pt,
            batch_pts: batch_pts_v.try_into().ok().expect("4 batch pts"),
            batch_vds: batch_vds_v.try_into().ok().expect("4 batch vds"),
        }
    })
}

pub struct ReleaseBatchSlot<'a> {
    pub verifier_only: &'a plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>,
    pub proof: &'a plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
}

pub fn prove_bridge_block_uniform_raw(
    stage1_proof: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    batches: &[Option<ReleaseBatchSlot<'_>>; 4],
) -> Result<(
    &'static plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
), String> {
    let circuit = bridge_block_uniform_circuit();
    let (dummy_data, dummy_proof) = dummy_batch_burn_wrap();
    let mut pw = PartialWitness::<KoalaBear>::new();
    pw.set_proof_with_pis_target(&circuit.stage1_pt, stage1_proof);
    for m in 0..4 {
        match &batches[m] {
            Some(slot) => {
                pw.set_proof_with_pis_target(&circuit.batch_pts[m], slot.proof);
                pw.set_verifier_data_target(&circuit.batch_vds[m], slot.verifier_only);
            }
            None => {
                pw.set_proof_with_pis_target(&circuit.batch_pts[m], dummy_proof);
                pw.set_verifier_data_target(&circuit.batch_vds[m], &dummy_data.verifier_only);
            }
        }
    }
    let proof = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| circuit.data.prove(pw)))
        .map_err(|_| "bridge-block uniform prove panicked (unsatisfiable witness)".to_string())?
        .map_err(|e| {
            if crate::is_transient_prover_err!(e) {
                format!("TRANSIENT: bridge-block uniform prove error: {e:?}")
            } else {
                format!("bridge-block uniform prove error: {e:?}")
            }
        })?;
    circuit
        .data
        .verify(proof.clone())
        .map_err(|e| format!("bridge-block uniform verify error: {e:?}"))?;
    Ok((&circuit.data, proof))
}

pub fn wrap_bridge_block_uniform_cached(
    w: &specie_prover::air::bridge_block24::BridgeBlockWitness,
    batches: &[Option<ReleaseBatchSlot<'_>>; 4],
) -> Result<(
    &'static plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
), String> {
    use specie_prover::bridge_verify::{
        BATCH_NUM_PIS, BATCH_PI_ANCHOR, BATCH_PI_BURN, BATCH_PI_CHAIN, BATCH_PI_COUNT,
        BATCH_PI_DIGEST, BATCH_WRAP_NUM_PIS,
    };
    let (bundle, pis) = make_bridge_block_bundle(w)?;
    let (dummy_data, _) = dummy_batch_burn_wrap();
    let d_rel = batch_release_preproc_commitment();

    for m in 0..4 {
        let bs = &pis.batches[m];
        if bs.active {
            let slot = batches[m]
                .as_ref()
                .ok_or_else(|| format!("active batch slot {m} missing Π_meta proof"))?;
            if slot.proof.public_inputs.len() != BATCH_WRAP_NUM_PIS {
                return Err(format!("batch slot {m} wrong PI count"));
            }
            if !crate::vk::verify_proof_against_vo(slot.verifier_only, slot.proof, &dummy_data.common) {
                return Err(format!("batch slot {m} Π_meta proof failed native verify"));
            }
            let vkc = crate::vk::verifier_only_commit_field(slot.verifier_only);
            if vkc != bs.vk_commit {
                return Err(format!("batch slot {m} vk_commit mismatch"));
            }
            let p = &slot.proof.public_inputs;
            if p[BATCH_PI_CHAIN..BATCH_PI_CHAIN + 12] != bs.chain_id[..] {
                return Err(format!("batch slot {m} chain_id mismatch"));
            }
            if p[BATCH_PI_ANCHOR..BATCH_PI_ANCHOR + 12] != bs.anchor[..] {
                return Err(format!("batch slot {m} anchor mismatch"));
            }
            if p[BATCH_PI_BURN..BATCH_PI_BURN + 12] != bs.burn_contract[..] {
                return Err(format!("batch slot {m} burn_contract mismatch"));
            }
            if p[BATCH_PI_DIGEST..BATCH_PI_DIGEST + 12] != bs.digest[..] {
                return Err(format!("batch slot {m} batch_digest mismatch"));
            }
            if p[BATCH_PI_COUNT] != KoalaBear::from_canonical_u32(bs.count) {
                return Err(format!("batch slot {m} count mismatch"));
            }
            if p[BATCH_NUM_PIS..BATCH_NUM_PIS + 8] != d_rel[..] {
                return Err(format!("batch slot {m} D_release mismatch"));
            }
        }
    }

    let (_, stage1_proof) = try_wrap_real_bridge_block_cached(&bundle)?;
    prove_bridge_block_uniform_raw(&stage1_proof, batches)
}

pub struct BridgeBlockCompressedCircuit {
    pub data: plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    pub stage2_pt: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
}

pub fn bridge_block_compressed_circuit() -> &'static BridgeBlockCompressedCircuit {
    static COMPRESSED: std::sync::OnceLock<BridgeBlockCompressedCircuit> = std::sync::OnceLock::new();
    COMPRESSED.get_or_init(|| {
        use plonky2::plonk::circuit_data::CircuitConfig;
        use specie_prover::air::bridge_block24::PI_CORE_COUNT;

        let stage2 = bridge_block_uniform_circuit();
        let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
        let stage2_pt = b.add_virtual_proof_with_pis(&stage2.data.common);
        let stage2_vd = b.constant_verifier_data::<C>(&stage2.data.verifier_only);
        b.verify_proof::<C>(&stage2_pt, &stage2_vd, &stage2.data.common);
        let wrap_pis = PI_CORE_COUNT + 4;
        for i in 0..wrap_pis {
            b.register_public_input(stage2_pt.public_inputs[i]);
        }
        let data = b.build::<C>();
        BridgeBlockCompressedCircuit { data, stage2_pt }
    })
}

pub fn compress_bridge_block_uniform_proof(
    stage2_proof: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) -> Result<(
    &'static plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
), String> {
    let circuit = bridge_block_compressed_circuit();
    let mut pw = PartialWitness::<KoalaBear>::new();
    pw.set_proof_with_pis_target(&circuit.stage2_pt, stage2_proof);
    let proof = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| circuit.data.prove(pw)))
        .map_err(|_| "bridge-block compressed prove panicked".to_string())?
        .map_err(|e| {
            if crate::is_transient_prover_err!(e) {
                format!("TRANSIENT: bridge-block compressed prove error: {e:?}")
            } else {
                format!("bridge-block compressed prove error: {e:?}")
            }
        })?;
    circuit
        .data
        .verify(proof.clone())
        .map_err(|e| format!("bridge-block compressed verify error: {e:?}"))?;
    Ok((&circuit.data, proof))
}

pub fn wrap_bridge_block_compressed_cached(
    w: &specie_prover::air::bridge_block24::BridgeBlockWitness,
    batches: &[Option<ReleaseBatchSlot<'_>>; 4],
) -> Result<(
    &'static plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
), String> {
    let (_, stage2_proof) = wrap_bridge_block_uniform_cached(w, batches)?;
    compress_bridge_block_uniform_proof(&stage2_proof)
}

pub fn dummy_bridge_block_compressed_proof() -> &'static plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO> {
    static DUMMY_COMP: std::sync::OnceLock<plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>> =
        std::sync::OnceLock::new();
    DUMMY_COMP.get_or_init(|| {
        compress_bridge_block_uniform_proof(dummy_bridge_block_uniform_proof())
            .expect("static dummy compressed bridge-block proof must build")
            .1
    })
}

pub fn dummy_bridge_block_uniform_proof() -> &'static plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO> {
    static DUMMY: std::sync::OnceLock<plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>> =
        std::sync::OnceLock::new();
    DUMMY.get_or_init(|| {
        let c = specie_prover::poseidon2_w24::Consts24::frozen();
        let w = specie_prover::air::bridge_block24::BridgeBlockWitness { height: 0,
            reg_in: specie_prover::registry_w24::Registry::seeded().root(&c),
            null_in: specie_prover::nullifier_w24::Nullifier::seeded().root(&c),
            bd_in: specie_prover::poseidon2_w24::ZERO12,
            ops: vec![],
        };
        wrap_bridge_block_uniform_cached(&w, &[None, None, None, None])
            .expect("static dummy bridge-block proof must build")
            .1
    })
}

/// Builds the canonical batch-burn wrapper CommonCircuitData directly from the verifier circuit
/// without proving a dummy wrap proof. Used by export_verifier_profile and non-production FRI modes.
pub fn build_canonical_batch_burn_common() -> plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO> {
    use specie_prover::bridge_verify::BatchBurnWitness;
    use specie_prover::poseidon2_w24::ZERO12;
    let mut cid = ZERO12;
    cid[0] = KoalaBear::one();
    let burn = BatchBurnWitness::new(specie_prover::state_machine::MIN_LOCK_AMOUNT, cid, cid);
    let (bundle, _) = make_batch_burn_bundle(cid, cid, cid, &[burn]);
    let (lqd, cs) = real_batch_burn_ai(&bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_batch_burn, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, &bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    bb.build_verifier::<C>().common
}

pub fn canonical_batch_burn_common() -> plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO> {
    if crate::config::active_fri_mode() == 0 {
        static PROD_COMMON: std::sync::OnceLock<
            plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
        > = std::sync::OnceLock::new();
        return PROD_COMMON
            .get_or_init(|| {
                const BYTES: &[u8] =
                    include_bytes!("../../../../docs/spec/verifier-profile/release-common.bin");
                plonky2::plonk::circuit_data::CommonCircuitData::<KoalaBear, D, NHO>::from_bytes(
                    BYTES.to_vec(),
                    &crate::gate_serializer::SpecieGateSerializer,
                )
                .expect("pinned production release-common.bin must deserialize")
            })
            .clone();
    }
    static DEV_COMMON: std::sync::OnceLock<
        plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    > = std::sync::OnceLock::new();
    DEV_COMMON.get_or_init(build_canonical_batch_burn_common).clone()
}

/// Builds a ring24 proof for one coinbase-ring slot transition as a bundle.
#[allow(clippy::too_many_arguments)]
pub fn make_ring24_bundle(
    c: &specie_prover::poseidon2_w24::Consts24,
    leaf_old: &specie_prover::poseidon2_w24::Word12,
    leaf_new: &specie_prover::poseidon2_w24::Word12,
    sibs: &[specie_prover::poseidon2_w24::Word12],
    bits: &[bool],
    q: &specie_prover::poseidon2_w24::Word12,
    q_new: &specie_prover::poseidon2_w24::Word12,
    slot: u64,
) -> MembershipBundle {
    use specie_prover::air::ring24 as rg;
    let air = rg::Ring24Air::new_with_depth(c.clone(), sibs.len());
    let trace = rg::build_trace(c, leaf_old, leaf_new, sibs, bits);
    let pis = rg::public_inputs(leaf_old, leaf_new, q, q_new, slot);
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut chv, &proof, &pis).expect("ring24 proof verifies natively under the fold config");
    MembershipBundle { proof, pis, depth: rg::trace_rows(sibs.len()) }
}
pub fn real_ring24_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    use specie_prover::air::ring24::{Ring24Air, PRE};
    let air = Ring24Air::new(specie_prover::poseidon2_w24::Consts24::frozen());
    (
        get_log_quotient_degree::<KoalaBear, Ring24Air>(&air, PRE, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, Ring24Air>(&air, PRE, bundle.pis.len()),
    )
}
pub fn native_folded_ring24(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    use specie_prover::air::ring24::Ring24Air;
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(RowMajorMatrixView::new_row(&ov.trace_local), RowMajorMatrixView::new_row(&ov.trace_next));
    let preprocessed = VerticalPair::new(RowMajorMatrixView::new_row(&ov.preprocessed_local), RowMajorMatrixView::new_row(&ov.preprocessed_next));
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main, preprocessed, public_values: &bundle.pis,
        is_first_row: sels.is_first_row, is_last_row: sels.is_last_row, is_transition: sels.is_transition,
        alpha, accumulator: Challenge2::zero(),
    };
    Ring24Air::new(specie_prover::poseidon2_w24::Consts24::frozen()).eval(&mut folder);
    folder.accumulator
}
pub fn try_wrap_real_ring24(
    bundle: &MembershipBundle,
) -> Result<
    (
        plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
        plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    ),
    WrapProveError,
> {
    let (lqd, cs) = real_ring24_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_ring24, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let data = bb.build::<C>();
    let proof = data.prove(bpw).map_err(|e| {
        if crate::is_transient_prover_err!(e) {
            WrapProveError::Transient
        } else {
            WrapProveError::Failed
        }
    })?;
    data.verify(proof.clone()).map_err(|_| WrapProveError::Failed)?;
    Ok((data, proof))
}
pub fn wrap_real_ring24(
    bundle: &MembershipBundle,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    try_wrap_real_ring24(bundle).expect("ring24 wrap must prove")
}
/// Builds chained block_tx24 transitions with mined headers over them.
pub fn make_canonicity_chain(
    n: usize,
) -> (Vec<MembershipBundle>, Vec<MembershipBundle>, Vec<KoalaBear>, Vec<KoalaBear>, [u8; 32], [u8; 32]) {
    let (blocks, genesis, tip) = make_real_block_chain24(n);
    let mut prev_id = crate::network_pins::fixture_genesis_id();
    let mut headers = Vec::with_capacity(n);
    let mut tip_id = prev_id;
    for (k, b) in blocks.iter().enumerate() {
        let r_new = &b.pis[12..24];
        let h = mine_canonicity_header(prev_id, word_bytes12_kb(r_new), word_bytes12_kb(&b.pis[42..54]), k as u32);
        tip_id = h.id();
        prev_id = h.id();
        headers.push(make_header_pow24_bundle(&h));
    }
    (blocks, headers, genesis, tip, crate::network_pins::fixture_genesis_id(), tip_id)
}
pub fn genesis_id_of(h: &specie_prover::header::Header) -> [u8; 32] { h.id() }

pub const WNTX: usize = 1000;
pub fn wots_chain_air(segs_len: usize, ops: Vec<specie_prover::air::block_tx24::Op>) -> specie_prover::air::block_wots24::BlockWotsAir {
    wots_chain_air_ntx(segs_len, ops, WNTX)
}
pub fn wots_chain_air_ntx(segs_len: usize, ops: Vec<specie_prover::air::block_tx24::Op>, n_tx: usize) -> specie_prover::air::block_wots24::BlockWotsAir {
    use specie_prover::air::block_tx24::BlockAir;
    specie_prover::air::block_wots24::BlockWotsAir {
        inner: BlockAir {
            c: specie_prover::poseidon2_w24::Consts24::frozen(),
            depth: 30,
            segs: segs_len,
            ops,
            economics: true, derive_emission: true,
            height: 0,
        },
        n_tx,
    }
}
/// Builds N chained 1000-tx signature-native blocks on a live depth-30 tree.
pub fn make_real_wots_chain24(n: usize) -> (Vec<MembershipBundle>, Vec<KoalaBear>, Vec<KoalaBear>) {
    make_real_wots_chain24_ntx(n, WNTX)
}
/// Chain builder with a per-block transaction count; WNTX reproduces the 1000-tx builder.
pub fn make_real_wots_chain24_ntx(n: usize, n_tx: usize) -> (Vec<MembershipBundle>, Vec<KoalaBear>, Vec<KoalaBear>) {
    use specie_prover::air::block_tx24::{Op, Seg};
    use specie_prover::air::block_wots24::build_trace_wots_on;
    use specie_prover::air::multi_wots_batch24 as mb;
    use specie_prover::hash::commitment_of_12;
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    use specie_prover::wots_w24::{chain as wchain, endpoint, pk_tag, KpSeed, CHAINS, L};
    use specie_prover::digest_w24::message_digits;
    use specie_prover::air::block_tx24::block_tx_dig_seeds;

    let c = Consts24::frozen();
    struct Sm(u64);
    impl Sm {
        fn u32(&mut self) -> u32 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            (z ^ (z >> 31)) as u32
        }
    }
    let mut r = Sm(0xC4A0_1000);
    let nd12 = |r: &mut Sm| -> Word12 { core::array::from_fn(|_| KoalaBear::new(r.u32())) };
    let emission = specie_prover::state_machine::EMISSION_INITIAL;
    struct SigSet {
        kps: Vec<KpSeed>,
        eds: Vec<Word12>,
        sks: Vec<Vec<Word12>>,
    }
    let mk_sigs = |r: &mut Sm| -> SigSet {
        let mut sks: Vec<Vec<Word12>> = Vec::with_capacity(n_tx);
        let mut kps = Vec::with_capacity(n_tx);
        let mut eds = Vec::with_capacity(n_tx);
        for _ in 0..n_tx {
            let sk: Vec<Word12> = (0..CHAINS).map(|_| core::array::from_fn(|_| KoalaBear::new(r.u32()))).collect();
            let kp: KpSeed = core::array::from_fn(|_| KoalaBear::new(r.u32()));
            let mut d = [0u32; CHAINS];
            for i in 0..128 {
                d[i] = r.u32() % 4;
            }
            let sum: u64 = (0..128).map(|i| d[i] as u64).sum();
            let cs = 128u64 * (L as u64) - sum;
            for j in 0..5 {
                d[128 + j] = ((cs / 4u64.pow(j as u32)) % 4) as u32;
            }
            let sigma: [Word12; CHAINS] =
                core::array::from_fn(|i| wchain(&c, &sk[i], &kp, i as u32, 0, d[i]));
            let mut acc = ZERO12;
            for i in 0..CHAINS {
                let e = endpoint(&c, &sigma[i], d[i], &kp, i as u32);
                acc = if i == 0 { e } else { hash_two_n12(&c, &acc, &e) };
            }
            let leaf = hash_two_n12(&c, &acc, &pk_tag(&kp));
            eds.push(if specie_prover::air::block_wots24::XMSS_CONSTRAIN {
                specie_prover::air::block_wots24::xmss_root_from_leaf_degenerate(&c, &leaf)
            } else {
                leaf
            });
            kps.push(kp);
            sks.push(sk);
        }
        SigSet { kps, eds, sks }
    };
    let sig_sets: Vec<SigSet> = (0..n).map(|_| mk_sigs(&mut r)).collect();

    let a0 = 10_000_001u64;
    let mut amt_in = a0;
    let mut parent = (BASE_FEE_GENESIS, 0u64, 0u64);
    let salts: Vec<Vec<Word12>> = (0..=n).map(|_| (0..n_tx).map(|_| nd12(&mut r)).collect()).collect();
    let mut tree = BlockStateTree::new(c.clone(), 30);
    for j in 0..n_tx {
        tree.insert(commitment_of_12(&c, a0, &sig_sets[0].eds[j], &salts[0][j]));
    }
    let genesis = tree.root().to_vec();

    let config = make_config2();
    let mut bundles = Vec::with_capacity(n);
    let mut air_shape: Option<Vec<Op>> = None;
    for k in 0..n {
        let out_owner = |j: usize| -> Word12 {
            if k + 1 < n { sig_sets[k + 1].eds[j] } else { core::array::from_fn(|i| KoalaBear::new((j * 12 + i + 7) as u32)) }
        };
        let block_height = (k + 1) as u64;
        let bf_k = specie_prover::state_machine::base_fee_next(parent.0, parent.1, parent.2);
        let sec_k = specie_prover::state_machine::sec_fee(block_height, amt_in);
        debug_assert!(sec_k > 0, "the chain's input must pay a NONZERO security fee");
        let amt_out = amt_in - realized_fee(bf_k, vsize(1, 1, 1)) - sec_k;
        let n_rel = 0u64;
        let cb_amt = emission + sec_k * n_tx as u64 + specie_prover::state_machine::F_FEE * n_rel;
        let mut segs: Vec<Seg> = vec![Seg { op: Op::CoinbaseInsert, amount: cb_amt, owner: nd12(&mut r), salt: specie_prover::hash::coinbase_salt_12(&c, block_height, 0) }];
        for j in 0..n_tx {
            segs.push(Seg { op: Op::InputDelete, amount: amt_in, owner: sig_sets[k].eds[j], salt: salts[k][j] });
            segs.push(Seg { op: Op::OutputInsert, amount: amt_out, owner: out_owner(j), salt: salts[k + 1][j] });
        }
        let n_real_segs = 1 + 2 * n_tx;
        let max_segs = 8 * n_tx - 1;
        let mut padc = (k as u32).wrapping_mul(7919);
        while segs.len() < max_segs {
            let po = |t: u32| -> Word12 { core::array::from_fn(|i| KoalaBear::new(padc.wrapping_mul(31).wrapping_add(i as u32).wrapping_add(t))) };
            segs.push(Seg { op: Op::InputDelete, amount: 0, owner: po(1), salt: po(2) });
            segs.push(Seg { op: Op::OutputInsert, amount: 0, owner: po(3), salt: po(4) });
            padc = padc.wrapping_add(1);
        }
        let active: Vec<bool> = (0..segs.len()).map(|si| si < n_real_segs).collect();
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        if air_shape.is_none() { air_shape = Some(ops.clone()); }
        let seeds = block_tx_dig_seeds(&c, &segs, &[]);
        let mut sigmas: Vec<[Word12; CHAINS]> = Vec::with_capacity(n_tx);
        let mut digits: Vec<[u32; CHAINS]> = Vec::with_capacity(n_tx);
        for j in 0..n_tx {
            let d = message_digits(&c, &seeds[j]);
            let sk = &sig_sets[k].sks[j];
            let kp = &sig_sets[k].kps[j];
            let sigma: [Word12; CHAINS] = core::array::from_fn(|i| wchain(&c, &sk[i], kp, i as u32, 0, d[i]));
            digits.push(d);
            sigmas.push(sigma);
        }
        let t0 = Instant::now();
        let prev_bf = specie_prover::air::block_tx24::set_trace_base_fee(bf_k);
        let prev_par = specie_prover::air::block_tx24::set_trace_parent_triple(parent.0, parent.1, parent.2);
        let (trace, r_old, r_new) = specie_prover::air::block_wots24::build_trace_wots_on_active(
            &c, 30, emission, &segs, &sigmas, &digits, &sig_sets[k].kps, n_tx, &active, &tree,
            None,
            &[], block_height,
        );
        assert_eq!(r_old.to_vec(), tree.root().to_vec(), "1000-tx block {k}: R == live root");
        let depth = trace.values.len() / specie_prover::air::block_wots24::WOTS_WIDTH;
        let air = wots_chain_air_ntx(segs.len(), ops, n_tx);
        let msgs: Vec<Word12> = digits.iter().map(|d| mb::sig_message(&c, d)).collect();
        let mut pis = specie_prover::air::block_tx24::public_inputs_fee_msgs_active(&c, &r_old, &r_new, emission, bf_k, &segs, &msgs, &active);
        specie_prover::air::block_tx24::set_trace_base_fee(prev_bf);
        specie_prover::air::block_tx24::set_trace_parent_triple(prev_par.0, prev_par.1, prev_par.2);
        let ph = specie_prover::air::block_tx24::PI_HEIGHT;
        pis[ph] = KoalaBear::new((block_height & 0xFFFF) as u32);
        pis[ph + 1] = KoalaBear::new(((block_height >> 16) & 0xFFFF) as u32);
        let t_gen = t0.elapsed();
        let t1 = Instant::now();
        let mut ch = Challenger2::new(SpeciePerm16);
        let proof = prove(&config, &air, &mut ch, trace, &pis);
        let t_prove = t1.elapsed();
        let mut chv = Challenger2::new(SpeciePerm16);
        verify(&config, &air, &mut chv, &proof, &pis).expect("1000-tx sigs-native block verifies natively");
        println!("1000-tx block {k}: trace 2^{} x {} cols; witness {t_gen:?}, prove {t_prove:?}",
            depth.trailing_zeros(), specie_prover::air::block_wots24::WOTS_WIDTH);
        for j in 0..n_tx {
            let d = &segs[1 + 2 * j];
            let o = &segs[2 + 2 * j];
            tree.remove(&commitment_of_12(&c, d.amount, &d.owner, &d.salt));
            tree.insert(commitment_of_12(&c, o.amount, &o.owner, &o.salt));
        }
        assert_eq!(tree.root().to_vec(), r_new.to_vec(), "applied root == proven R'");
        parent = specie_prover::air::block_tx24::parent_triple_after(&pis, bf_k);
        amt_in = amt_out;
        bundles.push(MembershipBundle { proof, pis, depth });
    }
    let tip = tree.root().to_vec();
    (bundles, genesis, tip)
}
pub fn native_folded_wots24(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    use specie_prover::air::block_tx24::Op;
    let mut ops = vec![Op::CoinbaseInsert];
    for _ in 0..WNTX {
        ops.push(Op::InputDelete);
        ops.push(Op::OutputInsert);
    }
    let air = wots_chain_air(ops.len(), ops);
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(RowMajorMatrixView::new_row(&ov.trace_local), RowMajorMatrixView::new_row(&ov.trace_next));
    let preprocessed = VerticalPair::new(RowMajorMatrixView::new_row(&ov.preprocessed_local), RowMajorMatrixView::new_row(&ov.preprocessed_next));
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main, preprocessed, public_values: &bundle.pis,
        is_first_row: sels.is_first_row, is_last_row: sels.is_last_row, is_transition: sels.is_transition,
        alpha, accumulator: Challenge2::zero(),
    };
    air.eval(&mut folder);
    folder.accumulator
}
pub fn real_wots24_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    use specie_prover::air::block_tx24::Op;
    use specie_prover::air::block_wots24::{BlockWotsAir, WOTS_PRE};
    let mut ops = vec![Op::CoinbaseInsert];
    for _ in 0..WNTX {
        ops.push(Op::InputDelete);
        ops.push(Op::OutputInsert);
    }
    let air = wots_chain_air(ops.len(), ops);
    (
        get_log_quotient_degree::<KoalaBear, BlockWotsAir>(&air, WOTS_PRE, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, BlockWotsAir>(&air, WOTS_PRE, bundle.pis.len()),
    )
}
pub fn wrap_real_wots24(
    bundle: &MembershipBundle,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (lqd, cs) = real_wots24_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_wots24, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let t0 = Instant::now();
    let data = bb.build::<C>();
    let t_build = t0.elapsed();
    let t1 = Instant::now();
    let proof = data.prove(bpw).expect("1000-tx wots block wrap must prove");
    let t_prove = t1.elapsed();
    println!("1000-tx block wrap: 2^{}; build {t_build:?} (one-time) / prove {t_prove:?} (per-block)", data.common.degree_bits());
    data.verify(proof.clone()).expect("1000-tx wots block wrap must verify");
    (data, proof)
}

/// Capacity classes (signatures per block) of the full ladder, mirroring the prover's set.
pub const SIG_CLASSES: [usize; 3] = [128, 256, 512];
#[test]
fn sig_classes_match_consensus_authority() {
    let auth = specie_prover::state_machine::SIG_CLASSES;
    assert_eq!(SIG_CLASSES.len(), auth.len());
    for (a, b) in SIG_CLASSES.iter().zip(auth.iter()) {
        assert_eq!(*a as u64, *b);
    }
}
/// The two-class fast set used for mechanism gates.
pub const SIG_CLASSES_FAST: [usize; 2] = [128, 256];
/// Spend count that fills a class-`load` block: one signature per spend.
pub const fn class_ntx(load: usize) -> usize { load }

/// The wots24 folded evaluation monomorphized per class via a const-generic transaction count.
pub fn native_folded_wots24_c<const NTX: usize>(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    use specie_prover::air::block_tx24::Op;
    let mut ops = vec![Op::CoinbaseInsert];
    for _ in 0..(4 * NTX - 1) { ops.push(Op::InputDelete); ops.push(Op::OutputInsert); }
    let air = wots_chain_air_ntx(ops.len(), ops, NTX);
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(RowMajorMatrixView::new_row(&ov.trace_local), RowMajorMatrixView::new_row(&ov.trace_next));
    let preprocessed = VerticalPair::new(RowMajorMatrixView::new_row(&ov.preprocessed_local), RowMajorMatrixView::new_row(&ov.preprocessed_next));
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main, preprocessed, public_values: &bundle.pis,
        is_first_row: sels.is_first_row, is_last_row: sels.is_last_row, is_transition: sels.is_transition,
        alpha, accumulator: Challenge2::zero(),
    };
    air.eval(&mut folder);
    folder.accumulator
}
pub fn real_wots24_ai_ntx(bundle: &MembershipBundle, n_tx: usize) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    use specie_prover::air::block_tx24::Op;
    use specie_prover::air::block_wots24::{BlockWotsAir, WOTS_PRE};
    let mut ops = vec![Op::CoinbaseInsert];
    for _ in 0..(4 * n_tx - 1) { ops.push(Op::InputDelete); ops.push(Op::OutputInsert); }
    let air = wots_chain_air_ntx(ops.len(), ops, n_tx);
    (
        get_log_quotient_degree::<KoalaBear, BlockWotsAir>(&air, WOTS_PRE, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, BlockWotsAir>(&air, WOTS_PRE, bundle.pis.len()),
    )
}
pub fn wrap_real_wots24_ntx<const NTX: usize>(
    bundle: &MembershipBundle,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (lqd, cs) = real_wots24_ai_ntx(bundle, NTX);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_wots24_c::<NTX>, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let t0 = Instant::now();
    let data = bb.build::<C>();
    let t_build = t0.elapsed();
    let t1 = Instant::now();
    let proof = data.prove(bpw).expect("class wots block wrap must prove");
    let t_prove = t1.elapsed();
    println!("class-{{segs {}}} block wrap: 2^{}; build {t_build:?} / prove {t_prove:?}", 2 * NTX + 1, data.common.degree_bits());
    data.verify(proof.clone()).expect("class wots block wrap must verify");
    (data, proof)
}
fn class_circuit_slot(
    ntx: usize,
) -> &'static std::sync::OnceLock<plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>> {
    type Slot = std::sync::OnceLock<plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>>;
    static C128: Slot = std::sync::OnceLock::new();
    static C256: Slot = std::sync::OnceLock::new();
    static C512: Slot = std::sync::OnceLock::new();
    match ntx {
        128 => &C128,
        256 => &C256,
        512 => &C512,
        _ => panic!("load class {ntx} is not a SIG_CLASSES member"),
    }
}

/// Failure classification for cached class-wrap proving.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WrapProveError {
    OodMismatch,
    Transient,
    Failed,
}

/// Wraps a wots24 proof using the per-class cached circuit, returning a typed error on failure.
pub fn try_wrap_real_wots24_ntx_cached<const NTX: usize>(
    bundle: &MembershipBundle,
) -> Result<plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>, WrapProveError> {
    let (lqd, cs) = real_wots24_ai_ntx(bundle, NTX);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_wots24_c::<NTX>, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let t_trav = Instant::now();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let t_traverse = t_trav.elapsed();

    let map_prove = |e: plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>| e;
    if std::env::var("SPECIE_FOLD_WRAP_CACHE").as_deref() == Ok("0") {
        let data = bb.build::<C>();
        let proof = data.prove(bpw).map_err(|e| {
            if crate::is_transient_prover_err!(e) { WrapProveError::Transient } else { WrapProveError::Failed }
        })?;
        data.verify(proof.clone()).map_err(|_| WrapProveError::Failed)?;
        return Ok(map_prove(proof));
    }
    let slot = class_circuit_slot(NTX);
    let was_cached = slot.get().is_some();
    let t0 = Instant::now();
    let data = slot.get_or_init(|| bb.build::<C>());
    let t_build = t0.elapsed();

    let t1 = Instant::now();
    let proof = data.prove(bpw).map_err(|e| {
        if crate::is_transient_prover_err!(e) { WrapProveError::Transient } else { WrapProveError::Failed }
    })?;
    let t_prove = t1.elapsed();
    println!(
        "class-{{segs {}}} block wrap [{}]: 2^{}; traverse {t_traverse:?} / build {t_build:?} / prove {t_prove:?}",
        2 * NTX + 1,
        if was_cached { "CACHE HIT" } else { "BUILT" },
        data.common.degree_bits()
    );
    data.verify(proof.clone()).map_err(|_| WrapProveError::Failed)?;
    Ok(proof)
}

/// Wraps a wots24 proof using the per-class cached circuit and returns only the proof.
pub fn wrap_real_wots24_ntx_cached<const NTX: usize>(
    bundle: &MembershipBundle,
) -> plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO> {
    try_wrap_real_wots24_ntx_cached::<NTX>(bundle).expect("cached class wots block wrap must prove")
}

/// Builds a class's wrap circuit into its cache slot at bake time and returns a sample proof.
pub fn wrap_real_wots24_ntx_seed<const NTX: usize>(
    bundle: &MembershipBundle,
) -> (
    &'static plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (lqd, cs) = real_wots24_ai_ntx(bundle, NTX);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_wots24_c::<NTX>, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let slot = class_circuit_slot(NTX);
    let seeded = slot.get().is_some();
    let t0 = Instant::now();
    let data = slot.get_or_init(|| bb.build::<C>());
    let t_build = t0.elapsed();
    let t1 = Instant::now();
    let proof = data.prove(bpw).expect("seed class wots block wrap must prove");
    let t_prove = t1.elapsed();
    println!(
        "class-{{segs {}}} block wrap [SEED{}]: 2^{}; build {t_build:?} / prove {t_prove:?}",
        2 * NTX + 1,
        if seeded { " (already warm)" } else { "" },
        data.common.degree_bits()
    );
    data.verify(proof.clone()).expect("seed class wots block wrap must verify");
    (data, proof)
}

/// Class dispatch for the cache-seeding wrap.
pub fn wrap_wots_class_seed(
    segs: usize,
    bundle: &MembershipBundle,
) -> (
    &'static plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    match segs {
        128 => wrap_real_wots24_ntx_seed::<128>(bundle),
        256 => wrap_real_wots24_ntx_seed::<256>(bundle),
        512 => wrap_real_wots24_ntx_seed::<512>(bundle),
        _ => panic!("load class {segs} is not a SIG_CLASSES member"),
    }
}

/// Class dispatch for the cached wrap, proof only.
pub fn wrap_wots_class_cached(
    segs: usize,
    bundle: &MembershipBundle,
) -> plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO> {
    match segs {
        128 => wrap_real_wots24_ntx_cached::<128>(bundle),
        256 => wrap_real_wots24_ntx_cached::<256>(bundle),
        512 => wrap_real_wots24_ntx_cached::<512>(bundle),
        _ => panic!("load class {segs} is not a SIG_CLASSES member"),
    }
}

/// Class dispatch: maps a load to its monomorphic class wrap.
pub fn wrap_wots_class(
    segs: usize,
    bundle: &MembershipBundle,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    match segs {
        128 => wrap_real_wots24_ntx::<128>(bundle),
        256 => wrap_real_wots24_ntx::<256>(bundle),
        512 => wrap_real_wots24_ntx::<512>(bundle),
        _ => panic!("load class {segs} is not a SIG_CLASSES member"),
    }
}

/// Class wrap that checks the native out-of-domain condition first and returns a typed error.
pub fn try_wrap_wots_class(
    segs: usize,
    bundle: &MembershipBundle,
) -> Result<(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>), crate::wrap::OodMismatch> {
    fn check<const NTX: usize>(bundle: &MembershipBundle) -> Result<(), crate::wrap::OodMismatch> {
        let (lqd, cs) = real_wots24_ai_ntx(bundle, NTX);
        let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_wots24_c::<NTX>, constraints: &cs };
        crate::wrap::native_ood_check(bundle, &ai)
    }
    match segs {
        128 => check::<128>(bundle)?,
        256 => check::<256>(bundle)?,
        512 => check::<512>(bundle)?,
        _ => panic!("load class {segs} is not a SIG_CLASSES member"),
    }
    Ok(wrap_wots_class(segs, bundle))
}

/// Cached class wrap with the same pre-check and typed rejection, proof only.
pub fn try_wrap_wots_class_cached_with_reason(
    segs: usize,
    bundle: &MembershipBundle,
) -> Result<plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>, WrapProveError> {
    fn check<const NTX: usize>(bundle: &MembershipBundle) -> Result<(), WrapProveError> {
        let (lqd, cs) = real_wots24_ai_ntx(bundle, NTX);
        let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_wots24_c::<NTX>, constraints: &cs };
        crate::wrap::native_ood_check(bundle, &ai).map_err(|_| WrapProveError::OodMismatch)
    }
    match segs {
        128 => {
            check::<128>(bundle)?;
            try_wrap_real_wots24_ntx_cached::<128>(bundle)
        }
        256 => {
            check::<256>(bundle)?;
            try_wrap_real_wots24_ntx_cached::<256>(bundle)
        }
        512 => {
            check::<512>(bundle)?;
            try_wrap_real_wots24_ntx_cached::<512>(bundle)
        }
        _ => panic!("load class {segs} is not a SIG_CLASSES member"),
    }
}

pub fn try_wrap_wots_class_cached(
    segs: usize,
    bundle: &MembershipBundle,
) -> Result<plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>, crate::wrap::OodMismatch> {
    fn check<const NTX: usize>(bundle: &MembershipBundle) -> Result<(), crate::wrap::OodMismatch> {
        let (lqd, cs) = real_wots24_ai_ntx(bundle, NTX);
        let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_wots24_c::<NTX>, constraints: &cs };
        crate::wrap::native_ood_check(bundle, &ai)
    }
    match segs {
        128 => check::<128>(bundle)?,
        256 => check::<256>(bundle)?,
        512 => check::<512>(bundle)?,
        _ => panic!("load class {segs} is not a SIG_CLASSES member"),
    }
    Ok(wrap_wots_class_cached(segs, bundle))
}

/// Builds a mixed-class chain where block k carries n_txs[k] transactions.
pub fn make_real_wots_chain24_mixed(n_txs: &[usize]) -> (Vec<MembershipBundle>, Vec<KoalaBear>, Vec<KoalaBear>) {
    make_real_wots_chain24_mixed_with(n_txs, None)
}
/// Mixed-class chain builder that can build blocks against a forged genesis parent triple.
pub fn make_real_wots_chain24_mixed_with(n_txs: &[usize], forged_parent_from: Option<usize>) -> (Vec<MembershipBundle>, Vec<KoalaBear>, Vec<KoalaBear>) {
    use specie_prover::air::block_tx24::{block_tx_dig_seeds, Op, Seg};
    use specie_prover::air::block_wots24::build_trace_wots_on_active;
    use specie_prover::air::multi_wots_batch24 as mb;
    use specie_prover::digest_w24::message_digits;
    use specie_prover::hash::commitment_of_12;
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    use specie_prover::wots_w24::{chain as wchain, endpoint, pk_tag, KpSeed, CHAINS, L};

    let n = n_txs.len();
    let c = Consts24::frozen();
    struct Sm(u64);
    impl Sm {
        fn u32(&mut self) -> u32 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            (z ^ (z >> 31)) as u32
        }
    }
    let mut r = Sm(0xC4A0_2000);
    let nd12 = |r: &mut Sm| -> Word12 { core::array::from_fn(|_| KoalaBear::new(r.u32())) };
    let emission = specie_prover::state_machine::EMISSION_INITIAL;
    struct SigSet {
        kps: Vec<KpSeed>,
        eds: Vec<Word12>,
        sks: Vec<Vec<Word12>>,
    }
    let mk_sigs = |r: &mut Sm, n_tx: usize| -> SigSet {
        let mut kps = Vec::with_capacity(n_tx);
        let mut eds = Vec::with_capacity(n_tx);
        let mut sks: Vec<Vec<Word12>> = Vec::with_capacity(n_tx);
        for _ in 0..n_tx {
            let sk: Vec<Word12> = (0..CHAINS).map(|_| core::array::from_fn(|_| KoalaBear::new(r.u32()))).collect();
            let kp: KpSeed = core::array::from_fn(|_| KoalaBear::new(r.u32()));
            let mut d = [0u32; CHAINS];
            for i in 0..128 {
                d[i] = r.u32() % 4;
            }
            let sum: u64 = (0..128).map(|i| d[i] as u64).sum();
            let cs = 128u64 * (L as u64) - sum;
            for j in 0..5 {
                d[128 + j] = ((cs / 4u64.pow(j as u32)) % 4) as u32;
            }
            let sigma: [Word12; CHAINS] =
                core::array::from_fn(|i| wchain(&c, &sk[i], &kp, i as u32, 0, d[i]));
            let mut acc = ZERO12;
            for i in 0..CHAINS {
                let e = endpoint(&c, &sigma[i], d[i], &kp, i as u32);
                acc = if i == 0 { e } else { hash_two_n12(&c, &acc, &e) };
            }
            let leaf = hash_two_n12(&c, &acc, &pk_tag(&kp));
            eds.push(if specie_prover::air::block_wots24::XMSS_CONSTRAIN {
                specie_prover::air::block_wots24::xmss_root_from_leaf_degenerate(&c, &leaf)
            } else {
                leaf
            });
            kps.push(kp);
            sks.push(sk);
        }
        SigSet { kps, eds, sks }
    };
    let sig_sets: Vec<SigSet> = n_txs.iter().map(|&t| mk_sigs(&mut r, t)).collect();

    let a_in = 10_000_001u64;
    let salts_in: Vec<Vec<Word12>> = (0..n).map(|k| (0..n_txs[k]).map(|_| nd12(&mut r)).collect()).collect();
    let mut tree = BlockStateTree::new(c.clone(), 30);
    for k in 0..n {
        for j in 0..n_txs[k] {
            tree.insert(commitment_of_12(&c, a_in, &sig_sets[k].eds[j], &salts_in[k][j]));
        }
    }
    let genesis = tree.root().to_vec();

    let config = make_config2();
    let mut bundles = Vec::with_capacity(n);
    let mut parent = (BASE_FEE_GENESIS, 0u64, 0u64);
    for k in 0..n {
        let n_tx = n_txs[k];
        let block_height = (k + 1) as u64;
        let built_against = if forged_parent_from.map_or(false, |f| k >= f) { (BASE_FEE_GENESIS, 0, 0) } else { parent };
        let bf_k = specie_prover::state_machine::base_fee_next(built_against.0, built_against.1, built_against.2);
        let sec_k = specie_prover::state_machine::sec_fee(block_height, a_in);
        debug_assert!(sec_k > 0, "the chain's input must pay a NONZERO security fee");
        let a_out = a_in - realized_fee(bf_k, vsize(1, 1, 1)) - sec_k;
        let cb_amt = emission + sec_k * n_tx as u64;
        let mut segs: Vec<Seg> = vec![Seg { op: Op::CoinbaseInsert, amount: cb_amt, owner: nd12(&mut r), salt: specie_prover::hash::coinbase_salt_12(&c, block_height, 0) }];
        for j in 0..n_tx {
            let filler: Word12 = core::array::from_fn(|i| KoalaBear::new((k * 1_000_000 + j * 12 + i + 7) as u32));
            segs.push(Seg { op: Op::InputDelete, amount: a_in, owner: sig_sets[k].eds[j], salt: salts_in[k][j] });
            segs.push(Seg { op: Op::OutputInsert, amount: a_out, owner: filler, salt: nd12(&mut r) });
        }
        let n_real_segs = 1 + 2 * n_tx;
        let max_segs = 8 * n_tx - 1;
        let mut padc = (k as u32).wrapping_mul(7919);
        while segs.len() < max_segs {
            let po = |t: u32| -> Word12 { core::array::from_fn(|i| KoalaBear::new(padc.wrapping_mul(31).wrapping_add(i as u32).wrapping_add(t))) };
            segs.push(Seg { op: Op::InputDelete, amount: 0, owner: po(1), salt: po(2) });
            segs.push(Seg { op: Op::OutputInsert, amount: 0, owner: po(3), salt: po(4) });
            padc = padc.wrapping_add(1);
        }
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let seeds = block_tx_dig_seeds(&c, &segs, &[]);
        let mut sigmas: Vec<[Word12; CHAINS]> = Vec::with_capacity(n_tx);
        let mut digits: Vec<[u32; CHAINS]> = Vec::with_capacity(n_tx);
        for j in 0..n_tx {
            let d = message_digits(&c, &seeds[j]);
            let sk = &sig_sets[k].sks[j];
            let kp = &sig_sets[k].kps[j];
            let sigma: [Word12; CHAINS] = core::array::from_fn(|i| wchain(&c, &sk[i], kp, i as u32, 0, d[i]));
            digits.push(d);
            sigmas.push(sigma);
        }
        let active: Vec<bool> = (0..segs.len()).map(|si| si < n_real_segs).collect();
        let prev_bf = specie_prover::air::block_tx24::set_trace_base_fee(bf_k);
        let prev_par = specie_prover::air::block_tx24::set_trace_parent_triple(built_against.0, built_against.1, built_against.2);
        let (trace, r_old, r_new) = build_trace_wots_on_active(
            &c, 30, emission, &segs, &sigmas, &digits, &sig_sets[k].kps, n_tx, &active, &tree, None, &[], block_height,
        );
        assert_eq!(r_old.to_vec(), tree.root().to_vec(), "mixed block {k}: R == live root");
        let depth = trace.values.len() / specie_prover::air::block_wots24::WOTS_WIDTH;
        let air = wots_chain_air_ntx(segs.len(), ops, n_tx);
        let msgs: Vec<Word12> = digits.iter().map(|d| mb::sig_message(&c, d)).collect();
        let mut pis = specie_prover::air::block_tx24::public_inputs_fee_msgs_active(&c, &r_old, &r_new, emission, bf_k, &segs, &msgs, &active);
        specie_prover::air::block_tx24::set_trace_base_fee(prev_bf);
        specie_prover::air::block_tx24::set_trace_parent_triple(prev_par.0, prev_par.1, prev_par.2);
        let ph = specie_prover::air::block_tx24::PI_HEIGHT;
        pis[ph] = KoalaBear::new((block_height & 0xFFFF) as u32);
        pis[ph + 1] = KoalaBear::new(((block_height >> 16) & 0xFFFF) as u32);
        let mut ch = Challenger2::new(SpeciePerm16);
        let proof = prove(&config, &air, &mut ch, trace, &pis);
        let mut chv = Challenger2::new(SpeciePerm16);
        verify(&config, &air, &mut chv, &proof, &pis).expect("mixed-class wots block verifies natively");
        println!("mixed block {k}: n_tx {n_tx} (segs {}), trace 2^{}", segs.len(), depth.trailing_zeros());
        for j in 0..n_tx {
            let dseg = &segs[1 + 2 * j];
            let oseg = &segs[2 + 2 * j];
            tree.remove(&commitment_of_12(&c, dseg.amount, &dseg.owner, &dseg.salt));
            tree.insert(commitment_of_12(&c, oseg.amount, &oseg.owner, &oseg.salt));
        }
        assert_eq!(tree.root().to_vec(), r_new.to_vec(), "mixed applied root == proven R'");
        parent = specie_prover::air::block_tx24::parent_triple_after(&pis, bf_k);
        bundles.push(MembershipBundle { proof, pis, depth });
    }
    let tip = tree.root().to_vec();
    (bundles, genesis, tip)
}
