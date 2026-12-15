//! Consensus gate for the fold crate.
//! Integration tests that prove and verify the consensus AIRs under the fold configuration, fold them
//! in-circuit through cyclic recursion, and check native/in-circuit agreement.
//! Covers membership and transition AIRs, block proofs, composed bridge lock/release/register parts,
//! the carried bridge-root weld, canonicity chains, fee-rule negatives and aggregate encoding.
//! Several tests are measurement sweeps and are marked ignored.

#![allow(unused_imports)]

use specie_fold::*;

#[path = "common/parent_fee.rs"]
mod parent_fee;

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



#[test]
fn specie_perm_block_matches_permute16() {
    let zero = [KoalaBear::zero(); W];
    let (_, out0) = perm_native(&zero);
    let mut z = zero;
    permute16(&mut z);
    assert_eq!(&z[..N], &out0[..], "perm_native(zero) must equal permute16(zero)[..8]");

    let seq: [KoalaBear; W] = core::array::from_fn(|i| KoalaBear::from_canonical_u64((i + 1) as u64));
    let (_, outs) = perm_native(&seq);
    let mut s = seq;
    permute16(&mut s);
    assert_eq!(&s[..N], &outs[..], "perm_native(seq) must equal permute16(seq)[..8]");
}

#[test]
fn specie_membership_air_proves_and_verifies() {
    run_membership_proof(64);
}

#[test]
fn specie_membership_air_depth256_proves_and_verifies() {
    run_membership_proof(256);
}


#[test]
fn diag_symbolic_fold_matches_verifier_folder() {
    struct Ctx<'a> {
        ml: &'a [Challenge2],
        mn: &'a [Challenge2],
        pubs: &'a [Challenge2],
        isf: Challenge2,
        isl: Challenge2,
        ist: Challenge2,
        cache: std::collections::HashMap<*const SymbolicExpression<KoalaBear>, Challenge2>,
    }
    fn eval_rc(c: &mut Ctx, e: &std::rc::Rc<SymbolicExpression<KoalaBear>>) -> Challenge2 {
        let k = std::rc::Rc::as_ptr(e);
        if let Some(v) = c.cache.get(&k) {
            return *v;
        }
        let v = eval_node(c, e);
        c.cache.insert(k, v);
        v
    }
    fn eval_node(c: &mut Ctx, e: &SymbolicExpression<KoalaBear>) -> Challenge2 {
        match e {
            SymbolicExpression::Variable(v) => match v.entry {
                Entry::Main { offset } => if offset == 0 { c.ml[v.index] } else { c.mn[v.index] },
                Entry::Public => c.pubs[v.index],
                _ => panic!("unexpected entry"),
            },
            SymbolicExpression::IsFirstRow => c.isf,
            SymbolicExpression::IsLastRow => c.isl,
            SymbolicExpression::IsTransition => c.ist,
            SymbolicExpression::Constant(k) => Challenge2::from_base(*k),
            SymbolicExpression::Add { x, y, .. } => eval_rc(c, x) + eval_rc(c, y),
            SymbolicExpression::Sub { x, y, .. } => eval_rc(c, x) - eval_rc(c, y),
            SymbolicExpression::Neg { x, .. } => -eval_rc(c, x),
            SymbolicExpression::Mul { x, y, .. } => eval_rc(c, x) * eval_rc(c, y),
        }
    }
    let bundle = make_membership_proof(8);
    let tr = native_transcript2(&bundle);
    let sels = native_selectors(bundle.proof.degree_bits, tr.zeta);
    let folded_native = native_folded(&bundle, tr.constraint_alpha, &sels);
    let cs = get_symbolic_constraints::<KoalaBear, MembershipAir>(&MembershipAir, 0, bundle.pis.len());
    let ml = bundle.proof.opened_values.trace_local.clone();
    let mn = bundle.proof.opened_values.trace_next.clone();
    let pubs: Vec<Challenge2> = bundle.pis.iter().map(|&p| Challenge2::from_base(p)).collect();
    let mut ctx = Ctx {
        ml: &ml,
        mn: &mn,
        pubs: &pubs,
        isf: sels.is_first_row,
        isl: sels.is_last_row,
        ist: sels.is_transition,
        cache: std::collections::HashMap::new(),
    };
    let mut acc_fwd = Challenge2::zero();
    let mut nonzero = 0usize;
    for c in &cs {
        ctx.cache.clear();
        let c_rc = std::rc::Rc::new(c.clone());
        let v = eval_rc(&mut ctx, &c_rc);
        if v != Challenge2::zero() { nonzero += 1; }
        acc_fwd = acc_fwd * tr.constraint_alpha + v;
    }
    let ef_folded = ef_fold_membership(&ml, &mn, &pubs, &sels, tr.constraint_alpha);
    println!(
        "diag_symbolic_fold: num_constraints={} nonzero={} symbolic={:?} ef_fold={:?} native_folded={:?}",
        cs.len(),
        nonzero,
        challenge2_to_base(acc_fwd),
        challenge2_to_base(ef_folded),
        challenge2_to_base(folded_native)
    );
    assert_eq!(ef_folded, folded_native, "Challenge2-folder must equal VerifierConstraintFolder");
    assert_eq!(acc_fwd, folded_native, "symbolic-constraint fold must equal VerifierConstraintFolder");
}

fn assert_wrap_pis_are(exposed: &[KoalaBear], bundle: &MembershipBundle, what: &str) {
    let n = bundle.pis.len();
    assert_eq!(exposed.len(), n + 8, "wrap exposes {what} ({n}) ‖ preprocessed commitment (8)");
    assert_eq!(&exposed[..n], &bundle.pis[..], "exposed PI prefix == {what}");
    let pc: [KoalaBear; 8] = bundle.proof.commitments.preprocessed.into();
    assert_eq!(&exposed[n..], &pc[..], "exposed PI tail == the inner proof's preprocessed commitment");
}

#[test]
fn specie_membership_block_proof_verifies_in_circuit() {
    eprintln!(
        "COMPILED AT: outer D = {}, inner D_INNER = {}",
        specie_fold::D, specie_fold::D_INNER
    );
    let bundle = make_membership_proof(8);

    let config = CircuitConfig::standard_recursion_config_kb();
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(config);
    let mut pw = PartialWitness::<KoalaBear>::new();

    let t0 = Instant::now();
    let pis = verify_membership_block_proof(&mut builder, &mut pw, &bundle);
    assert_eq!(pis.len(), 2 * N, "membership exposes (leaf(8) || root(8)) = 16 PIs");

    let data = builder.build::<C>();
    let build_secs = t0.elapsed().as_secs_f64();
    let t1 = Instant::now();
    let proof = data.prove(pw).expect("membership block-verifier circuit must prove");
    let prove_secs = t1.elapsed().as_secs_f64();
    data.verify(proof.clone())
        .expect("GoldiBear proof verifying the membership block proof must verify");

    assert_wrap_pis_are(&proof.public_inputs, &bundle, "leaf || root");

    println!("specie_membership_block_proof_verifies_in_circuit:");
    println!("  inner membership depth   = {}", bundle.depth);
    println!("  FRI queries verified     = {} (FULL query set)", NUM_QUERIES);
    println!("  exposed PIs (leaf||root) = {} elems", proof.public_inputs.len());
    println!("  GoldiBear circuit degree = 2^{}", data.common.degree_bits());
    println!("  BUILD wall time          = {build_secs:.3}s");
    println!("  PROVE wall time          = {prove_secs:.3}s");
}

#[test]
fn specie_ivc_step_measure_depth256() {
    const DEPTH: usize = 256;
    let (native_prove_secs, inner_degree_bits, native_proof_bytes) =
        time_native_membership_prove(DEPTH, 5);

    let bundle = make_membership_proof(DEPTH);
    assert_eq!(bundle.proof.degree_bits, inner_degree_bits);

    let config = CircuitConfig::standard_recursion_config_kb();
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(config);
    let mut pw = PartialWitness::<KoalaBear>::new();

    let t_build = Instant::now();
    let pis = verify_membership_block_proof(&mut builder, &mut pw, &bundle);
    assert_eq!(pis.len(), 2 * N, "membership exposes (leaf(8) || root(8)) = 16 PIs");
    let data = builder.build::<C>();
    let build_secs = t_build.elapsed().as_secs_f64();
    let verifier_degree_bits = data.common.degree_bits();

    let t_prove = Instant::now();
    let proof = data.prove(pw).expect("IVC-step verifier circuit must prove");
    let prove_secs = t_prove.elapsed().as_secs_f64();

    let t_verify = Instant::now();
    data.verify(proof.clone()).expect("the IVC-step GoldiBear proof must verify");
    let verify_secs = t_verify.elapsed().as_secs_f64();

    assert_wrap_pis_are(&proof.public_inputs, &bundle, "leaf || root");
    let recursive_proof_bytes = proof.to_bytes().len();

    println!("================ IVC STEP MEASUREMENT (this machine) ================");
    println!("[prove Specie block component] (native p3, the real depth-256 Poseidon2 Merkle membership):");
    println!("    inner AIR              = MembershipAir  ({WIDTH} cols, depth-{DEPTH} => 2^{inner_degree_bits} rows)");
    let (fp_lb, fp_q, fp_pow) = specie_fold::fri_params();
    println!("    FRI                    = {fp_q} queries, log_blowup={fp_lb}, pow_bits={fp_pow} (active mode)");
    println!("    native PROVE wall time = {native_prove_secs:.4}s  (median of 5)");
    println!("    native proof size      = {native_proof_bytes} bytes (serde_cbor)");
    println!("[verify it in-circuit = the IVC step] (GoldiBear Poseidon2KoalaBear recursion):");
    println!("    verifier circuit deg   = 2^{verifier_degree_bits}");
    println!("    BUILD wall time        = {build_secs:.4}s");
    println!("    PROVE wall time        = {prove_secs:.4}s   <== the IVC-step proving time");
    println!("    VERIFY wall time       = {verify_secs:.4}s");
    println!("    recursive proof size   = {recursive_proof_bytes} bytes");
    println!("    FRI queries verified   = {NUM_QUERIES} (FULL query set, all bound to native verify())");
    println!("===================================================================================");
}

#[test]
#[ignore = "on-demand performance measurement"]
fn specie_ivc_step_scaling_vs_height() {
    println!("===== IVC-STEP COST vs INNER TRACE HEIGHT (width fixed = {WIDTH} cols, {NUM_QUERIES} queries) =====");
    println!("  rows     inner_deg  verifier_deg   BUILD_s   PROVE_s   VERIFY_s");
    for &depth in &[256usize, 1024, 4096, 8192] {
        let bundle = make_membership_proof(depth);
        let inner_deg = bundle.proof.degree_bits;

        let config = CircuitConfig::standard_recursion_config_kb();
        let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(config);
        let mut pw = PartialWitness::<KoalaBear>::new();
        let t_build = Instant::now();
        let _pis = verify_membership_block_proof(&mut builder, &mut pw, &bundle);
        let data = builder.build::<C>();
        let build_s = t_build.elapsed().as_secs_f64();
        let vdeg = data.common.degree_bits();

        let t_prove = Instant::now();
        let proof = data.prove(pw).expect("IVC-step must prove");
        let prove_s = t_prove.elapsed().as_secs_f64();
        let t_verify = Instant::now();
        data.verify(proof).expect("IVC-step must verify");
        let verify_s = t_verify.elapsed().as_secs_f64();

        println!("  2^{:<2}     2^{:<6}  2^{:<10}  {:>6.2}   {:>6.2}   {:.4}",
                 depth.trailing_zeros(), inner_deg, vdeg, build_s, prove_s, verify_s);
    }
    println!("=> if PROVE_s is ~flat across 2^8..2^13, inner HEIGHT is a non-driver; only WIDTH matters.");
    println!("================================================================================");
}

#[test]
fn specie_transition_air_proves_and_verifies() {
    const DEPTH: usize = 256;
    let leaf_o: Word = core::array::from_fn(|j| KoalaBear::from_canonical_u64((j + 1) as u64));
    let leaf_n: Word = core::array::from_fn(|j| KoalaBear::from_canonical_u64((j + 41) as u64));
    let (_, sibs, bits) = demo_path(DEPTH);
    let (old_root, new_root) = t_compute_roots(&leaf_o, &leaf_n, &sibs, &bits);
    let trace = t_build_trace(&leaf_o, &leaf_n, &sibs, &bits);
    assert_eq!(trace.width(), T_WIDTH);
    assert_eq!(trace.height(), DEPTH);

    let config = make_config2();
    let mut pis = Vec::with_capacity(4 * N);
    pis.extend_from_slice(&leaf_o);
    pis.extend_from_slice(&leaf_n);
    pis.extend_from_slice(&old_root);
    pis.extend_from_slice(&new_root);

    let mut challenger = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &TransitionAir, &mut challenger, trace, &pis);
    let mut challenger = Challenger2::new(SpeciePerm16);
    verify(&config, &TransitionAir, &mut challenger, &proof, &pis)
        .expect("real Specie transition AIR (353 cols) must verify natively");
    println!("specie_transition_air depth={DEPTH}: WIDTH={T_WIDTH} (2x membership 181), native verify OK");
}

#[test]
fn specie_transition_ivc_step_measure() {
    const DEPTH: usize = 256;
    let bundle = make_transition_proof(DEPTH);
    let config = CircuitConfig::standard_recursion_config_kb();
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(config);
    let mut pw = PartialWitness::<KoalaBear>::new();
    let t_build = Instant::now();
    let pis = verify_transition_block_proof(&mut builder, &mut pw, &bundle);
    assert_eq!(pis.len(), 4 * N, "transition exposes 4N=32 PIs (leaf_o||leaf_n||old_root||new_root)");
    let data = builder.build::<C>();
    let build_s = t_build.elapsed().as_secs_f64();
    let vdeg = data.common.degree_bits();
    let t_prove = Instant::now();
    let proof = data.prove(pw).expect("transition IVC-step must prove");
    let prove_s = t_prove.elapsed().as_secs_f64();
    assert_wrap_pis_are(&proof.public_inputs, &bundle, "leaf_o||leaf_n||old_root||new_root");
    let t_verify = Instant::now();
    data.verify(proof).expect("transition IVC-step must verify");
    let verify_s = t_verify.elapsed().as_secs_f64();
    println!("===== TRANSITION IVC-STEP (real 353-col transition AIR, depth-{DEPTH}, {NUM_QUERIES} queries) =====");
    println!("  verifier_deg=2^{vdeg}  BUILD={build_s:.2}s  PROVE={prove_s:.2}s  VERIFY={verify_s:.4}s");
    println!("  WIDTH SLOPE: membership 181c -> 4.4s ; transition 353c (1.95x) -> {prove_s:.2}s");
}

#[test]
#[ignore = "on-demand performance measurement"]
fn specie_wide_ivc_step_sweep() {
    println!("===== IVC-STEP COST vs WIDTH (synthetic WideAir, depth-256, {NUM_QUERIES} queries) =====");
    println!("  cols     verifier_deg   BUILD_s   PROVE_s   VERIFY_s   (181=membership, 1098=block.rs)");
    for &width in &[181usize, 353, 512, 1098, 1634] {
        let bundle = make_wide_proof(width, 256);
        let (lqd, cs) = wide_ai(&bundle, width);
        let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_wide, constraints: &cs };
        let config = CircuitConfig::standard_recursion_config_kb();
        let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(config);
        let mut pw = PartialWitness::<KoalaBear>::new();
        let t_build = Instant::now();
        let _ = verify_membership_block_proof_with_pi(&mut builder, &mut pw, &bundle, &bundle.pis, false, false, false, false, false, false, &ai);
        let data = builder.build::<C>();
        let build_s = t_build.elapsed().as_secs_f64();
        let vdeg = data.common.degree_bits();
        let t_prove = Instant::now();
        let proof = data.prove(pw).expect("wide IVC-step must prove");
        let prove_s = t_prove.elapsed().as_secs_f64();
        let t_verify = Instant::now();
        data.verify(proof).expect("wide IVC-step must verify");
        let verify_s = t_verify.elapsed().as_secs_f64();
        println!("  {:<6}   2^{:<10}  {:>6.2}   {:>6.2}   {:.4}", width, vdeg, build_s, prove_s, verify_s);
    }
    println!("  => if PROVE_s is ~flat 181->1634 cols, width is confirmed a non-driver at full block width.");
}

#[test]
#[ignore = "on-demand performance measurement"]
fn specie_multiperm_ivc_step_sweep() {
    println!("===== IVC-STEP COST vs PERM COUNT (synthetic, depth-256, {NUM_QUERIES} queries) =====");
    println!("  perms  width   verifier_deg   BUILD_s   PROVE_s   VERIFY_s   (1=membership, 6=block.rs)");
    for &k in &[1usize, 2, 4, 6, 8] {
        let bundle = make_multiperm_proof(k, 256);
        let (lqd, cs) = multiperm_ai(&bundle, k);
        let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_mp, constraints: &cs };
        let config = CircuitConfig::standard_recursion_config_kb();
        let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(config);
        let mut pw = PartialWitness::<KoalaBear>::new();
        let t_build = Instant::now();
        let _ = verify_membership_block_proof_with_pi(&mut builder, &mut pw, &bundle, &bundle.pis, false, false, false, false, false, false, &ai);
        let data = builder.build::<C>();
        let build_s = t_build.elapsed().as_secs_f64();
        let vdeg = data.common.degree_bits();
        let t_prove = Instant::now();
        let proof = data.prove(pw).expect("multiperm IVC-step must prove");
        let prove_s = t_prove.elapsed().as_secs_f64();
        let t_verify = Instant::now();
        data.verify(proof).expect("multiperm IVC-step must verify");
        let verify_s = t_verify.elapsed().as_secs_f64();
        println!("  {:<5}  {:<6}  2^{:<10}  {:>6.2}   {:>6.2}   {:.4}", k, k * MP_STRIDE, vdeg, build_s, prove_s, verify_s);
    }
    println!("  => K=6 ~= block.rs (6 perms/row); this is the real full-block AIR-eval IVC-step cost @ {NUM_QUERIES}q.");
}
#[test]
#[ignore = "on-demand performance measurement"]
fn ivc_split_experiment() {
    println!("===== IVC SPLIT EXPERIMENT — verify M proofs of k perms in ONE fold, total=6 ({NUM_QUERIES} q) =====");
    println!("  config      total_perms  verifier_deg   BUILD_s   PROVE_s");
    for &(m, k) in &[(1usize, 6usize), (2, 3), (3, 2), (6, 1)] {
        let bundles: Vec<MembershipBundle> = (0..m).map(|_| make_multiperm_proof(k, 256)).collect();
        let ais: Vec<(usize, Vec<SymbolicExpression<KoalaBear>>)> =
            bundles.iter().map(|b| multiperm_ai(b, k)).collect();
        let config = CircuitConfig::standard_recursion_config_kb();
        let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(config);
        let mut pw = PartialWitness::<KoalaBear>::new();
        let t_build = Instant::now();
        for (b, (lqd, cs)) in bundles.iter().zip(&ais) {
            let ai = AirInputs { log_quotient_degree: *lqd, folded_fn: native_folded_mp, constraints: cs };
            let _ = verify_membership_block_proof_with_pi(&mut builder, &mut pw, b, &b.pis, false, false, false, false, false, false, &ai);
        }
        let data = builder.build::<C>();
        let build_s = t_build.elapsed().as_secs_f64();
        let vdeg = data.common.degree_bits();
        let t_prove = Instant::now();
        let proof = data.prove(pw).expect("split-IVC must prove");
        let prove_s = t_prove.elapsed().as_secs_f64();
        data.verify(proof).expect("split-IVC must verify");
        println!("  M={} k={}      {:<11}  2^{:<10}  {:>6.2}   {:>6.2}", m, k, m * k, vdeg, build_s, prove_s);
    }
    println!("  => lowest PROVE_s @ constant total=6 perms = the optimal split granularity (thin vs fat).");
}

#[test]
fn specie_sel_preprocessed_verifies_in_circuit() {
    let bundle = make_sel_proof(256);
    let (lqd, cs) = sel_ai(&bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_sel, constraints: &cs };
    let config = CircuitConfig::standard_recursion_config_kb();
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(config);
    let mut pw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(
        &mut builder, &mut pw, &bundle, &bundle.pis, false, false, false, false, false, false, &ai,
    );
    let data = builder.build::<C>();
    let proof = data.prove(pw).expect("sel IVC-step (real preprocessed) must prove");
    data.verify(proof).expect("sel IVC-step must verify");
}

#[test]
fn specie_block_shape_ivc_step_measure() {
    println!(
        "===== FULL-BLOCK-SHAPE IVC-STEP (6 perms + 11 preprocessed selectors + {BLOCK_WIDTH} cols, depth-256, {NUM_QUERIES}q) ====="
    );
    let bundle = make_block_shape_proof(256);
    let (lqd, cs) = block_shape_ai(&bundle);
    let ai =
        AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_blockshape, constraints: &cs };
    let config = CircuitConfig::standard_recursion_config_kb();
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(config);
    let mut pw = PartialWitness::<KoalaBear>::new();
    let t_build = Instant::now();
    let _ = verify_membership_block_proof_with_pi(
        &mut builder, &mut pw, &bundle, &bundle.pis, false, false, false, false, false, false, &ai,
    );
    let data = builder.build::<C>();
    let build_s = t_build.elapsed().as_secs_f64();
    let vdeg = data.common.degree_bits();
    let t_prove = Instant::now();
    let proof = data.prove(pw).expect("block-shape IVC-step must prove");
    let prove_s = t_prove.elapsed().as_secs_f64();
    let t_verify = Instant::now();
    data.verify(proof).expect("block-shape IVC-step must verify");
    let verify_s = t_verify.elapsed().as_secs_f64();
    println!(
        "  verifier_deg=2^{vdeg}  BUILD={build_s:.2}s  PROVE={prove_s:.2}s  VERIFY={verify_s:.4}s"
    );
    println!("  COST CHARACTERIZATION (28q, depth-256):");
    println!("   - 11 preprocessed selectors are ESSENTIALLY FREE (== dummy-preprocessed multiperm K=6).");
    println!("   - 6-perm CORE @ 984 cols = 2^17, ~12s (fits under the boundary).");
    println!("   - full 1098 cols tips 2^17 -> 2^18 (cost is POWER-OF-2 QUANTIZED, ~4x per step):");
    println!("       no perm-gate: ~43s ; USE_EXTERNAL_PERMUTATION_GATE=true (field-agnostic, safe): ~33s.");
    println!("   - to land single-digit at the full 1098 width: also port the INTERNAL-perm gate to");
    println!("     KoalaBear's optimized diagonal (the fork's is BabyBear-specific) to cross back under 2^17.");
    println!("   Either way: CONSTANT-SIZE, ~ms verify, far under the 600-1200s block budget.");
}

#[test]
fn specie_ivc_fold_step() {
    use plonky2::plonk::circuit_data::CircuitData;
    use plonky2::plonk::proof::ProofWithPublicInputs;

    let bundle = make_membership_proof(8);
    let mut ib = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut ipw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof(&mut ib, &mut ipw, &bundle);
    let inner_data = ib.build::<C>();
    let inner_proof = inner_data.prove(ipw).expect("inner IVC-step must prove");
    inner_data.verify(inner_proof.clone()).expect("inner IVC-step must verify");

    fn fold_step(
        inner_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
        inner_vd: &plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>,
        inner_proof: &ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    ) -> (CircuitData<KoalaBear, C, D, NHO>, ProofWithPublicInputs<KoalaBear, C, D, NHO>) {
        let mut ob =
            CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
        let mut opw = PartialWitness::<KoalaBear>::new();
        let pt = ob.add_virtual_proof_with_pis(inner_common);
        opw.set_proof_with_pis_target(&pt, inner_proof);
        let ivd = ob.add_virtual_verifier_data(inner_common.config.fri_config.cap_height);
        opw.set_cap_target(&ivd.constants_sigmas_cap, &inner_vd.constants_sigmas_cap);
        opw.set_hash_target(ivd.circuit_digest, inner_vd.circuit_digest);
        ob.verify_proof::<C>(&pt, &ivd, inner_common);
        let od = ob.build::<C>();
        let op = od.prove(opw).expect("IVC fold step must prove");
        od.verify(op.clone()).expect("IVC fold step must verify");
        (od, op)
    }

    let (fold1_data, fold1_proof) =
        fold_step(&inner_data.common, &inner_data.verifier_only, &inner_proof);
    let (fold2_data, fold2_proof) =
        fold_step(&fold1_data.common, &fold1_data.verifier_only, &fold1_proof);
    let (fold3_data, _fold3_proof) =
        fold_step(&fold2_data.common, &fold2_data.verifier_only, &fold2_proof);

    let (inner_k, f1_k, f2_k, f3_k) = (
        inner_data.common.degree_bits(),
        fold1_data.common.degree_bits(),
        fold2_data.common.degree_bits(),
        fold3_data.common.degree_bits(),
    );
    println!("IVC FOLD: inner 2^{inner_k} -> folds 2^{f1_k}, 2^{f2_k}, 2^{f3_k} (all prove+verify)");
    assert!(
        f2_k <= f1_k + 1,
        "second fold may add at most one degree bit (2^{f2_k} vs 2^{f1_k})"
    );
    assert_eq!(f3_k, f2_k, "recursive circuit size must stabilize after the second fold");
}

#[test]
fn specie_cyclic_ivc_fold_loop() {
    use p3_field::PrimeField32;
    use plonky2::iop::witness::WitnessWrite;
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;

    let mut common = common_data_for_recursion_kb();
    let mut iters = 0;
    let (cyc, tgts) = loop {
        let (data, tgts) = build_cyclic_ivc_common(&common);
        iters += 1;
        if data.common == common {
            break (data, tgts);
        }
        assert!(iters < 12, "cyclic common_data fixed-point did not converge in {iters} iterations");
        common = data.common;
    };
    let CycTargets { condition, inner, verifier_data_target, common: rec_common } = tgts;
    let fold_k = cyc.common.degree_bits();
    println!("CYCLIC IVC: common fixed point reached in {iters} iteration(s); circuit 2^{fold_k}");

    let r0 = [KoalaBear::zero(), KoalaBear::one(), KoalaBear::two(), KoalaBear::from_canonical_usize(3),
              KoalaBear::from_canonical_usize(4), KoalaBear::from_canonical_usize(5),
              KoalaBear::from_canonical_usize(6), KoalaBear::from_canonical_usize(7)];
    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    pw.set_proof_with_pis_target::<C, D, NHO>(
        &inner,
        &cyclic_base_proof(&rec_common, &cyc.verifier_only, r0.into_iter().enumerate().collect()),
    );
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    let mut proof = cyc.prove(pw).expect("base fold must prove");
    check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
    cyc.verify(proof.clone()).expect("base fold must verify");

    for _ in 0..4 {
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target(&inner, &proof);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        proof = cyc.prove(pw).expect("fold step must prove");
        check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
        cyc.verify(proof.clone()).expect("fold step must verify");
    }
    let final_height = proof.public_inputs[2 * NHO].as_canonical_u32() as u64;
    println!(
        "CYCLIC IVC FOLD: 5 blocks folded into ONE constant-size 2^{fold_k} proof; height PI = {final_height}; \
         same circuit/VK at every depth ⇒ unbounded whole-chain IVC at fixed cost."
    );
    assert_eq!(final_height, 5, "height PI must equal the number of folded blocks");
}

#[test]
fn specie_cyclic_ivc_fold_loop_with_block_verify() {
    use p3_field::PrimeField32;
    use plonky2::iop::witness::WitnessWrite;
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;

    let bundle = make_membership_proof(8);
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof(&mut bb, &mut bpw, &bundle);
    let block_data = bb.build::<C>();
    let block_proof = block_data.prove(bpw).expect("wrapped block proof must prove");
    block_data.verify(block_proof.clone()).expect("wrapped block proof must verify");
    let block_k = block_data.common.degree_bits();
    let proven_root: Vec<KoalaBear> = block_proof.public_inputs[NHO..2 * NHO].to_vec();

    let mut common = common_data_for_recursion_kb();
    let mut iters = 0;
    let (cyc, tgts) = loop {
        let (data, tgts) = build_cyclic_ivc_block(&common, &block_data.common);
        iters += 1;
        if data.common == common {
            break (data, tgts);
        }
        assert!(iters < 12, "block-welded cyclic common_data did not converge in {iters} iters");
        common = data.common;
    };
    let CycBlockTargets { condition, inner, block, block_vd, verifier_data_target, common: rec_common } =
        tgts;
    let fold_k = cyc.common.degree_bits();
    println!(
        "CYCLIC IVC + BLOCK VERIFY: block step 2^{block_k}; cyclic common fixed point in {iters} iter(s); fold circuit 2^{fold_k}"
    );

    let set_block = |pw: &mut PartialWitness<KoalaBear>| {
        pw.set_proof_with_pis_target(&block, &block_proof);
        pw.set_cap_target(&block_vd.constants_sigmas_cap, &block_data.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_vd.circuit_digest, block_data.verifier_only.circuit_digest);
    };

    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    pw.set_proof_with_pis_target::<C, D, NHO>(
        &inner,
        &cyclic_base_proof(&rec_common, &cyc.verifier_only, Default::default()),
    );
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    set_block(&mut pw);
    let mut proof = cyc.prove(pw).expect("base block-fold must prove");
    check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
    cyc.verify(proof.clone()).expect("base block-fold must verify");
    assert_eq!(&proof.public_inputs[0..NHO], proven_root.as_slice(), "R_latest must equal the proven block root");

    for _ in 0..4 {
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target(&inner, &proof);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_block(&mut pw);
        proof = cyc.prove(pw).expect("block-fold step must prove");
        check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
        cyc.verify(proof.clone()).expect("block-fold step must verify");
    }
    let final_height = proof.public_inputs[NHO].as_canonical_u32() as u64;
    assert_eq!(&proof.public_inputs[0..NHO], proven_root.as_slice(), "R_latest stays the proven block root");
    println!(
        "CYCLIC IVC + BLOCK VERIFY: 5 blocks folded into ONE constant-size 2^{fold_k} proof, each step \
         verifying a REAL in-circuit block proof; height PI = {final_height}, R_latest = proven block root."
    );
    assert_eq!(final_height, 5, "height PI must equal the number of folded blocks");
}

#[test]
fn specie_cyclic_ivc_transition_chain() {
    use p3_field::PrimeField32;
    use plonky2::iop::witness::WitnessWrite;
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;

    const NBLOCKS: usize = 3;
    let chain = make_transition_chain(8, NBLOCKS);
    for k in 0..NBLOCKS - 1 {
        assert_eq!(&chain[k].pis[3 * N..4 * N], &chain[k + 1].pis[2 * N..3 * N], "block {k} new_root must equal block {} old_root", k + 1);
    }
    let genesis_root: Vec<KoalaBear> = chain[0].pis[2 * N..3 * N].to_vec();
    let tip_root: Vec<KoalaBear> = chain[NBLOCKS - 1].pis[3 * N..4 * N].to_vec();

    let wraps: Vec<_> = chain.iter().map(wrap_transition_block).collect();
    let block_common = wraps[0].0.common.clone();
    for (k, (d, _)) in wraps.iter().enumerate() {
        assert_eq!(d.common, block_common, "wrap {k} common must match (distinct blocks, one circuit)");
        assert_eq!(d.verifier_only.circuit_digest, wraps[0].0.verifier_only.circuit_digest, "wrap {k} VK must match");
    }
    let block_k = block_common.degree_bits();

    let mut common = common_data_for_recursion_kb();
    let mut iters = 0;
    let (cyc, tgts) = loop {
        let (data, tgts) = build_cyclic_ivc_transition(&common, &block_common, 2 * N, 3 * N);
        iters += 1;
        if data.common == common {
            break (data, tgts);
        }
        assert!(iters < 12, "transition cyclic common did not converge in {iters} iters");
        common = data.common;
    };
    let CycBlockTargets { condition, inner, block, block_vd, verifier_data_target, common: rec_common } =
        tgts;
    let fold_k = cyc.common.degree_bits();
    println!(
        "CYCLIC IVC TRANSITION CHAIN: block step 2^{block_k}; cyclic common fixed point in {iters} iter(s); fold circuit 2^{fold_k}"
    );

    let set_block = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
        let (bd, bp) = &wraps[idx];
        pw.set_proof_with_pis_target(&block, bp);
        pw.set_cap_target(&block_vd.constants_sigmas_cap, &bd.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_vd.circuit_digest, bd.verifier_only.circuit_digest);
    };

    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    pw.set_proof_with_pis_target::<C, D, NHO>(
        &inner,
        &cyclic_base_proof(
            &rec_common,
            &cyc.verifier_only,
            (0..NHO).map(|i| (i, genesis_root[i])).collect(),
        ),
    );
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    set_block(&mut pw, 0);
    let mut proof = cyc.prove(pw).expect("base transition-fold must prove");
    check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
    cyc.verify(proof.clone()).expect("base transition-fold must verify");

    for idx in 1..NBLOCKS {
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target(&inner, &proof);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_block(&mut pw, idx);
        proof = cyc.prove(pw).expect("transition-fold step must prove");
        check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
        cyc.verify(proof.clone()).expect("transition-fold step must verify");
    }

    let final_initial: Vec<KoalaBear> = proof.public_inputs[0..NHO].to_vec();
    let final_latest: Vec<KoalaBear> = proof.public_inputs[NHO..2 * NHO].to_vec();
    let final_height = proof.public_inputs[2 * NHO].as_canonical_u32() as u64;
    assert_eq!(final_initial, genesis_root, "R_initial PI must equal the chain genesis root");
    assert_eq!(final_latest, tip_root, "R_latest PI must equal the chain tip root");
    assert_eq!(final_height, NBLOCKS as u64, "height PI must equal the number of chained blocks");
    println!(
        "CYCLIC IVC TRANSITION CHAIN: {NBLOCKS} DISTINCT transition blocks folded into ONE 2^{fold_k} proof; \
         R_initial = genesis, R_latest = tip, height = {final_height}; each step verifies a real in-circuit \
         transition proof and binds R_in == old_root => honest R_in->R_out IVC."
    );
}

#[test]
fn specie_cyclic_ivc_two_root_chain() {
    use p3_field::PrimeField32;
    use plonky2::iop::witness::WitnessWrite;
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;

    const NBLOCKS: usize = 3;
    let chain_a = make_transition_chain_seeded(8, NBLOCKS, 0);
    let chain_b = make_transition_chain_seeded(8, NBLOCKS, 1);
    let genesis_a: Vec<KoalaBear> = chain_a[0].pis[2 * N..3 * N].to_vec();
    let tip_a: Vec<KoalaBear> = chain_a[NBLOCKS - 1].pis[3 * N..4 * N].to_vec();
    let genesis_b: Vec<KoalaBear> = chain_b[0].pis[2 * N..3 * N].to_vec();
    let tip_b: Vec<KoalaBear> = chain_b[NBLOCKS - 1].pis[3 * N..4 * N].to_vec();
    assert_ne!(genesis_a, genesis_b, "the two components must carry independent roots");

    let wraps_a: Vec<_> = chain_a.iter().map(wrap_transition_block).collect();
    let wraps_b: Vec<_> = chain_b.iter().map(wrap_transition_block).collect();
    let block_common = wraps_a[0].0.common.clone();
    assert_eq!(wraps_b[0].0.common, block_common, "both components share one wrap circuit (same AIR shape)");

    let mut common = common_data_for_recursion_kb();
    let mut iters = 0;
    let (cyc, tgts) = loop {
        let (data, tgts) = build_cyclic_ivc_transition2(&common, &block_common, 2 * N, 3 * N);
        iters += 1;
        if data.common == common { break (data, tgts); }
        assert!(iters < 12, "two-root cyclic common did not converge in {iters} iters");
        common = data.common;
    };
    let CycBlock2Targets { condition, inner, block_a, block_a_vd, block_b, block_b_vd, verifier_data_target, common: rec_common } = tgts;
    let fold_k = cyc.common.degree_bits();
    println!("TWO-ROOT IVC: cyclic common fixed point in {iters} iter(s); fold circuit 2^{fold_k}");

    let set_blocks = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
        let (da, pa) = &wraps_a[idx];
        pw.set_proof_with_pis_target(&block_a, pa);
        pw.set_cap_target(&block_a_vd.constants_sigmas_cap, &da.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_a_vd.circuit_digest, da.verifier_only.circuit_digest);
        let (db, pb) = &wraps_b[idx];
        pw.set_proof_with_pis_target(&block_b, pb);
        pw.set_cap_target(&block_b_vd.constants_sigmas_cap, &db.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_b_vd.circuit_digest, db.verifier_only.circuit_digest);
    };

    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(
        &rec_common, &cyc.verifier_only,
        (0..NHO).map(|i| (i, genesis_a[i])).chain((0..NHO).map(|i| (2 * NHO + i, genesis_b[i]))).collect(),
    ));
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    set_blocks(&mut pw, 0);
    let mut proof = cyc.prove(pw).expect("base two-root fold must prove");
    check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
    cyc.verify(proof.clone()).expect("base two-root fold must verify");

    for idx in 1..NBLOCKS {
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target(&inner, &proof);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_blocks(&mut pw, idx);
        proof = cyc.prove(pw).expect("two-root fold step must prove");
        check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
        cyc.verify(proof.clone()).expect("two-root fold step must verify");
    }

    let f_ia: Vec<KoalaBear> = proof.public_inputs[0..NHO].to_vec();
    let f_la: Vec<KoalaBear> = proof.public_inputs[NHO..2 * NHO].to_vec();
    let f_ib: Vec<KoalaBear> = proof.public_inputs[2 * NHO..3 * NHO].to_vec();
    let f_lb: Vec<KoalaBear> = proof.public_inputs[3 * NHO..4 * NHO].to_vec();
    let f_h = proof.public_inputs[4 * NHO].as_canonical_u32() as u64;
    assert_eq!(f_ia, genesis_a, "component A initial == genesis A");
    assert_eq!(f_la, tip_a, "component A latest == tip A");
    assert_eq!(f_ib, genesis_b, "component B initial == genesis B");
    assert_eq!(f_lb, tip_b, "component B latest == tip B");
    assert_eq!(f_h, NBLOCKS as u64, "height == #blocks");
    println!("TWO-ROOT IVC CHAIN: {NBLOCKS} blocks, TWO independent reduced-state roots folded into ONE 2^{fold_k} proof; both advance genesis->tip at fixed cost.");
}

#[test]
fn specie_block24_verifies_under_fold_config() {
    use specie_prover::air::block_tx24::{self as pb24, BlockAir as BA24, Op as O24, Seg as S24};
    use specie_prover::poseidon2_w24::Consts24 as C24;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let c = C24::frozen();
    let w = |k: u64| -> [KoalaBear; 12] {
        core::array::from_fn(|j| KoalaBear::from_canonical_u64(k * 12 + j as u64 + 1))
    };
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a_in = 101u64;
    let a_out = a_in - rfee;
    let segs = vec![
        S24 { op: O24::CoinbaseInsert, amount: 50, owner: w(1), salt: pb24::standalone_cb_salt(&c, 0) },
        S24 { op: O24::InputDelete, amount: a_in, owner: w(3), salt: w(4) },
        S24 { op: O24::OutputInsert, amount: a_out, owner: w(5), salt: w(6) },
    ];
    let (trace, r_old, r_new) = pb24::build_trace(&c, 30, 50, &segs);
    let air = BA24 { c: c.clone(), depth: 30, segs: 3,
        ops: vec![O24::CoinbaseInsert, O24::InputDelete, O24::OutputInsert], economics: true, derive_emission: false, height: 0  };
    let pis = pb24::public_inputs(&c, &r_old, &r_new, 50, &segs);
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut ch, &proof, &pis)
        .expect("block_tx24 (width-24) proof must verify under the FOLD config (make_config2)");
    println!("===== block_tx24 (width-24 integrated block AIR, {}-col) PROVES + VERIFIES under the recursion fold config make_config2 — the generic GoldiBear verifier consumes it unchanged (R is now {}-limb) =====",
        pb24::WIDTH, specie_prover::poseidon2_w24::N2);
}
#[test]
fn specie_block24_wrap_verifies_in_circuit() {
    let bundle = make_real_block_proof24(1);
    let (data, _proof) = wrap_real_block_tx24(&bundle);
    println!("===== block_tx24 (width-24, {}-col) VERIFIED IN-CIRCUIT via the generic GoldiBear fold wrap; wrap circuit 2^{} =====",
        specie_prover::air::block_tx24::WIDTH, data.common.degree_bits());
}
#[test]
fn specie_real_block24_cyclic_chain() {
    use p3_field::PrimeField32;
    use plonky2::iop::witness::WitnessWrite;
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;
    const RW: usize = 12;
    const NBLOCKS: usize = 2;
    let (chain, genesis, tip) = make_real_block_chain24(NBLOCKS);
    let wraps: Vec<_> = chain.iter().map(wrap_real_block_tx24).collect();
    let block_common = wraps[0].0.common.clone();
    let block_k = block_common.degree_bits();
    let mut common = common_data_for_recursion_kb();
    let mut iters = 0;
    let (cyc, tgts) = loop {
        let (data, tgts) = build_cyclic_ivc_transition_n12(&common, &block_common, 0, RW, false);
        iters += 1;
        if data.common == common { break (data, tgts); }
        assert!(iters < 12, "block_tx24 cyclic common did not converge");
        common = data.common;
    };
    let CycBlockTargets { condition, inner, block, block_vd, verifier_data_target, common: rec_common } = tgts;
    let fold_k = cyc.common.degree_bits();
    let set_block = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
        let (bd, bp) = &wraps[idx];
        pw.set_proof_with_pis_target(&block, bp);
        pw.set_cap_target(&block_vd.constants_sigmas_cap, &bd.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_vd.circuit_digest, bd.verifier_only.circuit_digest);
    };
    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(&rec_common, &cyc.verifier_only, (0..RW).map(|i| (i, genesis[i])).collect()));
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    set_block(&mut pw, 0);
    let mut proof = cyc.prove(pw).expect("base block_tx24 fold must prove");
    check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
    cyc.verify(proof.clone()).expect("base block_tx24 fold must verify");
    for idx in 1..NBLOCKS {
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target(&inner, &proof);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_block(&mut pw, idx);
        proof = cyc.prove(pw).expect("block_tx24 fold step must prove");
        cyc.verify(proof.clone()).expect("block_tx24 fold step must verify");
    }
    assert_eq!(&proof.public_inputs[0..RW], &genesis[..], "R_initial == genesis (all 12 limbs)");
    assert_eq!(&proof.public_inputs[RW..2 * RW], &tip[..], "R_latest == chain tip (all 12 limbs)");
    assert_eq!(proof.public_inputs[2 * RW].as_canonical_u32() as u64, NBLOCKS as u64, "height == NBLOCKS");
    println!("===== WIDTH-24 WHOLE-CHAIN IVC: {NBLOCKS} block_tx24 proofs (2000-col) folded into ONE 2^{fold_k} cyclic proof; 12-LIMB R threaded (R_initial==genesis, R_latest==tip); block wrap 2^{block_k} =====");
}

#[test]
fn specie_ivc_nonmem_ordering_fold() {
    let (splice_bundle, low_v, low_next, idx, key) = make_real_nullifier_splice_proof24();
    let nonmem_bundle = make_real_nonmem_proof24(&low_v, &key, &low_next, idx);
    assert_eq!(&nonmem_bundle.pis[0..12], &splice_bundle.pis[0..12], "leaf_old binding holds natively");

    let (splice_data, splice_proof) = wrap_real_registry24(&splice_bundle);
    let (nonmem_data, nonmem_proof) = wrap_real_nonmem24(&nonmem_bundle);

    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let sp = builder.add_virtual_proof_with_pis(&splice_data.common);
    let sp_vd = builder.add_virtual_verifier_data(splice_data.common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&sp, &sp_vd, &splice_data.common);
    let np = builder.add_virtual_proof_with_pis(&nonmem_data.common);
    let np_vd = builder.add_virtual_verifier_data(nonmem_data.common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&np, &np_vd, &nonmem_data.common);
    for i in 0..12 {
        builder.connect(sp.public_inputs[i], np.public_inputs[i]);
    }
    let data = builder.build::<C>();
    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&sp, &splice_proof);
    pw.set_cap_target(&sp_vd.constants_sigmas_cap, &splice_data.verifier_only.constants_sigmas_cap);
    pw.set_hash_target(sp_vd.circuit_digest, splice_data.verifier_only.circuit_digest);
    pw.set_proof_with_pis_target(&np, &nonmem_proof);
    pw.set_cap_target(&np_vd.constants_sigmas_cap, &nonmem_data.verifier_only.constants_sigmas_cap);
    pw.set_hash_target(np_vd.circuit_digest, nonmem_data.verifier_only.circuit_digest);
    let proof = data.prove(pw).expect("the NonMem fold (splice + ordering weld, leaf-bound) must prove");
    data.verify(proof).expect("the NonMem fold must verify");

    {
        use specie_prover::air::nonmem_order24 as no;
        use specie_prover::nullifier_w24::leaf_hash_12;
        use specie_prover::poseidon2_w24::Consts24 as C24;
        let c = C24::frozen();
        let bad_leaf = leaf_hash_12(&c, &key, &low_next, idx);
        let bad_pis = no::public_inputs(&bad_leaf, &key, &key, &low_next, idx);
        let bad_trace = no::build_trace(&c, &key, &key, &low_next, idx, 2);
        let config = make_config2();
        let air = nonmem24_air();
        let mut ch = Challenger2::new(SpeciePerm16);
        let bad_proof = prove(&config, &air, &mut ch, bad_trace, &bad_pis);
        let mut chv = Challenger2::new(SpeciePerm16);
        assert!(verify(&config, &air, &mut chv, &bad_proof, &bad_pis).is_err(),
            "a forged ordering (low_v !< key) has NO valid weld proof — the fold is unbuildable");
    }
    println!("IVC FOLD: composed NonMem (splice + ordering weld, leaf_old-bound) verified in-circuit; forged ordering has no foldable proof");
}

#[test]
fn specie_ivc_balance_weld_fold() {
    use specie_prover::poseidon2_w24::Consts24 as C24;
    use specie_prover::registry_w24::Registry;
    let c = C24::frozen();
    let a_lock = 50_000u64;
    let mut reg = Registry::seeded();
    let cid: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(10 + i as u32));
    let ia = reg.register(&cid, &cid).unwrap();
    reg.credit(&cid, 100_000).unwrap();
    let e_old = reg.leaves[&ia].clone();
    let mut e_new = e_old.clone();
    e_new.balance = e_old.balance + a_lock;
    e_new.mono = e_old.mono + 1;

    let leaf_old_bundle = make_real_regleaf_proof24(&e_old);
    let leaf_new_bundle = make_real_regleaf_proof24(&e_new);
    let bal_bundle = make_real_balance_proof24(e_old.balance, e_new.balance, a_lock, false);
    let mono_bundle = {
        use specie_prover::air::mono_advance24 as ma;
        let pis = ma::public_inputs(e_old.mono, e_new.mono);
        let trace = ma::build_trace(e_old.mono, e_new.mono, 2);
        let depth = trace.height();
        let air = ma::MonoAdvance24Air;
        let mut ch = Challenger2::new(SpeciePerm16);
        let proof = prove(&make_config2(), &air, &mut ch, trace, &pis);
        let mut chv = Challenger2::new(SpeciePerm16);
        verify(&make_config2(), &air, &mut chv, &proof, &pis).expect("mono advance verifies natively");
        MembershipBundle { proof, pis, depth }
    };
    assert_eq!(&leaf_old_bundle.pis[26..30], &bal_bundle.pis[0..4], "bal_old binding holds natively");
    assert_eq!(&leaf_new_bundle.pis[26..30], &bal_bundle.pis[4..8], "bal_new binding holds natively");
    assert_eq!(&leaf_old_bundle.pis[24..26], &mono_bundle.pis[0..2], "mono_old binding holds natively");
    assert_eq!(&leaf_new_bundle.pis[24..26], &mono_bundle.pis[2..4], "mono_new binding holds natively");

    let (lo_data, lo_proof) = wrap_real_regleaf24(&leaf_old_bundle);
    let (ln_data, ln_proof) = wrap_real_regleaf24(&leaf_new_bundle);
    let (bw_data, bw_proof) = wrap_real_balance24(&bal_bundle);
    let (mo_data, mo_proof) = wrap_real_mono24(&mono_bundle);

    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mkv = |b: &mut CircuitBuilder<KoalaBear, D, NHO>, common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>| {
        let p = b.add_virtual_proof_with_pis(common);
        let vd = b.add_virtual_verifier_data(common.config.fri_config.cap_height);
        b.verify_proof::<C>(&p, &vd, common);
        (p, vd)
    };
    let (lo, lo_vd) = mkv(&mut builder, &lo_data.common);
    let (ln, ln_vd) = mkv(&mut builder, &ln_data.common);
    let (bw, bw_vd) = mkv(&mut builder, &bw_data.common);
    let (mo, mo_vd) = mkv(&mut builder, &mo_data.common);
    for i in 0..4 {
        builder.connect(lo.public_inputs[26 + i], bw.public_inputs[i]);
        builder.connect(ln.public_inputs[26 + i], bw.public_inputs[4 + i]);
    }
    for i in 0..2 {
        builder.connect(lo.public_inputs[24 + i], mo.public_inputs[i]);
        builder.connect(ln.public_inputs[24 + i], mo.public_inputs[2 + i]);
    }
    let data = builder.build::<C>();
    let mut pw = PartialWitness::new();
    let set = |pw: &mut PartialWitness<KoalaBear>, p: &plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>, vd: &plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>, dat: &plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, pr: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>| {
        pw.set_proof_with_pis_target(p, pr);
        pw.set_cap_target(&vd.constants_sigmas_cap, &dat.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(vd.circuit_digest, dat.verifier_only.circuit_digest);
    };
    set(&mut pw, &lo, &lo_vd, &lo_data, &lo_proof);
    set(&mut pw, &ln, &ln_vd, &ln_data, &ln_proof);
    set(&mut pw, &bw, &bw_vd, &bw_data, &bw_proof);
    set(&mut pw, &mo, &mo_vd, &mo_data, &mo_proof);
    let proof = data.prove(pw).expect("the balance fold (leaf-decode + balance weld + mono, bound) must prove");
    data.verify(proof).expect("the balance fold must verify");

    {
        use specie_prover::air::balance_weld24 as bw2;
        let over = e_old.balance + a_lock + 1_000_000_000_000;
        let pis = bw2::public_inputs(e_old.balance, over, a_lock, false);
        let trace = bw2::build_trace(e_old.balance, over, a_lock, false, 2);
        let air = bw2::BalanceWeld24Air;
        let mut ch = Challenger2::new(SpeciePerm16);
        let bad = prove(&make_config2(), &air, &mut ch, trace, &pis);
        let mut chv = Challenger2::new(SpeciePerm16);
        assert!(verify(&make_config2(), &air, &mut chv, &bad, &pis).is_err(),
            "an over-credit has no valid balance-weld proof — the fold is unbuildable");
    }
    println!("IVC FOLD: registry balance weld (bound to leaf decode) verified in-circuit; over-credit has no foldable proof");
}

#[test]
fn specie_composed_lock_component_binds_digest_and_credit() {
    use specie_prover::air::block_tx24::{bridge_op_digest_of, Op, Seg};
    use specie_prover::poseidon2_w24::{Consts24, ZERO12};
    let (_wrap, old_root, new_root, bd_out, mint) = make_one_composed_lock24();
    assert_ne!(old_root, new_root, "the lock's registry credit must advance the registryRoot");
    let c = Consts24::frozen();
    let segs = vec![Seg { op: Op::BridgeLock, amount: 25_000, owner: mint, salt: ZERO12 }];
    let prev = specie_prover::air::block_tx24::set_trace_slots(Some(vec![0u32; segs.len()]));
    let native = bridge_op_digest_of(&c, &segs, &[]);
    specie_prover::air::block_tx24::set_trace_slots(prev);
    assert_eq!(
        bd_out.to_vec(),
        native.to_vec(),
        "composed-lock bd_out == native bridge_op_digest (the digest⟷block binding the fold weld asserts)"
    );
}

#[test]
fn specie_composed_debit_component_advances_registry() {
    let (_wrap, old_root, new_root, _cid, _amount) = make_one_composed_debit24();
    assert_ne!(old_root, new_root, "the release debit must advance the registryRoot");
}

#[test]
fn specie_composed_release_nullifier_binds_chain_sep_key() {
    let (wrap, old_root, new_root, nf, chain_id) = make_one_composed_release_nullifier24();
    assert_ne!(old_root, new_root, "the chain-separated nullifier insert must advance the nullifierRoot");
    assert_eq!(wrap.1.public_inputs[24..36].to_vec(), nf.to_vec(), "exposed nf");
    assert_eq!(wrap.1.public_inputs[36..48].to_vec(), chain_id.to_vec(), "exposed chain_id");
}

#[test]
fn specie_composed_release_binds_all_three_subparts() {
    use p3_field::AbstractField;
    let (wrap, null_old, null_new, reg_old, reg_new, bd_out) = make_one_composed_release24();
    assert_ne!(null_old, null_new, "the release must advance the nullifierRoot (anti-replay insert)");
    assert_ne!(reg_old, reg_new, "the release must advance the registryRoot (reserve debit)");
    let zero12 = vec![p3_koala_bear::KoalaBear::zero(); 12];
    assert_ne!(bd_out.to_vec(), zero12, "the release must advance the bridge-op-digest (bd_out != bd_in=ZERO12)");
    assert_eq!(wrap.1.public_inputs[0..12].to_vec(), null_old, "exposed null_old");
    assert_eq!(wrap.1.public_inputs[24..36].to_vec(), reg_old, "exposed reg_old");
    assert_eq!(wrap.1.public_inputs[48..60].to_vec(), zero12, "exposed bd_in == ZERO12");
    assert_eq!(wrap.1.public_inputs[60..72].to_vec(), bd_out.to_vec(), "exposed bd_out");
}

#[test]
fn specie_composed_register_binds_chain_id_ordering_and_digest() {
    use p3_field::AbstractField;
    let (wrap, old_root, new_root, bd_out) = make_one_composed_register24();
    assert_ne!(old_root, new_root, "the registration must advance the registryRoot");
    let zero12 = vec![p3_koala_bear::KoalaBear::zero(); 12];
    assert_ne!(bd_out.to_vec(), zero12, "the registration must advance the bridge-op-digest (op-5 pair)");
    assert_eq!(wrap.1.public_inputs[0..12].to_vec(), old_root, "exposed reg_old");
    assert_eq!(wrap.1.public_inputs[24..36].to_vec(), zero12, "exposed bd_in == ZERO12");
    assert_eq!(wrap.1.public_inputs[36..48].to_vec(), bd_out.to_vec(), "exposed bd_out");
}

#[test]
fn specie_composed_bridge_aggregate_threads_roots_and_digest() {
    use p3_field::AbstractField;
    let (wrap, reg_old, null_old, reg_new, null_new, bd_out) = composed_bridge_fixture();
    assert_ne!(reg_old, reg_new, "the block's bridge ops must advance the registryRoot (lock credit + release debit)");
    assert_ne!(null_old, null_new, "the release must advance the nullifierRoot");
    let zero12 = vec![p3_koala_bear::KoalaBear::zero(); 12];
    assert_ne!(bd_out.to_vec(), zero12, "the block's bridge-op-digest chains to a non-empty bd_out");
    assert_eq!(&wrap.1.public_inputs[0..12], reg_old.as_slice(), "exposed reg_old");
    assert_eq!(&wrap.1.public_inputs[12..24], null_old.as_slice(), "exposed null_old");
    assert_eq!(&wrap.1.public_inputs[24..36], reg_new.as_slice(), "exposed reg_new");
    assert_eq!(&wrap.1.public_inputs[36..48], null_new.as_slice(), "exposed null_new");
    assert_eq!(wrap.1.public_inputs[48..60].to_vec(), zero12, "exposed bd_in == ZERO12 (block's first bridge op)");
    assert_eq!(wrap.1.public_inputs[60..72].to_vec(), bd_out.to_vec(), "exposed bd_out");
}

#[test]
fn specie_c_bridge_root_gadget_matches_native() {
    use p3_field::PrimeField32;
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let u32v = |w: &[KoalaBear]| -> Vec<u32> { w.iter().map(|x| x.as_canonical_u32()).collect() };
    let reg_a: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(0x1000 + i as u32));
    let null_a: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(0x2000 + i as u32));
    let reg_g = specie_prover::registry_w24::Registry::seeded().root(&c24);
    let null_g = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
    for (reg, null) in [(reg_a, null_a), (reg_g, null_g)] {
        let native = specie_prover::hash::bridge_root_12(&c24, &reg, &null, &specie_prover::poseidon2_w24::ZERO12);
        let config = CircuitConfig::standard_recursion_config_kb();
        let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(config);
        let mut pw = PartialWitness::<KoalaBear>::new();
        let reg_t: [Target; 12] = core::array::from_fn(|_| builder.add_virtual_target());
        let null_t: [Target; 12] = core::array::from_fn(|_| builder.add_virtual_target());
        for i in 0..12 {
            pw.set_target(reg_t[i], reg[i]);
            pw.set_target(null_t[i], null[i]);
        }
        let bd_t: [Target; 12] = core::array::from_fn(|_| builder.zero());
        let br = specie_fold::gadgets::c_bridge_root(&mut builder, &c24, &reg_t, &null_t, &bd_t);
        for i in 0..12 { builder.register_public_input(br[i]); }
        let data = builder.build::<C>();
        let proof = data.prove(pw).expect("c_bridge_root circuit must prove");
        data.verify(proof.clone()).expect("c_bridge_root circuit must verify");
        assert_eq!(u32v(&proof.public_inputs[0..12]), u32v(&native), "in-circuit bridgeRoot == native bridge_root_12");
    }
}

#[test]
fn specie_fold_bridge_root_unpin_from_aggregate() {
    use p3_field::PrimeField32;
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let u32v = |w: &[KoalaBear]| -> Vec<u32> { w.iter().map(|x| x.as_canonical_u32()).collect() };
    let (agg, _reg_old, _null_old, reg_new, null_new, bd_out) = composed_bridge_fixture();
    let wrap = wrap_bridge_root_from_aggregate(&agg);
    let native_br = specie_prover::hash::bridge_root_12(
        &c24,
        &core::array::from_fn(|i| reg_new[i]),
        &core::array::from_fn(|i| null_new[i]),
        &core::array::from_fn(|i| bd_out[i]),
    );
    assert_eq!(u32v(&wrap.1.public_inputs[0..12]), u32v(&native_br), "fold bridgeRoot == native bridge_root_12(reg_new, null_new, bd_out)");
    assert_eq!(u32v(&wrap.1.public_inputs[12..24]), u32v(bd_out), "exposed bd_out == aggregate bd_out (welds to block PI_BRIDGE_OP_DIGEST)");
}

#[test]
fn specie_uniform_op_slot_shape_agnostic() {
    use p3_field::PrimeField32;
    let u32v = |w: &[KoalaBear]| -> Vec<u32> { w.iter().map(|x| x.as_canonical_u32()).collect() };
    let lock = make_one_composed_lock24().0;
    let reg = make_one_composed_register24().0;
    let (rel, r_null_old, r_null_new, r_reg_old, r_reg_new, r_bd_out) = make_one_composed_release24();
    let reg_in: [KoalaBear; 12] = core::array::from_fn(|i| r_reg_old[i]);
    let null_in: [KoalaBear; 12] = core::array::from_fn(|i| r_null_old[i]);
    let bd_in = [KoalaBear::zero(); 12];
    let slot = wrap_uniform_op(&lock, &rel, &reg, 1, &rel.1, &reg_in, &null_in, &bd_in);
    assert_eq!(u32v(&slot.1.public_inputs[36..48]), u32v(&r_reg_new), "reg_out == release.reg_new");
    assert_eq!(u32v(&slot.1.public_inputs[48..60]), u32v(&r_null_new), "null_out == release.null_new");
    assert_eq!(u32v(&slot.1.public_inputs[60..72]), u32v(&r_bd_out), "bd_out == release.bd_out");
    let a: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(0x300 + i as u32));
    let bb: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(0x400 + i as u32));
    let cc: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(0x500 + i as u32));
    let idslot = wrap_uniform_op(&lock, &rel, &reg, 3, &rel.1, &a, &bb, &cc);
    assert_eq!(u32v(&idslot.1.public_inputs[36..48]), u32v(&a), "identity reg_out == reg_in");
    assert_eq!(u32v(&idslot.1.public_inputs[48..60]), u32v(&bb), "identity null_out == null_in");
    assert_eq!(u32v(&idslot.1.public_inputs[60..72]), u32v(&cc), "identity bd_out == bd_in");
    assert_eq!(
        slot.0.verifier_only.circuit_digest, idslot.0.verifier_only.circuit_digest,
        "one VK for any op incl identity — the fold can bake a single bridge-transition VK"
    );
}

type BridgeAggregateFixture = (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
     plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12],
);

fn composed_bridge_fixture() -> &'static BridgeAggregateFixture {
    static FIXTURE: std::sync::OnceLock<BridgeAggregateFixture> = std::sync::OnceLock::new();
    FIXTURE.get_or_init(|| {
        let started = Instant::now();
        let fixture = make_one_composed_bridge_aggregate24();
        eprintln!("composed bridge fixture: constructed in {:.2}s", started.elapsed().as_secs_f64());
        fixture
    })
}

fn uniform_bridge_fixture() -> &'static BridgeAggregateFixture {
    static FIXTURE: std::sync::OnceLock<BridgeAggregateFixture> = std::sync::OnceLock::new();
    FIXTURE.get_or_init(|| {
        let started = Instant::now();
        let fixture = make_one_bridge_aggregate_uniform24();
        eprintln!("uniform bridge fixture: constructed in {:.2}s", started.elapsed().as_secs_f64());
        fixture
    })
}

#[test]
fn specie_bridge_aggregate_uniform_chains_slots() {
    use p3_field::PrimeField32;
    let u32v = |w: &[KoalaBear]| -> Vec<u32> { w.iter().map(|x| x.as_canonical_u32()).collect() };
    let (agg, reg_in, null_in, reg_out, null_out, bd_out) = uniform_bridge_fixture();
    assert_eq!(u32v(&agg.1.public_inputs[0..12]), u32v(&reg_in), "block reg_in");
    assert_eq!(u32v(&agg.1.public_inputs[12..24]), u32v(&null_in), "block null_in");
    assert_eq!(u32v(&agg.1.public_inputs[24..36]), vec![0u32; 12], "block bd_in == ZERO12");
    assert_eq!(u32v(&agg.1.public_inputs[36..48]), u32v(&reg_out), "block reg_out == release.reg_new");
    assert_eq!(u32v(&agg.1.public_inputs[48..60]), u32v(&null_out), "block null_out == release.null_new");
    assert_eq!(u32v(&agg.1.public_inputs[60..72]), u32v(bd_out), "block bd_out");
    assert_ne!(u32v(&reg_in), u32v(&reg_out), "the block advances the registryRoot");
    assert_ne!(u32v(&null_in), u32v(&null_out), "the block advances the nullifierRoot");
}

#[test]
fn specie_fold_bridge_carried_weld_logic() {
    use p3_field::PrimeField32;
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let u32v = |w: &[KoalaBear]| -> Vec<u32> { w.iter().map(|x| x.as_canonical_u32()).collect() };
    let (agg, _reg_in, _null_in, reg_out, null_out, bd_out) = uniform_bridge_fixture();
    let w = wrap_bridge_carried_weld(&agg, true);
    assert_eq!(u32v(&w.1.public_inputs[0..12]), u32v(&reg_out), "reg_latest == aggregate.reg_out");
    assert_eq!(u32v(&w.1.public_inputs[12..24]), u32v(&null_out), "null_latest == aggregate.null_out");
    let native_br = specie_prover::hash::bridge_root_12(
        &c24,
        &core::array::from_fn(|i| reg_out[i]),
        &core::array::from_fn(|i| null_out[i]),
        &core::array::from_fn(|i| bd_out[i]),
    );
    assert_eq!(u32v(&w.1.public_inputs[24..36]), u32v(&native_br), "bridgeRoot == native bridge_root_12(reg_latest, null_latest)");
}

#[test]
fn specie_bridge_carried_weld_rejects_nongenesis_initial() {
    let (agg, ..) = uniform_bridge_fixture();
    let bad = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        wrap_bridge_carried_weld_forge(&agg, true, Some(BridgeForge::GenesisPin))
    }));
    assert!(bad.is_err(), "genesis-pin: a carried reg_initial != {{reg,null}}_genesis MUST be unprovable");
}

#[test]
fn specie_bridge_carried_weld_rejects_broken_thread() {
    let (agg, ..) = uniform_bridge_fixture();
    let bad = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        wrap_bridge_carried_weld_forge(&agg, true, Some(BridgeForge::Thread))
    }));
    assert!(bad.is_err(), "thread: inner_latest != aggregate.reg_in (IVC state not threaded) MUST be unprovable");
}

#[test]
fn specie_bridge_carried_weld_rejects_wrong_block_digest() {
    let (agg, ..) = uniform_bridge_fixture();
    let bad = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        wrap_bridge_carried_weld_forge(&agg, true, Some(BridgeForge::BdOut))
    }));
    assert!(bad.is_err(), "bd_out: aggregate.bd_out != block PI_BRIDGE_OP_DIGEST MUST be unprovable");
}

#[test]
fn specie_composed_register_rejects_prefunded_pool() {
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let malicious = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = compose_register_scenario24(1_000_000, false, false);
    }));
    std::panic::set_hook(prev);
    assert!(malicious.is_err(), "a register inserting balance != 0 (pre-funded pool) MUST be unprovable ");
}

#[test]
fn specie_composed_register_rejects_mismatched_anchor() {
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let malicious = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = compose_register_scenario24(0, false, true);
    }));
    std::panic::set_hook(prev);
    assert!(malicious.is_err(), "a register seeding anchor != anchor_genesis MUST be unprovable (anchor)");
}

#[test]
fn specie_composed_register_rejects_corrupt_repoint() {
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let malicious = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = compose_register_scenario24(0, true, false);
    }));
    std::panic::set_hook(prev);
    assert!(malicious.is_err(), "a register repointing the low leaf to a WRONG key MUST be unprovable (splice structure)");
}

#[test]
fn specie_composed_lock_rejects_anchor_rewrite() {
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let malicious = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = compose_lock_scenario24(true);
    }));
    std::panic::set_hook(prev);
    assert!(malicious.is_err(), "a lock rewriting the leaf anchor_state MUST be unprovable (anchor bypass)");
}

#[test]
fn specie_composed_debit_rejects_anchor_rewrite() {
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let malicious = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = compose_debit_scenario24(true);
    }));
    std::panic::set_hook(prev);
    assert!(malicious.is_err(), "a release debit rewriting the leaf anchor_state MUST be unprovable ");
}

#[test]
fn specie_composed_release_nullifier_rejects_corrupt_repoint() {
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let malicious = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        make_corrupt_release_nullifier_splice();
    }));
    std::panic::set_hook(prev);
    assert!(malicious.is_err(), "a nullifier splice repointing to a WRONG key MUST be unprovable (double-release)");
}

#[test]
fn specie_cyclic_ivc_composed_credit_chain() {
    use p3_field::PrimeField32;
    use plonky2::iop::witness::WitnessWrite;
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;
    const RW: usize = 12;
    const NBLOCKS: usize = 2;

    let (wraps, genesis, tip) = make_composed_credit_chain24(NBLOCKS);
    let common_ab = wraps[0].0.common.clone();

    let mut common = common_data_for_recursion_kb();
    let mut iters = 0;
    let (cyc, tgts) = loop {
        let (data, tgts) = build_cyclic_ivc_transition2_n12(&common, &common_ab, &common_ab, 0, RW, 0, RW);
        iters += 1;
        if data.common == common { break (data, tgts); }
        assert!(iters < 12, "composed-credit cyclic common did not converge");
        common = data.common;
    };
    let CycBlock2Targets { condition, inner, block_a, block_a_vd, block_b, block_b_vd, verifier_data_target, common: rec_common } = tgts;
    let fold_k = cyc.common.degree_bits();
    println!("COMPOSED-CREDIT CYCLIC IVC: {NBLOCKS} blocks (each carrying the balance weld) → ONE 2^{fold_k} proof; fixed point in {iters} iter(s)");

    let set_blocks = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
        let (d, p) = &wraps[idx];
        pw.set_proof_with_pis_target(&block_a, p);
        pw.set_cap_target(&block_a_vd.constants_sigmas_cap, &d.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_a_vd.circuit_digest, d.verifier_only.circuit_digest);
        pw.set_proof_with_pis_target(&block_b, p);
        pw.set_cap_target(&block_b_vd.constants_sigmas_cap, &d.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_b_vd.circuit_digest, d.verifier_only.circuit_digest);
    };
    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(
        &rec_common, &cyc.verifier_only,
        (0..RW).map(|i| (i, genesis[i])).chain((0..RW).map(|i| (2 * RW + i, genesis[i]))).collect(),
    ));
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    set_blocks(&mut pw, 0);
    let mut proof = cyc.prove(pw).expect("base composed-credit fold must prove");
    check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
    cyc.verify(proof.clone()).expect("base composed-credit fold must verify");

    for k in 1..NBLOCKS {
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &proof);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_blocks(&mut pw, k);
        proof = cyc.prove(pw).expect("recursive composed-credit fold must prove");
        cyc.verify(proof.clone()).expect("recursive composed-credit fold must verify");
    }
    let pis = &proof.public_inputs;
    assert_eq!(&pis[0..RW], &genesis[..], "initial_a registryRoot == genesis (12 limbs)");
    assert_eq!(&pis[RW..2 * RW], &tip[..], "latest_a registryRoot == tip (12 limbs)");
    assert_eq!(&pis[2 * RW..3 * RW], &genesis[..], "initial_b registryRoot == genesis (12 limbs)");
    assert_eq!(&pis[3 * RW..4 * RW], &tip[..], "latest_b registryRoot == tip (12 limbs)");
    assert_eq!(pis[4 * RW].as_canonical_u32(), NBLOCKS as u32, "height == NBLOCKS");
    println!("COMPOSED-CREDIT CYCLIC IVC: {NBLOCKS} blocks folded; the balance weld rides the constant-size 12-limb whole-chain proof (registryRoot genesis→tip, height={NBLOCKS})");
}

#[test]
fn specie_cyclic_ivc_composed_insert_chain() {
    use p3_field::PrimeField32;
    use plonky2::iop::witness::WitnessWrite;
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;
    const RW: usize = 12;
    const NBLOCKS: usize = 2;

    let (wraps, genesis, tip) = make_composed_insert_chain24(NBLOCKS);
    let common_ab = wraps[0].0.common.clone();
    let mut common = common_data_for_recursion_kb();
    let mut iters = 0;
    let (cyc, tgts) = loop {
        let (data, tgts) = build_cyclic_ivc_transition2_n12(&common, &common_ab, &common_ab, 0, RW, 0, RW);
        iters += 1;
        if data.common == common { break (data, tgts); }
        assert!(iters < 12, "composed-insert cyclic common did not converge");
        common = data.common;
    };
    let CycBlock2Targets { condition, inner, block_a, block_a_vd, block_b, block_b_vd, verifier_data_target, common: rec_common } = tgts;
    let fold_k = cyc.common.degree_bits();
    println!("COMPOSED-INSERT CYCLIC IVC: {NBLOCKS} nullifier inserts (each carrying the ordering weld) → ONE 2^{fold_k} proof; fixed point in {iters} iter(s)");
    let set_blocks = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
        let (d, p) = &wraps[idx];
        pw.set_proof_with_pis_target(&block_a, p);
        pw.set_cap_target(&block_a_vd.constants_sigmas_cap, &d.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_a_vd.circuit_digest, d.verifier_only.circuit_digest);
        pw.set_proof_with_pis_target(&block_b, p);
        pw.set_cap_target(&block_b_vd.constants_sigmas_cap, &d.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_b_vd.circuit_digest, d.verifier_only.circuit_digest);
    };
    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(
        &rec_common, &cyc.verifier_only,
        (0..RW).map(|i| (i, genesis[i])).chain((0..RW).map(|i| (2 * RW + i, genesis[i]))).collect(),
    ));
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    set_blocks(&mut pw, 0);
    let mut proof = cyc.prove(pw).expect("base composed-insert fold must prove");
    check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
    cyc.verify(proof.clone()).expect("base composed-insert fold must verify");
    for k in 1..NBLOCKS {
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &proof);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_blocks(&mut pw, k);
        proof = cyc.prove(pw).expect("recursive composed-insert fold must prove");
        cyc.verify(proof.clone()).expect("recursive composed-insert fold must verify");
    }
    let pis = &proof.public_inputs;
    assert_eq!(&pis[0..RW], &genesis[..], "initial nullifierRoot == genesis");
    assert_eq!(&pis[RW..2 * RW], &tip[..], "latest nullifierRoot == tip");
    assert_eq!(pis[4 * RW].as_canonical_u32(), NBLOCKS as u32, "height == NBLOCKS");
    println!("COMPOSED-INSERT CYCLIC IVC: {NBLOCKS} nullifier inserts folded; the ordering weld rides the constant-size 12-limb whole-chain proof (nullifierRoot genesis→tip, height={NBLOCKS})");
}

#[test]
fn specie_cyclic_ivc_real_two_root_chain() {
    use p3_field::PrimeField32;
    use plonky2::iop::witness::WitnessWrite;
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;
    const RW: usize = 12;
    const NBLOCKS: usize = 2;

    let (chain_a, genesis_a, tip_a) = make_real_block_chain24(NBLOCKS);
    let (chain_b, genesis_b, tip_b) = make_real_registry_chain24(NBLOCKS);
    let wraps_a: Vec<_> = chain_a.iter().map(wrap_real_block_tx24).collect();
    let wraps_b: Vec<_> = chain_b.iter().map(wrap_real_registry24).collect();
    let a_common = wraps_a[0].0.common.clone();
    let b_common = wraps_b[0].0.common.clone();

    let mut common = common_data_for_recursion_kb();
    let mut iters = 0;
    let (cyc, tgts) = loop {
        let (data, tgts) = build_cyclic_ivc_transition2_n12(&common, &a_common, &b_common, 0, RW, 2 * RW, 3 * RW);
        iters += 1;
        if data.common == common { break (data, tgts); }
        assert!(iters < 12, "real two-root cyclic common did not converge");
        common = data.common;
    };
    let CycBlock2Targets { condition, inner, block_a, block_a_vd, block_b, block_b_vd, verifier_data_target, common: rec_common } = tgts;
    let fold_k = cyc.common.degree_bits();
    println!("REAL TWO-ROOT IVC: cyclic common fixed point in {iters} iter(s); fold 2^{fold_k}, block_tx24 wrap 2^{}, registry wrap 2^{}", a_common.degree_bits(), b_common.degree_bits());

    let set_blocks = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
        let (da, pa) = &wraps_a[idx];
        pw.set_proof_with_pis_target(&block_a, pa);
        pw.set_cap_target(&block_a_vd.constants_sigmas_cap, &da.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_a_vd.circuit_digest, da.verifier_only.circuit_digest);
        let (db, pb) = &wraps_b[idx];
        pw.set_proof_with_pis_target(&block_b, pb);
        pw.set_cap_target(&block_b_vd.constants_sigmas_cap, &db.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_b_vd.circuit_digest, db.verifier_only.circuit_digest);
    };

    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(
        &rec_common, &cyc.verifier_only,
        (0..RW).map(|i| (i, genesis_a[i])).chain((0..RW).map(|i| (2 * RW + i, genesis_b[i]))).collect(),
    ));
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    set_blocks(&mut pw, 0);
    let mut proof = cyc.prove(pw).expect("base real two-root fold must prove");
    check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
    cyc.verify(proof.clone()).expect("base real two-root fold must verify");

    for idx in 1..NBLOCKS {
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target(&inner, &proof);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_blocks(&mut pw, idx);
        proof = cyc.prove(pw).expect("real two-root fold step must prove");
        check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
        cyc.verify(proof.clone()).expect("real two-root fold step must verify");
    }

    assert_eq!(&proof.public_inputs[0..RW], &genesis_a[..], "R_initial == block genesis (12 limbs)");
    assert_eq!(&proof.public_inputs[RW..2 * RW], &tip_a[..], "R_latest == block tip (12 limbs)");
    assert_eq!(&proof.public_inputs[2 * RW..3 * RW], &genesis_b[..], "G_initial == registry genesis (12 limbs)");
    assert_eq!(&proof.public_inputs[3 * RW..4 * RW], &tip_b[..], "G_latest == registry tip (12 limbs)");
    assert_eq!(proof.public_inputs[4 * RW].as_canonical_u32() as u64, NBLOCKS as u64, "height == NBLOCKS");
    println!("REAL TWO-ROOT WHOLE-CHAIN IVC: {NBLOCKS} block_tx24 (R) + {NBLOCKS} registry (G) transitions folded into ONE 2^{fold_k} cyclic proof; BOTH 12-limb consensus roots advance genesis->tip at fixed cost.");
}

#[test]
fn specie_canonicity_cyclic_chain_direct() {
    use p3_field::PrimeField32;
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;
    use specie_prover::header::target_from_nbits;
    use specie_prover::mmr::{add_work, work_from_target};
    const RW: usize = 12;
    const GW: usize = 16;
    const NBLOCKS: usize = 2;
    let _dom = specie_fold::testkit::fixture_trace_domain();
    let (net_row, net_id) =
        specie_fold::testkit::fixture_net_row(&specie_fold::network_pins::fixture_genesis_id());
    let (blocks, genesis, tip) = make_real_block_chain24(NBLOCKS);
    let mut prev_id = specie_fold::network_pins::fixture_genesis_id();
    let mut headers = Vec::with_capacity(NBLOCKS);
    let mut tip_id = prev_id;
    for (k, bnd) in blocks.iter().enumerate() {
        let h = mine_canonicity_header(prev_id, word_bytes12_kb(&bnd.pis[12..24]), word_bytes12_kb(&bnd.pis[42..54]), k as u32);
        tip_id = h.id();
        prev_id = h.id();
        headers.push(h);
    }
    let block_wraps: Vec<_> = blocks.iter().map(wrap_real_block_tx24).collect();
    let work_bundle = make_work24_bundle(HP_NBITS);
    let work_wrap = wrap_real_work24(&work_bundle);
    let block_common = block_wraps[0].0.common.clone();
    let work_common = work_wrap.0.common.clone();

    let t_build = Instant::now();
    let (cyc, tgts) = derive_fold_fixed_point(&block_common, &work_common);
    let t_build = t_build.elapsed();
    let CycCanonDirectTargets { net_sel, network, condition, inner, block, block_vd, work, work_vd, pow_words, verifier_data_target, common: rec_common } = tgts;
    let fold_k = cyc.common.degree_bits();
    println!("DIRECT CANONICITY IVC: fixed point via derive_fold_fixed_point, build {t_build:?}; fold 2^{fold_k} (header PoW IN-STEP, no header wrap), block wrap 2^{}, work wrap 2^{}",
        block_common.degree_bits(), work_common.degree_bits());

    let bf_off = 2 * RW + 3 * GW + 1;
    let set_step = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
        let (bd, bp) = &block_wraps[idx];
        pw.set_proof_with_pis_target(&block, bp);
        pw.set_cap_target(&block_vd.constants_sigmas_cap, &bd.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_vd.circuit_digest, bd.verifier_only.circuit_digest);
        let (wd, wp) = &work_wrap;
        pw.set_proof_with_pis_target(&work, wp);
        pw.set_cap_target(&work_vd.constants_sigmas_cap, &wd.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(work_vd.circuit_digest, wd.verifier_only.circuit_digest);
        for (i, s) in net_sel.iter().enumerate() { pw.set_bool_target(*s, i == net_row); }
        let words = headers[idx].pow_words().unwrap();
        for (i, wd12) in words.iter().enumerate() {
            for (k, &limb) in wd12.iter().enumerate() {
                pw.set_target(pow_words[i * 12 + k], limb);
            }
        }
    };
    let gid = id_groups_kb(&specie_fold::network_pins::fixture_genesis_id());
    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(
        &rec_common, &cyc.verifier_only,
        (0..RW).map(|i| (i, genesis[i])).chain((0..GW).map(|g| (2 * RW + g, gid[g])))
            .chain(std::iter::once((bf_off, KoalaBear::from_canonical_u64(specie_prover::state_machine::BASE_FEE_GENESIS))))
            .chain((0..specie_fold::canonicity::NET_LIMBS).map(|l| {
                let v = if l == 0 { net_id & 0xffff } else { net_id >> 16 };
                (specie_fold::canonicity::NET_OFF_DIRECT + l, KoalaBear::from_canonical_u32(v))
            }))
            .collect(),
    ));
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    set_step(&mut pw, 0);
    let t_step = Instant::now();
    let mut proof = cyc.prove(pw).expect("base direct canonicity fold must prove");
    let t_step = t_step.elapsed();
    check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
    cyc.verify(proof.clone()).expect("base direct canonicity fold must verify");
    for idx in 1..NBLOCKS {
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target(&inner, &proof);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_step(&mut pw, idx);
        proof = cyc.prove(pw).expect("direct canonicity fold step must prove");
        cyc.verify(proof.clone()).expect("direct canonicity fold step must verify");
    }
    assert_eq!(&proof.public_inputs[0..RW], &genesis[..], "R_initial == genesis root");
    assert_eq!(&proof.public_inputs[RW..2 * RW], &tip[..], "R_latest == tip root");
    assert_eq!(&proof.public_inputs[2 * RW..2 * RW + GW], &gid[..], "id_initial == genesis header id");
    assert_eq!(&proof.public_inputs[2 * RW + GW..2 * RW + 2 * GW], &id_groups_kb(&tip_id)[..], "id_latest == tip header id");
    let target = target_from_nbits(HP_NBITS).unwrap();
    let per_block_work = work_from_target(&target);
    let mut cum = [0u8; 32];
    for _ in 0..NBLOCKS { cum = add_work(&cum, &per_block_work); }
    let mut cum_le = cum; cum_le.reverse();
    let cum_groups: Vec<KoalaBear> = (0..GW)
        .map(|g| KoalaBear::from_canonical_u32(cum_le[2 * g] as u32 | (cum_le[2 * g + 1] as u32) << 8))
        .collect();
    assert_eq!(&proof.public_inputs[2 * RW + 2 * GW..2 * RW + 3 * GW], &cum_groups[..], "cum_work honest");
    assert_eq!(proof.public_inputs[2 * RW + 3 * GW].as_canonical_u32() as u64, NBLOCKS as u64, "height == NBLOCKS");
    println!("===== DIRECT CANONICITY WHOLE-CHAIN IVC: {NBLOCKS} blocks folded, header PoW in-step (fold 2^{fold_k}, per-step prove {t_step:?}); NO header wrap — the 2^21/132s per-block wrap is GONE =====");

    let agg_bytes = proof.to_bytes();
    let t_v = Instant::now();
    for _ in 0..10 { cyc.verify(proof.clone()).expect("verify"); }
    let per_verify = t_v.elapsed() / 10;
    let compressed = proof.clone().compress(&cyc.verifier_only.circuit_digest, &cyc.common)
        .map(|c| c.to_bytes().len());
    println!("AGGREGATE MEASUREMENT: raw {} bytes; compressed {:?} bytes; verify {per_verify:?} (mean of 10)",
        agg_bytes.len(), compressed);

    let forged = mine_canonicity_header([0xEE; 32], word_bytes12_kb(&blocks[NBLOCKS - 1].pis[12..24]), word_bytes12_kb(&blocks[NBLOCKS - 1].pis[42..54]), 9_999);
    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, true);
    pw.set_proof_with_pis_target(&inner, &proof);
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    let (bd, bp) = &block_wraps[NBLOCKS - 1];
    pw.set_proof_with_pis_target(&block, bp);
    pw.set_cap_target(&block_vd.constants_sigmas_cap, &bd.verifier_only.constants_sigmas_cap);
    pw.set_hash_target(block_vd.circuit_digest, bd.verifier_only.circuit_digest);
    let (wd, wp) = &work_wrap;
    pw.set_proof_with_pis_target(&work, wp);
    pw.set_cap_target(&work_vd.constants_sigmas_cap, &wd.verifier_only.constants_sigmas_cap);
    pw.set_hash_target(work_vd.circuit_digest, wd.verifier_only.circuit_digest);
    for (i, s) in net_sel.iter().enumerate() { pw.set_bool_target(*s, i == net_row); }
    let words = forged.pow_words().unwrap();
    for (i, wd12) in words.iter().enumerate() {
        for (k, &limb) in wd12.iter().enumerate() {
            pw.set_target(pow_words[i * 12 + k], limb);
        }
    }
    let rejected = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cyc.prove(pw))).map_or(true, |r| r.is_err());
    assert!(rejected, "a broken chain link must be unprovable in the direct fold");
    println!("NEGATIVE OK: broken chain link unprovable in the DIRECT canonicity fold");
}

#[test]
#[ignore = "on-demand direct-circuit counterpart of the required classed parent-fee test"]
fn fold_step_out_of_rule_basefee_unprovable() {
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;
    use specie_prover::state_machine::BASE_FEE_GENESIS;
    use specie_prover::air::block_tx24::{PI_BLOCK_LOAD, PI_PARENT_LD, PI_PARENT_PL, PI_PAYLOAD_LEN};
    const RW: usize = 12;
    const GW: usize = 16;
    const NBLOCKS: usize = 2;

    let _dom = specie_fold::testkit::fixture_trace_domain();
    let (net_row, net_id) =
        specie_fold::testkit::fixture_net_row(&specie_fold::network_pins::fixture_genesis_id());
    let honest = make_real_block_chain24_with(NBLOCKS, None);
    let forged = make_real_block_chain24_with(NBLOCKS, Some(1));
    let (h1, f1, h0) = (&honest.0[1].pis, &forged.0[1].pis, &honest.0[0].pis);
    assert_eq!(h1[PI_PARENT_PL], h0[PI_PAYLOAD_LEN]); assert_eq!(h1[PI_PARENT_LD], h0[PI_BLOCK_LOAD]);
    assert_eq!(f1[PI_PARENT_PL], KoalaBear::from_canonical_u64(0)); assert_eq!(f1[PI_PARENT_LD], KoalaBear::from_canonical_u64(0));
    assert_ne!(h0[PI_PAYLOAD_LEN], KoalaBear::from_canonical_u64(0), "block 0 must have non-zero real occupancy for the lever to bite");

    let work_wrap = wrap_real_work24(&make_work24_bundle(HP_NBITS));
    let block_common = wrap_real_block_tx24(&honest.0[0]).0.common.clone();
    let (cyc, tgts) = derive_fold_fixed_point(&block_common, &work_wrap.0.common);
    let CycCanonDirectTargets { net_sel, network, condition, inner, block, block_vd, work, work_vd, pow_words, verifier_data_target, common: rec_common } = tgts;
    let bf_off = 2 * RW + 3 * GW + 1;

    let fold_step_proves = |chain: &(Vec<MembershipBundle>, Vec<KoalaBear>, Vec<KoalaBear>)| -> bool {
        let (blocks, genesis, _tip) = chain;
        let gid = id_groups_kb(&specie_fold::network_pins::fixture_genesis_id());
        let mut prev_id = specie_fold::network_pins::fixture_genesis_id();
        let mut headers = Vec::with_capacity(NBLOCKS);
        for (k, bnd) in blocks.iter().enumerate() {
            let h = mine_canonicity_header(prev_id, word_bytes12_kb(&bnd.pis[12..24]), word_bytes12_kb(&bnd.pis[42..54]), k as u32);
            prev_id = h.id();
            headers.push(h);
        }
        let block_wraps: Vec<_> = blocks.iter().map(wrap_real_block_tx24).collect();
        let set_bw = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
            let (bd, bp) = &block_wraps[idx];
            pw.set_proof_with_pis_target(&block, bp);
            pw.set_cap_target(&block_vd.constants_sigmas_cap, &bd.verifier_only.constants_sigmas_cap);
            pw.set_hash_target(block_vd.circuit_digest, bd.verifier_only.circuit_digest);
            let (wd, wp) = &work_wrap;
            pw.set_proof_with_pis_target(&work, wp);
            pw.set_cap_target(&work_vd.constants_sigmas_cap, &wd.verifier_only.constants_sigmas_cap);
            pw.set_hash_target(work_vd.circuit_digest, wd.verifier_only.circuit_digest);
            for (i, s) in net_sel.iter().enumerate() { pw.set_bool_target(*s, i == net_row); }
            for (i, wd12) in headers[idx].pow_words().unwrap().iter().enumerate() {
                for (k, &limb) in wd12.iter().enumerate() { pw.set_target(pow_words[i * 12 + k], limb); }
            }
        };
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, false);
        pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(
            &rec_common, &cyc.verifier_only,
            (0..RW).map(|i| (i, genesis[i])).chain((0..GW).map(|g| (2 * RW + g, gid[g])))
                .chain(std::iter::once((bf_off, KoalaBear::from_canonical_u64(BASE_FEE_GENESIS))))
                .chain((0..specie_fold::canonicity::NET_LIMBS).map(|l| {
                    let v = if l == 0 { net_id & 0xffff } else { net_id >> 16 };
                    (specie_fold::canonicity::NET_OFF_DIRECT + l, KoalaBear::from_canonical_u32(v))
                }))
                .collect(),
        ));
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_bw(&mut pw, 0);
        let base = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cyc.prove(pw))) {
            Ok(Ok(p)) => p,
            _ => return false,
        };
        check_cyclic_proof_verifier_data(&base, &cyc.verifier_only, &cyc.common).unwrap();
        if cyc.verify(base.clone()).is_err() { return false; }
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target(&inner, &base);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_bw(&mut pw, 1);
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cyc.prove(pw))) {
            Ok(Ok(p)) => cyc.verify(p).is_ok(),
            _ => false,
        }
    };

    assert!(fold_step_proves(&honest), "fold step: a block built against its parent's REAL triple MUST fold (green control)");
    assert!(!fold_step_proves(&forged), "fold step: a block built against a FORGED parent triple MUST be unprovable (cross-block weld)");
    println!("FOLD-STEP OK: the fold welds the block's PI_PARENT_* to the carried parent triple; a forged parent triple is unprovable");
}

#[test]
fn classed_fold_step_out_of_rule_basefee_unprovable() {
    let [honest, forged] = parent_fee::parent_fee_verdicts();
    assert!(honest,
        "CLASSED fold step: a block built against its parent's REAL triple MUST fold (green control)");
    assert!(!forged,
        "CLASSED fold step: a block built against a FORGED parent triple MUST be unprovable (cross-block weld)");
    println!("CLASSED FOLD-STEP OK: the production-lane weld binds the block's PI_PARENT_* to the carried parent triple; a forged parent is unprovable");
}
#[test]
#[ignore = "on-demand non-production circuit demonstration"]
fn specie_canonicity_cyclic_chain_direct_1000tx() {
    use p3_field::PrimeField32;
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;
    use specie_prover::header::target_from_nbits;
    use specie_prover::mmr::{add_work, work_from_target};
    const RW: usize = 12;
    const GW: usize = 16;
    const NBLOCKS: usize = 2;
    let _dom = specie_fold::testkit::fixture_trace_domain();
    let (net_row, net_id) =
        specie_fold::testkit::fixture_net_row(&specie_fold::network_pins::fixture_genesis_id());
    let t_total = Instant::now();
    let (blocks, genesis, tip) = make_real_wots_chain24(NBLOCKS);
    let mut prev_id = specie_fold::network_pins::fixture_genesis_id();
    let mut headers = Vec::with_capacity(NBLOCKS);
    let mut tip_id = prev_id;
    for (k, bnd) in blocks.iter().enumerate() {
        let h = mine_canonicity_header_basefee(prev_id, word_bytes12_kb(&bnd.pis[12..24]), word_bytes12_kb(&bnd.pis[42..54]), k as u32,
            specie_prover::air::block_tx24::base_fee_of_pis(&bnd.pis));
        tip_id = h.id();
        prev_id = h.id();
        headers.push(h);
    }
    let block_wraps: Vec<_> = blocks.iter().map(wrap_real_wots24).collect();
    let work_bundle = make_work24_bundle(HP_NBITS);
    let work_wrap = wrap_real_work24(&work_bundle);
    let block_common = block_wraps[0].0.common.clone();
    let work_common = work_wrap.0.common.clone();

    let (cyc, tgts) = derive_fold_fixed_point(&block_common, &work_common);
    let CycCanonDirectTargets { net_sel, network, condition, inner, block, block_vd, work, work_vd, pow_words, verifier_data_target, common: rec_common } = tgts;
    let fold_k = cyc.common.degree_bits();
    println!("1000-TX DIRECT CANONICITY IVC: fixed point via derive_fold_fixed_point; fold 2^{fold_k}, 1000-tx block wrap 2^{}, work wrap 2^{}",
        block_common.degree_bits(), work_common.degree_bits());

    let bf_off = 2 * RW + 3 * GW + 1;
    let set_step = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
        let (bd, bp) = &block_wraps[idx];
        pw.set_proof_with_pis_target(&block, bp);
        pw.set_cap_target(&block_vd.constants_sigmas_cap, &bd.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_vd.circuit_digest, bd.verifier_only.circuit_digest);
        let (wd, wp) = &work_wrap;
        pw.set_proof_with_pis_target(&work, wp);
        pw.set_cap_target(&work_vd.constants_sigmas_cap, &wd.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(work_vd.circuit_digest, wd.verifier_only.circuit_digest);
        for (i, s) in net_sel.iter().enumerate() { pw.set_bool_target(*s, i == net_row); }
        let words = headers[idx].pow_words().unwrap();
        for (i, wd12) in words.iter().enumerate() {
            for (kk, &limb) in wd12.iter().enumerate() {
                pw.set_target(pow_words[i * 12 + kk], limb);
            }
        }
    };
    let gid = id_groups_kb(&specie_fold::network_pins::fixture_genesis_id());
    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(
        &rec_common, &cyc.verifier_only,
        (0..RW).map(|i| (i, genesis[i])).chain((0..GW).map(|g| (2 * RW + g, gid[g])))
            .chain(std::iter::once((bf_off, KoalaBear::from_canonical_u64(specie_prover::state_machine::BASE_FEE_GENESIS))))
            .chain((0..specie_fold::canonicity::NET_LIMBS).map(|l| {
                let v = if l == 0 { net_id & 0xffff } else { net_id >> 16 };
                (specie_fold::canonicity::NET_OFF_DIRECT + l, KoalaBear::from_canonical_u32(v))
            }))
            .collect(),
    ));
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    set_step(&mut pw, 0);
    let t_step = Instant::now();
    let mut proof = cyc.prove(pw).expect("base 1000-tx canonicity fold must prove");
    let t_step0 = t_step.elapsed();
    check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
    cyc.verify(proof.clone()).expect("base 1000-tx canonicity fold must verify");
    for idx in 1..NBLOCKS {
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target(&inner, &proof);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_step(&mut pw, idx);
        let t = Instant::now();
        proof = cyc.prove(pw).expect("1000-tx canonicity fold step must prove");
        println!("fold step {idx}: {:?}", t.elapsed());
        cyc.verify(proof.clone()).expect("1000-tx canonicity fold step must verify");
    }
    assert_eq!(&proof.public_inputs[0..RW], &genesis[..], "R_initial == genesis root");
    assert_eq!(&proof.public_inputs[RW..2 * RW], &tip[..], "R_latest == tip root");
    assert_eq!(&proof.public_inputs[2 * RW..2 * RW + GW], &gid[..], "id_initial == genesis header id");
    assert_eq!(&proof.public_inputs[2 * RW + GW..2 * RW + 2 * GW], &id_groups_kb(&tip_id)[..], "id_latest == tip header id");
    let target = target_from_nbits(HP_NBITS).unwrap();
    let per_block_work = work_from_target(&target);
    let mut cum = [0u8; 32];
    for _ in 0..NBLOCKS { cum = add_work(&cum, &per_block_work); }
    let mut cum_le = cum; cum_le.reverse();
    let cum_groups: Vec<KoalaBear> = (0..GW)
        .map(|g| KoalaBear::from_canonical_u32(cum_le[2 * g] as u32 | (cum_le[2 * g + 1] as u32) << 8))
        .collect();
    assert_eq!(&proof.public_inputs[2 * RW + 2 * GW..2 * RW + 3 * GW], &cum_groups[..], "cum_work honest");
    assert_eq!(proof.public_inputs[2 * RW + 3 * GW].as_canonical_u32() as u64, NBLOCKS as u64, "height == NBLOCKS");
    println!("===== 1000-TX CANONICITY WHOLE-CHAIN IVC: {NBLOCKS} REAL sigs-native 1000-tx blocks (state + 1000 WOTS sigs each) + headers folded into ONE 2^{fold_k} proof; base step {t_step0:?}; total {:?} — validity AND canonicity at production scale =====",
        t_total.elapsed());
}

#[test]
#[ignore = "on-demand performance measurement"]
fn specie_wots24_wrap_profile() {
    eprintln!(
        "COMPILED AT: outer D = {}, inner D_INNER = {}",
        specie_fold::D, specie_fold::D_INNER
    );
    use log::Level;
    use plonky2::util::proving_process_info::ProvingProcessInfo;
    let _ = env_logger::builder().filter_level(log::LevelFilter::Info).try_init();
    std::env::set_var("WRAP_PROFILE", "1");
    let (blocks, _genesis, _tip) = make_real_wots_chain24(1);
    let bundle = &blocks[0];
    let (lqd, cs) = real_wots24_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_wots24, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let n_gates = bb.num_gates();
    let t0 = Instant::now();
    let data = bb.build::<C>();
    println!("wrap circuit: {n_gates} gates -> 2^{} rows; build {:?}", data.common.degree_bits(), t0.elapsed());
    let mut timing = ProvingProcessInfo::new("wots24 wrap prove", Level::Info);
    let t1 = Instant::now();
    let proof = data.prove_with_timing(bpw, &mut timing).expect("profiled wrap must prove");
    println!("wrap prove total: {:?}", t1.elapsed());
    timing.print();
    data.verify(proof).expect("profiled wrap must verify");
}

#[test]
fn specie_fold_vk_deterministic() {
    let block_bundle = make_real_block_proof24(1);
    let (block_data, _block_proof) = wrap_real_block_tx24(&block_bundle);
    let work_bundle = make_work24_bundle(HP_NBITS);
    let (work_data, _work_proof) = wrap_real_work24(&work_bundle);

    let (cyc_a, _tgts_a) = derive_fold_fixed_point(&block_data.common, &work_data.common);
    let (cyc_b, _tgts_b) = derive_fold_fixed_point(&block_data.common, &work_data.common);

    let bytes_a = fold_verifier_bytes(&cyc_a);
    let bytes_b = fold_verifier_bytes(&cyc_b);
    let da = fold_vk_digest(&cyc_a);
    let db = fold_vk_digest(&cyc_b);
    let hex = |d: &[u8; 32]| d.iter().map(|b| format!("{b:02x}")).collect::<String>();
    println!("fold VK digest A = {} ({} verifier bytes)", hex(&da), bytes_a.len());
    println!("fold VK digest B = {} ({} verifier bytes)", hex(&db), bytes_b.len());
    assert_eq!(bytes_a, bytes_b, "fold VK derivation must be deterministic (verifier bytes differ)");
    assert_eq!(da, db, "fold VK derivation must be deterministic (digests differ)");
}

#[test]
fn specie_aggregate_encoding_roundtrip() {
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let x = bb.add_virtual_target();
    let x2 = bb.mul(x, x);
    bb.register_public_input(x2);
    let mut pw = PartialWitness::<KoalaBear>::new();
    pw.set_target(x, KoalaBear::from_canonical_u32(7));
    let data = bb.build::<C>();
    let proof = data.prove(pw).expect("tiny proof must prove");

    let enc = encode_aggregate(&proof);
    assert_eq!(&enc[0..4], &AGG_MAGIC, "envelope starts with SAGG");
    assert_eq!(enc[4], AGG_VERSION);
    assert!(enc.len() <= MAX_AGG_SIZE, "tiny aggregate must fit the cap");
    let dec = decode_aggregate(&enc, &data.common).expect("round trip must decode");
    assert_eq!(dec, proof, "decode(encode(p)) == p");

    assert_eq!(decode_aggregate(&enc[..3], &data.common), Err(AggDecodeError::BadMagic));
    let mut bad = enc.clone();
    bad[0] ^= 0xFF;
    assert_eq!(decode_aggregate(&bad, &data.common), Err(AggDecodeError::BadMagic));
    let mut bad = enc.clone();
    bad[4] = AGG_VERSION + 1;
    assert_eq!(decode_aggregate(&bad, &data.common), Err(AggDecodeError::BadVersion));
    let huge = vec![0u8; MAX_AGG_SIZE + 1];
    assert_eq!(decode_aggregate(&huge, &data.common), Err(AggDecodeError::TooLarge));
    let mut garbage = Vec::from(AGG_MAGIC);
    garbage.push(AGG_VERSION);
    garbage.extend_from_slice(&[0xAB; 64]);
    assert_eq!(decode_aggregate(&garbage, &data.common), Err(AggDecodeError::BadProofBytes));
    println!("AGG ENCODING: round trip + all four error arms exercised (envelope {} bytes)", enc.len());
}

#[test]
fn specie_verify_aggregate_abi() {
    use plonky2::plonk::circuit_data::VerifierCircuitData;
    use specie_fold::gate_serializer::SpecieGateSerializer;
    mod fixture { include!(concat!(env!("OUT_DIR"), "/aggregate_kat_fixture.rs")); }
    use fixture::regtest as k;
    let hex = |s: &str| -> Vec<u8> {
        (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
    };
    let vk_bytes = k::VK;
    let agg = k::AGG.to_vec();
    assert_eq!(vk_bytes, include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../conformance/regtest/fold_vk.bin")),
        "the verifier fixture must use the current pinned VK");
    let vk = VerifierCircuitData::<KoalaBear, C, D, NHO>::from_bytes(vk_bytes.to_vec(), &SpecieGateSerializer)
        .expect("production fixture VK");
    let proof = decode_aggregate(&agg, &vk.common).expect("production fixture aggregate");
    plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data(&proof, &vk.verifier_only, &vk.common)
        .expect("aggregate's cyclic verifier data must match its VK");
    assert!(vk.verify(proof).is_ok(), "aggregate must verify under the fold VK");
    let tip_hdr: [u8; specie_prover::header::HEADER_LEN] = hex(k::HEADER_HEX).try_into().unwrap();
    let cum: [u8; 32] = hex(k::CUM_HEX).try_into().unwrap();
    let genesis_root: [u8; 48] = hex(k::GROOT_HEX).try_into().unwrap();
    let genesis_id: [u8; 32] = hex(k::GID_HEX).try_into().unwrap();

    let call = |vk: &[u8], hdr: *const u8, height: u64, cw: &[u8; 32], agg: &[u8]| unsafe {
        specie_verify_aggregate(
            vk.as_ptr(), vk.len(), hdr, height, cw.as_ptr(),
            genesis_root.as_ptr(), genesis_id.as_ptr(),
            agg.as_ptr(), agg.len(),
        )
    };

    let rc_a = call(&vk_bytes, tip_hdr.as_ptr(), k::HEIGHT, &cum, &agg);
    println!("ABI (a) valid                 rc={rc_a}");
    assert_eq!(rc_a, 0);
    let mut bad_agg = agg.clone();
    let mid = bad_agg.len() / 2;
    bad_agg[mid] ^= 1;
    let rc_b = call(&vk_bytes, tip_hdr.as_ptr(), k::HEIGHT, &cum, &bad_agg);
    println!("ABI (b) flipped agg byte      rc={rc_b} (flipped offset {mid})");
    assert!(rc_b == 3 || rc_b == 4, "corrupt aggregate must fail decode or verify, got {rc_b}");
    let mut bad_hdr = tip_hdr.clone();
    bad_hdr[specie_prover::header::off::STATE_ROOT] ^= 1;
    let rc_c = call(&vk_bytes, bad_hdr.as_ptr(), k::HEIGHT, &cum, &agg);
    println!("ABI (c) wrong header root     rc={rc_c}");
    assert_eq!(rc_c, 5);
    let rc_d = call(&vk_bytes, tip_hdr.as_ptr(), k::HEIGHT + 1, &cum, &agg);
    println!("ABI (d) wrong height          rc={rc_d}");
    assert_eq!(rc_d, 5);
    let rc_e = call(&vk_bytes[..vk_bytes.len() - 7], tip_hdr.as_ptr(), k::HEIGHT, &cum, &agg);
    println!("ABI (e) truncated vk          rc={rc_e}");
    assert_eq!(rc_e, 2);
    let rc_f = call(&vk_bytes, std::ptr::null(), k::HEIGHT, &cum, &agg);
    println!("ABI (f) null header           rc={rc_f}");
    assert_eq!(rc_f, 1);
    let mut bad_gid = genesis_id;
    bad_gid[0] ^= 1;
    let rc_g = unsafe {
        specie_verify_aggregate(vk_bytes.as_ptr(), vk_bytes.len(), tip_hdr.as_ptr(), k::HEIGHT, cum.as_ptr(),
                                genesis_root.as_ptr(), bad_gid.as_ptr(), agg.as_ptr(), agg.len())
    };
    println!("ABI (g) wrong genesis id      rc={rc_g}");
    assert_eq!(rc_g, 5);
    println!("===== ABI GATE GREEN: specie_verify_aggregate 0/3-or-4/5/5/2/1/5 as contracted (production classed lane) =====");
}

#[test]
#[ignore = "on-demand non-production circuit demonstration"]
fn specie_bridge_fold_weld_cyclic_chain() {
    use p3_field::PrimeField32;
    use plonky2::iop::witness::WitnessWrite;
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;
    const RW: usize = 12;
    const NBLOCKS: usize = 2;
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c24);
    let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
    let lock_s = make_one_composed_lock24().0;
    let rel_s = make_one_composed_release24().0;
    let reg_s = make_one_composed_register24().0;
    let agg = make_identity_bridge_aggregate(&lock_s, &rel_s, &reg_s, &reg_genesis, &null_genesis);
    let agg_common = agg.0.common.clone();
    let (chain, genesis, tip) = make_real_block_chain24(NBLOCKS);
    let wraps: Vec<_> = chain.iter().map(wrap_real_block_tx24).collect();
    let block_common = wraps[0].0.common.clone();
    let mut common = common_data_for_recursion_kb();
    let mut iters = 0;
    let (cyc, tgts) = loop {
        let (data, tgts) = build_cyclic_ivc_transition_bridge_n12(&common, &block_common, &agg_common, 0, RW, false, &reg_genesis, &null_genesis);
        iters += 1;
        if data.common == common { break (data, tgts); }
        assert!(iters < 12, "bridge cyclic common did not converge");
        common = data.common;
    };
    let CycBridgeTargets { condition, inner, block, block_vd, agg: agg_t, agg_vd, verifier_data_target, common: rec_common } = tgts;
    let fold_k = cyc.common.degree_bits();
    let set_step = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
        let (bd, bp) = &wraps[idx];
        pw.set_proof_with_pis_target(&block, bp);
        pw.set_cap_target(&block_vd.constants_sigmas_cap, &bd.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_vd.circuit_digest, bd.verifier_only.circuit_digest);
        pw.set_proof_with_pis_target(&agg_t, &agg.1);
        pw.set_cap_target(&agg_vd.constants_sigmas_cap, &agg.0.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(agg_vd.circuit_digest, agg.0.verifier_only.circuit_digest);
    };
    let bi = 2 * RW + 1;
    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(&rec_common, &cyc.verifier_only,
        (0..RW).map(|i| (i, genesis[i]))
            .chain((0..RW).map(|i| (bi + i, reg_genesis[i])))
            .chain((0..RW).map(|i| (bi + 2 * RW + i, null_genesis[i])))
            .collect()));
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    set_step(&mut pw, 0);
    let mut proof = cyc.prove(pw).expect("base bridge fold must prove");
    check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
    cyc.verify(proof.clone()).expect("base bridge fold must verify");
    for idx in 1..NBLOCKS {
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target(&inner, &proof);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_step(&mut pw, idx);
        proof = cyc.prove(pw).expect("bridge fold step must prove");
        cyc.verify(proof.clone()).expect("bridge fold step must verify");
    }
    let u32v = |w: &[KoalaBear]| -> Vec<u32> { w.iter().map(|x| x.as_canonical_u32()).collect() };
    assert_eq!(u32v(&proof.public_inputs[0..RW]), u32v(&genesis), "state R_initial == genesis");
    assert_eq!(u32v(&proof.public_inputs[RW..2 * RW]), u32v(&tip), "state R_latest == tip");
    assert_eq!(proof.public_inputs[2 * RW].as_canonical_u32() as u64, NBLOCKS as u64, "height");
    assert_eq!(u32v(&proof.public_inputs[bi + RW..bi + 2 * RW]), u32v(&reg_genesis), "reg_latest carried == reg_genesis (v1)");
    assert_eq!(u32v(&proof.public_inputs[bi + 3 * RW..bi + 4 * RW]), u32v(&null_genesis), "null_latest carried == null_genesis (v1)");
    let native_br = specie_prover::hash::bridge_root_12(&c24, &reg_genesis, &null_genesis, &specie_prover::poseidon2_w24::ZERO12);
    assert_eq!(u32v(&proof.public_inputs[bi + 4 * RW..bi + 5 * RW]), u32v(&native_br), "exposed bridgeRoot == native (v1: bd=ZERO12)");
    println!("===== INCREMENT-3 FOLD WELD: {NBLOCKS} v1 blocks folded with the bridge carried state + identity aggregate into ONE 2^{fold_k} cyclic proof; reg/null carried, bridgeRoot == native =====");
}

#[test]
fn zero_base_fee_block_unprovable_direct() {
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;
    use specie_prover::state_machine::BASE_FEE_GENESIS;
    const RW: usize = 12;
    const GW: usize = 16;

    let _dom = specie_fold::testkit::fixture_trace_domain();
    let (net_row, net_id) =
        specie_fold::testkit::fixture_net_row(&specie_fold::network_pins::fixture_genesis_id());
    let base_step_proves = |base_fee: u64| -> bool {
        let Some((bundle, genesis, _tip)) = make_one_block24_at_base_fee(base_fee) else { return false };
        let hdr = mine_canonicity_header_basefee(
            specie_fold::network_pins::fixture_genesis_id(), word_bytes12_kb(&bundle.pis[12..24]), word_bytes12_kb(&bundle.pis[42..54]), 7, base_fee,
        );
        let (bd, bp) = wrap_real_block_tx24(&bundle);
        let work_wrap = wrap_real_work24(&make_work24_bundle(HP_NBITS));
        let (cyc, tgts) = derive_fold_fixed_point(&bd.common, &work_wrap.0.common);
        let CycCanonDirectTargets { net_sel, network, condition, inner, block, block_vd, work, work_vd, pow_words, verifier_data_target, common: rec_common } = tgts;
        let bf_off = 2 * RW + 3 * GW + 1;
        let gid = id_groups_kb(&specie_fold::network_pins::fixture_genesis_id());
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, false);
        pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(
            &rec_common, &cyc.verifier_only,
            (0..RW).map(|i| (i, genesis[i])).chain((0..GW).map(|g| (2 * RW + g, gid[g])))
                .chain(std::iter::once((bf_off, KoalaBear::from_canonical_u64(BASE_FEE_GENESIS))))
                .chain((0..specie_fold::canonicity::NET_LIMBS).map(|l| {
                    let v = if l == 0 { net_id & 0xffff } else { net_id >> 16 };
                    (specie_fold::canonicity::NET_OFF_DIRECT + l, KoalaBear::from_canonical_u32(v))
                }))
                .collect(),
        ));
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        pw.set_proof_with_pis_target(&block, &bp);
        pw.set_cap_target(&block_vd.constants_sigmas_cap, &bd.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_vd.circuit_digest, bd.verifier_only.circuit_digest);
        let (wd, wp) = &work_wrap;
        pw.set_proof_with_pis_target(&work, wp);
        pw.set_cap_target(&work_vd.constants_sigmas_cap, &wd.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(work_vd.circuit_digest, wd.verifier_only.circuit_digest);
        for (i, s) in net_sel.iter().enumerate() { pw.set_bool_target(*s, i == net_row); }
        for (i, wd12) in hdr.pow_words().unwrap().iter().enumerate() {
            for (k, &limb) in wd12.iter().enumerate() { pw.set_target(pow_words[i * 12 + k], limb); }
        }
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cyc.prove(pw))) {
            Ok(Ok(proof)) => {
                check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
                cyc.verify(proof).is_ok()
            }
            _ => false,
        }
    };

    assert!(base_step_proves(BASE_FEE_GENESIS), "a base_fee == BASE_FEE_GENESIS block MUST fold (green control)");
    assert!(!base_step_proves(0), "a base_fee = 0 header MUST be unprovable in the fold (zero-fee escape closed)");
    println!("OK: base_fee=2 folds; base_fee=0 (the base-fee division zero-fee escape) is unprovable in the canonicity fold");
}
