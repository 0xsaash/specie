//! In-circuit verifier for the inner p3 membership/transition block proof, plus the symbolic-constraint
//! evaluator it needs. Every extension value is inner (Challenge2 natively, SubextTarget<D_INNER> in
//! circuit); the outer extension field does not appear, since doing the inner arithmetic at the outer
//! degree would multiply the per-query cost and push the circuit past the field's two-adicity.
//! Two properties are security-critical: the FRI verifier parameters (queries, proof-of-work bits,
//! blowup) are read from config::fri_params(), never a bare constant, so a dev-shaped verifier cannot
//! accept a production proof; and the preprocessed commitment is exposed as wrap public inputs so the
//! fold pins the canonical op-structure table.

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
use plonky2::iop::ext_target::SubextTarget;
use plonky2::iop::target::{BoolTarget, Target};
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use plonky2::plonk::config::{AlgebraicHasher, Poseidon2KoalaBearConfig};


use crate::*;


/// The three AIR-dependent inputs to the otherwise AIR-agnostic in-circuit verify core.
pub struct AirInputs<'a> {
    pub log_quotient_degree: usize,
    pub folded_fn: fn(&MembershipBundle, Challenge2, &Selectors2) -> Challenge2,
    pub constraints: &'a [SymbolicExpression<KoalaBear>],
}

/// Wraps D_INNER base targets as one inner-extension target.
pub fn pack_subext(base: [Target; D_INNER]) -> SubextTarget<D_INNER> {
    SubextTarget(base)
}

/// In-circuit values of the trace rows, public values and row selectors that constraints read.
pub struct EvalEnv {
    pub main_local: Vec<SubextTarget<D_INNER>>,
    pub main_next: Vec<SubextTarget<D_INNER>>,
    pub preprocessed_local: Vec<SubextTarget<D_INNER>>,
    pub preprocessed_next: Vec<SubextTarget<D_INNER>>,
    pub public_values: Vec<SubextTarget<D_INNER>>,
    pub is_first_row: SubextTarget<D_INNER>,
    pub is_last_row: SubextTarget<D_INNER>,
    pub is_transition: SubextTarget<D_INNER>,
}
/// Memo of evaluated symbolic nodes, keyed by node address so shared subtrees evaluate once.
pub type EvalCache = std::collections::HashMap<*const SymbolicExpression<KoalaBear>, SubextTarget<D_INNER>>;

/// Evaluates a shared symbolic expression in circuit, memoized so the DAG is walked linearly.
pub fn eval_symbolic_rc(
    builder: &mut CircuitBuilder<KoalaBear, D, NHO>,
    env: &EvalEnv,
    cache: &mut EvalCache,
    expr: &std::rc::Rc<SymbolicExpression<KoalaBear>>,
) -> SubextTarget<D_INNER> {
    let key = std::rc::Rc::as_ptr(expr);
    if let Some(t) = cache.get(&key) {
        return *t;
    }
    let t = eval_symbolic_node(builder, env, cache, expr);
    cache.insert(key, t);
    t
}

/// Evaluates one symbolic constraint node in circuit, recursing through the cache.
pub fn eval_symbolic_node(
    builder: &mut CircuitBuilder<KoalaBear, D, NHO>,
    env: &EvalEnv,
    cache: &mut EvalCache,
    expr: &SymbolicExpression<KoalaBear>,
) -> SubextTarget<D_INNER> {
    match expr {
        SymbolicExpression::Variable(v) => match v.entry {
            Entry::Main { offset } => match offset {
                0 => env.main_local[v.index],
                1 => env.main_next[v.index],
                _ => panic!("uni-stark window size is 2; offset {} unexpected", offset),
            },
            Entry::Preprocessed { offset } => match offset {
                0 => env.preprocessed_local[v.index],
                1 => env.preprocessed_next[v.index],
                _ => panic!("uni-stark window size is 2; offset {} unexpected", offset),
            },
            Entry::Public => env.public_values[v.index],
            other => panic!("entry {:?} not in this AIR set", other),
        },
        SymbolicExpression::IsFirstRow => env.is_first_row,
        SymbolicExpression::IsLastRow => env.is_last_row,
        SymbolicExpression::IsTransition => env.is_transition,
        SymbolicExpression::Constant(c) => builder.constant_subext::<D_INNER>(Challenge2::from_base(*c)),
        SymbolicExpression::Add { x, y, .. } => {
            let xt = eval_symbolic_rc(builder, env, cache, x);
            let yt = eval_symbolic_rc(builder, env, cache, y);
            builder.add_subext::<D_INNER>(xt, yt)
        }
        SymbolicExpression::Sub { x, y, .. } => {
            let xt = eval_symbolic_rc(builder, env, cache, x);
            let yt = eval_symbolic_rc(builder, env, cache, y);
            builder.sub_subext::<D_INNER>(xt, yt)
        }
        SymbolicExpression::Neg { x, .. } => {
            let xt = eval_symbolic_rc(builder, env, cache, x);
            let zero = builder.zero_subext::<D_INNER>();
            builder.sub_subext::<D_INNER>(zero, xt)
        }
        SymbolicExpression::Mul { x, y, .. } => {
            let xt = eval_symbolic_rc(builder, env, cache, x);
            let yt = eval_symbolic_rc(builder, env, cache, y);
            builder.mul_subext::<D_INNER>(xt, yt)
        }
    }
}

/// Optional ordered recording of every (target, value) pair that wit_base assigns; off by default.
pub mod wit_log {
    use super::{KoalaBear, Target};
    use core::cell::RefCell;
    thread_local! {
        static LOG: RefCell<Option<Vec<(Target, KoalaBear)>>> = RefCell::new(None);
    }
    pub fn start() { LOG.with(|l| *l.borrow_mut() = Some(Vec::new())); }
    pub fn take() -> Option<Vec<(Target, KoalaBear)>> { LOG.with(|l| l.borrow_mut().take()) }
    #[inline]
    pub fn active() -> bool { LOG.with(|l| l.borrow().is_some()) }
    #[inline]
    pub(super) fn push(t: Target, v: KoalaBear) {
        LOG.with(|l| { if let Some(v2) = l.borrow_mut().as_mut() { v2.push((t, v)); } });
    }
}

/// Creates a virtual target, sets its witness value, and records it when logging is active.
pub fn wit_base(
    builder: &mut CircuitBuilder<KoalaBear, D, NHO>,
    pw: &mut PartialWitness<KoalaBear>,
    v: KoalaBear,
) -> Target {
    let t = builder.add_virtual_target();
    pw.set_target(t, v);
    if wit_log::active() { wit_log::push(t, v); }
    t
}

/// Witnesses an inner extension element as D_INNER packed base targets.
pub fn wit_subext(
    builder: &mut CircuitBuilder<KoalaBear, D, NHO>,
    pw: &mut PartialWitness<KoalaBear>,
    v: Challenge2,
) -> SubextTarget<D_INNER> {
    let b4 = challenge2_to_base(v);
    SubextTarget(core::array::from_fn(|i| wit_base(builder, pw, b4[i])))
}

/// In-circuit padding-free sponge over a row of base targets, matching the MMCS leaf hash.
pub fn hash_row_in_circuit(
    builder: &mut CircuitBuilder<KoalaBear, D, NHO>,
    swap_false: BoolTarget,
    row: &[Target],
) -> [Target; 8] {
    let zero = builder.zero();
    let mut state: [Target; 16] = core::array::from_fn(|_| zero);
    for chunk in row.chunks(8) {
        for (i, &v) in chunk.iter().enumerate() {
            state[i] = v;
        }
        let perm_in = Poseidon31Permutation::<Target>::new(state.iter().copied());
        let perm_out =
            <Hgb as AlgebraicHasher<KoalaBear, NHO>>::permute_swapped(perm_in, swap_false, builder);
        let out = perm_out.as_ref();
        for i in 0..16 {
            state[i] = out[i];
        }
    }
    core::array::from_fn(|i| state[i])
}

/// Builds the in-circuit verifier for a membership block proof, exposing the given public inputs.
pub fn verify_membership_block_proof_with_pi(
    builder: &mut CircuitBuilder<KoalaBear, D, NHO>,
    pw: &mut PartialWitness<KoalaBear>,
    bundle: &MembershipBundle,
    pi_witness: &[KoalaBear],
    corrupt_commit: bool,
    corrupt_fri_sibling: bool,
    corrupt_pow: bool,
    corrupt_query_index: bool,
    corrupt_opened_value: bool,
    corrupt_input_opening: bool,
    ai: &AirInputs,
) -> Vec<Target> {
    let proof = &bundle.proof;
    let degree_bits = proof.degree_bits;
    assert_eq!(pi_witness.len(), bundle.pis.len(), "pi_witness arity == 2N");
    let (_lb, num_queries, pow_bits) = crate::config::fri_params();
    assert_eq!(
        num_queries,
        bundle.proof.opening_proof.query_proofs.len(),
        "wrap query count (fri_params) must equal the proof's query_proofs count — else the verifier under-checks"
    );
    let wrap_prof = std::env::var("WRAP_PROFILE").is_ok();
    let g_fn_start = builder.num_gates();

    let tr = native_transcript2(bundle);
    let qd = native_quotient_domains(bundle, ai.log_quotient_degree);
    let quotient_native = native_quotient(bundle, &tr, &qd);
    let sels = native_selectors(degree_bits, tr.zeta);
    let folded_native = (ai.folded_fn)(bundle, tr.constraint_alpha, &sels);
    assert_eq!(
        folded_native * sels.inv_zeroifier,
        quotient_native,
        "native OOD must hold for the real membership proof"
    );

    let mut ch = CircuitChallenger::new(builder);
    let db = builder.constant(KoalaBear::from_canonical_usize(degree_bits));
    ch.observe(builder, db);
    let mut trace_commit: [KoalaBear; 8] = proof.commitments.trace.into();
    if corrupt_commit {
        trace_commit[0] += KoalaBear::one();
    }
    let trace_commit_t: Vec<Target> =
        trace_commit.iter().map(|&w| wit_base(builder, pw, w)).collect();
    ch.observe_slice(builder, &trace_commit_t);
    let preproc_commit: [KoalaBear; 8] = proof.commitments.preprocessed.into();
    let preproc_commit_t: Vec<Target> =
        preproc_commit.iter().map(|&w| wit_base(builder, pw, w)).collect();
    ch.observe_slice(builder, &preproc_commit_t);
    let pi_targets: Vec<Target> =
        (0..bundle.pis.len()).map(|_| builder.add_virtual_public_input()).collect();
    for (t, &v) in pi_targets.iter().zip(pi_witness) {
        pw.set_target(*t, v);
    }
    ch.observe_slice(builder, &pi_targets);
    for &t in &preproc_commit_t {
        let pi = builder.add_virtual_public_input();
        builder.connect(pi, t);
    }
    let alpha_b = ch.sample_ext_base::<D_INNER>(builder);
    let quot_commit: [KoalaBear; 8] = proof.commitments.quotient_chunks.into();
    let quot_commit_t: Vec<Target> =
        quot_commit.iter().map(|&w| wit_base(builder, pw, w)).collect();
    ch.observe_slice(builder, &quot_commit_t);
    let zeta_b = ch.sample_ext_base::<D_INNER>(builder);
    let ov = &proof.opened_values;
    let trace_local_t: Vec<SubextTarget<D_INNER>> = ov
        .trace_local
        .iter()
        .enumerate()
        .map(|(i, &e)| {
            let v = if corrupt_opened_value && i == 0 { e + Challenge2::one() } else { e };
            wit_subext(builder, pw, v)
        })
        .collect();
    let trace_next_t: Vec<SubextTarget<D_INNER>> =
        ov.trace_next.iter().map(|&e| wit_subext(builder, pw, e)).collect();
    let preprocessed_local_t: Vec<SubextTarget<D_INNER>> =
        ov.preprocessed_local.iter().map(|&e| wit_subext(builder, pw, e)).collect();
    let preprocessed_next_t: Vec<SubextTarget<D_INNER>> =
        ov.preprocessed_next.iter().map(|&e| wit_subext(builder, pw, e)).collect();
    let quotient_chunks_t: Vec<Vec<SubextTarget<D_INNER>>> = ov
        .quotient_chunks
        .iter()
        .map(|chunk| chunk.iter().map(|&e| wit_subext(builder, pw, e)).collect())
        .collect();
    for t in trace_local_t
        .iter()
        .chain(trace_next_t.iter())
        .chain(preprocessed_local_t.iter())
        .chain(preprocessed_next_t.iter())
        .chain(quotient_chunks_t.iter().flatten())
    {
        ch.observe_slice(builder, &t.0);
    }
    let pcs_alpha_b = ch.sample_ext_base::<D_INNER>(builder);
    let mut beta_bs: Vec<[Target; D_INNER]> = Vec::new();
    let mut cp_commit_ts: Vec<[Target; 8]> = Vec::new();
    for comm in &proof.opening_proof.commit_phase_commits {
        let cw: [KoalaBear; 8] = (*comm).into();
        let cw_t: [Target; 8] = core::array::from_fn(|i| wit_base(builder, pw, cw[i]));
        ch.observe_slice(builder, &cw_t);
        cp_commit_ts.push(cw_t);
        beta_bs.push(ch.sample_ext_base::<D_INNER>(builder));
    }

    let final_poly_t: SubextTarget<D_INNER> = wit_subext(builder, pw, proof.opening_proof.final_poly);
    {
        ch.observe_slice(builder, &final_poly_t.0);
        let pow_w = {
            let mut w = proof.opening_proof.pow_witness;
            if corrupt_pow {
                w += KoalaBear::one();
            }
            wit_base(builder, pw, w)
        };
        ch.observe(builder, pow_w);
        let pow_sample = ch.sample_base(builder);
        let low = builder.low_bits(pow_sample, pow_bits, false, KoalaBear::EXP0);
        for b in &low {
            builder.assert_zero(b.target);
        }
    }

    let alpha_t = pack_subext(alpha_b);
    let zeta_t = pack_subext(zeta_b);
    let pcs_alpha_t = pack_subext(pcs_alpha_b);
    let beta_ts: Vec<SubextTarget<D_INNER>> = beta_bs.iter().map(|b| pack_subext(*b)).collect();

    let zero_ext = builder.zero_subext::<D_INNER>();
    let one_ext = builder.one_subext::<D_INNER>();
    let swap_false = builder._false();

    let log_blowup = crate::config::fri_params().0;
    let log_max_height = proof.opening_proof.commit_phase_commits.len() + log_blowup;


    let quotient_flat_t: Vec<SubextTarget<D_INNER>> =
        quotient_chunks_t.iter().flat_map(|ch| ch.iter().copied()).collect();
    let ro_ranges: [(&[SubextTarget<D_INNER>], bool); 5] = [
        (&trace_local_t, false),
        (&trace_next_t, true),
        (&preprocessed_local_t, false),
        (&preprocessed_next_t, true),
        (&quotient_flat_t, false),
    ];
    let mut ro_start_pow: Vec<SubextTarget<D_INNER>> = Vec::with_capacity(5);
    let mut ro_s_zeta: Vec<SubextTarget<D_INNER>> = Vec::with_capacity(5);
    {
        let mut alpha_running = one_ext;
        for (vals, _) in ro_ranges.iter() {
            ro_start_pow.push(alpha_running);
            let mut s_fold = zero_ext;
            for &p in vals.iter().rev() {
                s_fold = builder.mul_add_subext::<D_INNER>(pcs_alpha_t, s_fold, p);
            }
            ro_s_zeta.push(s_fold);
            let mut base = pcs_alpha_t;
            let mut e = vals.len();
            while e > 0 {
                if e & 1 == 1 {
                    alpha_running = builder.mul_subext::<D_INNER>(alpha_running, base);
                }
                e >>= 1;
                if e > 0 {
                    base = builder.mul_subext::<D_INNER>(base, base);
                }
            }
        }
    }
    let zeta_next_t = {
        let g_trace = builder.constant_subext::<D_INNER>(Challenge2::two_adic_generator(degree_bits));
        builder.mul_subext::<D_INNER>(zeta_t, g_trace)
    };

    let g_pre_queries = builder.num_gates();
    let (mut gq_start, mut gq_merkle, mut gq_ro, mut gq_fold) = (0usize, 0usize, 0usize, 0usize);
    for query_i in 0..num_queries {
        let index0 = tr.query_indices[query_i];
        if query_i == 0 { gq_start = builder.num_gates(); }

        let idx_sample = ch.sample_base(builder);
        let idx_bits = builder.low_bits(idx_sample, log_max_height, false, KoalaBear::EXP0);
        let mut idx_acc = builder.zero();
        for (j, b) in idx_bits.iter().enumerate() {
            let w = builder.constant(KoalaBear::from_canonical_u64(1u64 << j));
            idx_acc = builder.mul_add(b.target, w, idx_acc);
        }
        let idx_wit = {
            let mut e = index0;
            if corrupt_query_index && query_i == 0 {
                e += 1;
            }
            wit_base(builder, pw, KoalaBear::from_canonical_usize(e))
        };
        builder.connect(idx_acc, idx_wit);

        let trace_log_height = degree_bits + log_blowup;
        let bits_reduced = log_max_height - trace_log_height;
        let input_proof = &proof.opening_proof.query_proofs[query_i].input_proof;
        let trace_row_t: Vec<Target> = input_proof[0].opened_values[0]
            .iter()
            .enumerate()
            .map(|(i, &v)| {
                let mut vv = v;
                if corrupt_input_opening && query_i == 0 && i == 0 {
                    vv += KoalaBear::one();
                }
                wit_base(builder, pw, vv)
            })
            .collect();
        {
            let mut node = hash_row_in_circuit(builder, swap_false, &trace_row_t);
            for (si, sib) in input_proof[0].opening_proof.iter().enumerate() {
                let sib_t: [Target; 8] = core::array::from_fn(|i| wit_base(builder, pw, sib[i]));
                let st: [Target; 16] =
                    core::array::from_fn(|i| if i < 8 { node[i] } else { sib_t[i - 8] });
                let perm_in = Poseidon31Permutation::<Target>::new(st.iter().copied());
                let perm_out = <Hgb as AlgebraicHasher<KoalaBear, NHO>>::permute_swapped(
                    perm_in,
                    idx_bits[bits_reduced + si],
                    builder,
                );
                node = core::array::from_fn(|i| perm_out.as_ref()[i]);
            }
            for i in 0..8 {
                builder.connect(node[i], trace_commit_t[i]);
            }
        }
        let preproc_row_t: Vec<Target> = input_proof[1].opened_values[0]
            .iter()
            .map(|&v| wit_base(builder, pw, v))
            .collect();
        {
            let mut pnode = hash_row_in_circuit(builder, swap_false, &preproc_row_t);
            for (si, sib) in input_proof[1].opening_proof.iter().enumerate() {
                let sib_t: [Target; 8] = core::array::from_fn(|i| wit_base(builder, pw, sib[i]));
                let st: [Target; 16] =
                    core::array::from_fn(|i| if i < 8 { pnode[i] } else { sib_t[i - 8] });
                let perm_in = Poseidon31Permutation::<Target>::new(st.iter().copied());
                let perm_out = <Hgb as AlgebraicHasher<KoalaBear, NHO>>::permute_swapped(
                    perm_in,
                    idx_bits[bits_reduced + si],
                    builder,
                );
                pnode = core::array::from_fn(|i| perm_out.as_ref()[i]);
            }
            for i in 0..8 {
                builder.connect(pnode[i], preproc_commit_t[i]);
            }
        }
        let mut quot_row_t: Vec<Target> = Vec::new();
        for chunk_vals in &input_proof[2].opened_values {
            for &v in chunk_vals {
                quot_row_t.push(wit_base(builder, pw, v));
            }
        }
        {
            let mut qnode = hash_row_in_circuit(builder, swap_false, &quot_row_t);
            for (si, sib) in input_proof[2].opening_proof.iter().enumerate() {
                let sib_t: [Target; 8] = core::array::from_fn(|i| wit_base(builder, pw, sib[i]));
                let st: [Target; 16] =
                    core::array::from_fn(|i| if i < 8 { qnode[i] } else { sib_t[i - 8] });
                let perm_in = Poseidon31Permutation::<Target>::new(st.iter().copied());
                let perm_out = <Hgb as AlgebraicHasher<KoalaBear, NHO>>::permute_swapped(
                    perm_in,
                    idx_bits[bits_reduced + si],
                    builder,
                );
                qnode = core::array::from_fn(|i| perm_out.as_ref()[i]);
            }
            for i in 0..8 {
                builder.connect(qnode[i], quot_commit_t[i]);
            }
        }
        if query_i == 0 { gq_merkle = builder.num_gates(); }

        let (ro_desc, _ro_terms) = native_reduced_openings_for(bundle, &tr, query_i, index0);
        let layers = native_fri_query(bundle, &tr, query_i, index0, &ro_desc);

        let x_t = {
            let h = KoalaBear::two_adic_generator(trace_log_height);
            let mut acc = one_ext;
            for j in 0..trace_log_height {
                let cj = builder
                    .constant_subext::<D_INNER>(Challenge2::from_base(h.exp_u64(1u64 << (trace_log_height - 1 - j))));
                let factor = builder.select_subext::<D_INNER>(idx_bits[bits_reduced + j], cj, one_ext);
                acc = builder.mul_subext::<D_INNER>(acc, factor);
            }
            let g0 = builder.constant_subext::<D_INNER>(Challenge2::from_base(KoalaBear::generator()));
            builder.mul_subext::<D_INNER>(g0, acc)
        };
        const _: () = assert!(D == D_INNER, "the Horner scan reinterprets an inner value as outer");
        let horner = |builder: &mut CircuitBuilder<KoalaBear, D, NHO>, cells: &[Target]| {
            let mut rf = plonky2::util::reducing::ReducingFactorTarget::new(
                plonky2::iop::ext_target::ExtensionTarget(pcs_alpha_t.0),
            );
            SubextTarget(rf.reduce_base(cells, builder).0)
        };
        let h_trace = horner(builder, &trace_row_t);
        let h_pre = horner(builder, &preproc_row_t);
        let h_quot = horner(builder, &quot_row_t);
        let den_z = builder.sub_subext::<D_INNER>(x_t, zeta_t);
        let den_zg = builder.sub_subext::<D_INNER>(x_t, zeta_next_t);
        let inv_z = builder.inverse_subext::<D_INNER>(den_z);
        let inv_zg = builder.inverse_subext::<D_INNER>(den_zg);
        let mut ro = zero_ext;
        for (r, h_m) in [h_trace, h_trace, h_pre, h_pre, h_quot].into_iter().enumerate() {
            let num = builder.sub_subext::<D_INNER>(h_m, ro_s_zeta[r]);
            let inv = if ro_ranges[r].1 { inv_zg } else { inv_z };
            let term = builder.mul_subext::<D_INNER>(num, inv);
            ro = builder.mul_add_subext::<D_INNER>(ro_start_pow[r], term, ro);
        }
        let mut ro_target_by_lh: BTreeMap<usize, SubextTarget<D_INNER>> = BTreeMap::new();
        ro_target_by_lh.insert(trace_log_height, ro);
        if query_i == 0 { gq_ro = builder.num_gates(); }

        let mut folded_eval_t = zero_ext;
        for (li, layer) in layers.iter().enumerate() {
            if layer.ro_add {
                let ro_t = *ro_target_by_lh
                    .get(&(layer.log_folded_height + 1))
                    .expect("ro bucket for this layer present");
                folded_eval_t = builder.add_subext::<D_INNER>(folded_eval_t, ro_t);
            }
            let sibling_t = wit_subext(
                builder,
                pw,
                proof.opening_proof.query_proofs[query_i].commit_phase_openings[li].sibling_value,
            );
            let bit_li = idx_bits[li];
            let e0_t = builder.select_subext::<D_INNER>(bit_li, sibling_t, folded_eval_t);
            let e1_t = builder.select_subext::<D_INNER>(bit_li, folded_eval_t, sibling_t);
            let leaf_t: [Target; 2 * D_INNER] = core::array::from_fn(|i| {
                if i < D_INNER { e0_t.0[i] } else { e1_t.0[i - D_INNER] }
            });
            let mut node: [Target; 8] = hash_row_in_circuit(builder, swap_false, &leaf_t);
            for (si, sib) in layer.siblings_path.iter().enumerate() {
                let sib_t: [Target; 8] = core::array::from_fn(|i| {
                    let mut w = sib[i];
                    if corrupt_fri_sibling && query_i == 0 && li == 0 && si == 0 && i == 0 {
                        w += KoalaBear::one();
                    }
                    wit_base(builder, pw, w)
                });
                let st: [Target; 16] =
                    core::array::from_fn(|i| if i < 8 { node[i] } else { sib_t[i - 8] });
                let perm_in = Poseidon31Permutation::<Target>::new(st.iter().copied());
                let perm_out = <Hgb as AlgebraicHasher<KoalaBear, NHO>>::permute_swapped(
                    perm_in,
                    idx_bits[li + 1 + si],
                    builder,
                );
                node = core::array::from_fn(|i| perm_out.as_ref()[i]);
            }
            for i in 0..8 {
                builder.connect(node[i], cp_commit_ts[li][i]);
            }

            let lh = layer.log_folded_height;
            let g = Challenge2::two_adic_generator(lh + 1);
            let mut xs0_t = one_ext;
            for j in 0..lh {
                let cj = builder.constant_subext::<D_INNER>(g.exp_u64(1u64 << (lh - 1 - j)));
                let factor = builder.select_subext::<D_INNER>(idx_bits[li + 1 + j], cj, one_ext);
                xs0_t = builder.mul_subext::<D_INNER>(xs0_t, factor);
            }
            let beta_t = beta_ts[li];
            let xs1_t = builder.sub_subext::<D_INNER>(zero_ext, xs0_t);
            let d_beta = builder.sub_subext::<D_INNER>(beta_t, xs0_t);
            let d_e = builder.sub_subext::<D_INNER>(e1_t, e0_t);
            let numf = builder.mul_subext::<D_INNER>(d_beta, d_e);
            let den = builder.sub_subext::<D_INNER>(xs1_t, xs0_t);
            let frac = builder.div_subext::<D_INNER>(numf, den);
            folded_eval_t = builder.add_subext::<D_INNER>(e0_t, frac);
        }
        builder.connect_subext::<D_INNER>(folded_eval_t, final_poly_t);
        if query_i == 0 { gq_fold = builder.num_gates(); }
    }
    let g_queries_done = builder.num_gates();

    let g_sel = Challenge2::two_adic_generator(degree_bits);
    let mut zh = zeta_t;
    for _ in 0..degree_bits {
        zh = builder.mul_subext::<D_INNER>(zh, zh);
    }
    let zh = builder.sub_subext::<D_INNER>(zh, one_ext);
    let g_inv_t = builder.constant_subext::<D_INNER>(g_sel.inverse());
    let zeta_m1 = builder.sub_subext::<D_INNER>(zeta_t, one_ext);
    let is_first_t = builder.div_subext::<D_INNER>(zh, zeta_m1);
    let zeta_minus_ginv = builder.sub_subext::<D_INNER>(zeta_t, g_inv_t);
    let is_last_t = builder.div_subext::<D_INNER>(zh, zeta_minus_ginv);
    let is_transition_t = zeta_minus_ginv;
    let inv_zeroifier_t = builder.inverse_subext::<D_INNER>(zh);

    let main_local: Vec<SubextTarget<D_INNER>> = trace_local_t.clone();
    let main_next: Vec<SubextTarget<D_INNER>> = trace_next_t.clone();
    let preprocessed_local: Vec<SubextTarget<D_INNER>> = preprocessed_local_t.clone();
    let preprocessed_next: Vec<SubextTarget<D_INNER>> = preprocessed_next_t.clone();
    let public_values: Vec<SubextTarget<D_INNER>> = pi_targets
        .iter()
        .map(|&pt| builder.convert_to_subext::<D_INNER>(pt))
        .collect();

    let env = EvalEnv {
        main_local,
        main_next,
        preprocessed_local,
        preprocessed_next,
        public_values,
        is_first_row: is_first_t,
        is_last_row: is_last_t,
        is_transition: is_transition_t,
    };
    let constraints = ai.constraints;
    let mut cache: EvalCache = std::collections::HashMap::new();
    let mut acc = builder.zero_subext::<D_INNER>();
    for c in constraints {
        let c_t = eval_symbolic_node(builder, &env, &mut cache, c);
        let scaled = builder.mul_subext::<D_INNER>(acc, alpha_t);
        acc = builder.add_subext::<D_INNER>(scaled, c_t);
    }

    let g_constraints_done = builder.num_gates();
    let num_chunks = qd.chunk_shifts.len();
    let mut zps_t: Vec<SubextTarget<D_INNER>> = Vec::new();
    for i in 0..num_chunks {
        let mut prod = builder.one_subext::<D_INNER>();
        for j in 0..num_chunks {
            if j == i {
                continue;
            }
            let shift_inv = builder.constant_subext::<D_INNER>(qd.chunk_shifts[j].inverse());
            let mut a = builder.mul_subext::<D_INNER>(zeta_t, shift_inv);
            for _ in 0..qd.chunk_log_n {
                a = builder.mul_subext::<D_INNER>(a, a);
            }
            let zp_zeta = builder.sub_subext::<D_INNER>(a, one_ext);
            let zp_first = zp_at_point(qd.chunk_shifts[i], qd.chunk_shifts[j], qd.chunk_log_n);
            let zp_first_inv = builder.constant_subext::<D_INNER>(zp_first.inverse());
            let ratio = builder.mul_subext::<D_INNER>(zp_zeta, zp_first_inv);
            prod = builder.mul_subext::<D_INNER>(prod, ratio);
        }
        zps_t.push(prod);
    }
    let mut quotient_t = builder.zero_subext::<D_INNER>();
    for (ch_i, ch_t) in quotient_chunks_t.iter().enumerate() {
        for (e_i, &c_t) in ch_t.iter().enumerate() {
            let mono = builder.constant_subext::<D_INNER>(ef_monomial(e_i));
            let t1 = builder.mul_subext::<D_INNER>(zps_t[ch_i], mono);
            let t2 = builder.mul_subext::<D_INNER>(t1, c_t);
            quotient_t = builder.add_subext::<D_INNER>(quotient_t, t2);
        }
    }
    let lhs = builder.mul_subext::<D_INNER>(acc, inv_zeroifier_t);
    builder.connect_subext::<D_INNER>(lhs, quotient_t);

    if wrap_prof {
        let g_end = builder.num_gates();
        let q0 = gq_fold.saturating_sub(gq_start);
        println!("WRAP GATE BREAKDOWN ({} cols x 2^{} rows, {} queries):", bundle.proof.opened_values.trace_local.len(), degree_bits, num_queries);
        println!("  transcript + zeta witnessing : {:>9}", g_pre_queries - g_fn_start);
        println!("  query loop TOTAL             : {:>9}   ({} queries)", g_queries_done - g_pre_queries, num_queries);
        println!("    per-query (q0)             : {:>9}", q0);
        println!("      input-open Merkle climbs : {:>9}   (trace+preproc+quotient row hash + paths)", gq_merkle.saturating_sub(gq_start));
        println!("      reduced-opening arith    : {:>9}   (pcs_alpha fold over all opened cols)", gq_ro.saturating_sub(gq_merkle));
        println!("      FRI fold chain           : {:>9}", gq_fold.saturating_sub(gq_ro));
        println!("  AIR constraint fold at zeta  : {:>9}   (DAG-cached symbolic eval)", g_constraints_done - g_queries_done);
        println!("  quotient recombination + OOD : {:>9}", g_end - g_constraints_done);
        println!("  TOTAL verifier gates         : {:>9}", g_end - g_fn_start);
        println!("  --- gate-type census (whole builder at this point) ---");
        let census = builder.gate_census();
        let total: usize = census.iter().map(|(_, n)| *n).sum();
        for (id, n) in census.iter() {
            if *n * 1000 >= total {
                println!("    {:>9}  {:>5.1}%  {}", n, 100.0 * *n as f64 / total as f64, id);
            }
        }
        println!("    {:>9}  100.0%  TOTAL GATE INSTANCES", total);
    }

    pi_targets
}

/// Error: the inner proof fails its own AIR at the out-of-domain point.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OodMismatch;

/// Native out-of-domain consistency check as a typed result, run before building the wrap.
pub fn native_ood_check(bundle: &MembershipBundle, ai: &AirInputs) -> Result<(), OodMismatch> {
    if crate::config::fri_params().1 != bundle.proof.opening_proof.query_proofs.len() { return Err(OodMismatch); }
    let tr = native_transcript2(bundle);
    let qd = native_quotient_domains(bundle, ai.log_quotient_degree);
    let quotient_native = native_quotient(bundle, &tr, &qd);
    let sels = native_selectors(bundle.proof.degree_bits, tr.zeta);
    let folded_native = (ai.folded_fn)(bundle, tr.constraint_alpha, &sels);
    if folded_native * sels.inv_zeroifier == quotient_native { Ok(()) } else { Err(OodMismatch) }
}

/// Builds the in-circuit verifier for a membership block proof using its own public inputs.
pub fn verify_membership_block_proof(
    builder: &mut CircuitBuilder<KoalaBear, D, NHO>,
    pw: &mut PartialWitness<KoalaBear>,
    bundle: &MembershipBundle,
) -> Vec<Target> {
    let (lqd, cs) = membership_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded, constraints: &cs };
    verify_membership_block_proof_with_pi(builder, pw, bundle, &bundle.pis, false, false, false, false, false, false, &ai)
}

/// Transition-air variant taking explicit exposed public inputs, so tests can drive forged ones.
pub fn verify_transition_block_proof_with_pi(
    builder: &mut CircuitBuilder<KoalaBear, D, NHO>,
    pw: &mut PartialWitness<KoalaBear>,
    bundle: &MembershipBundle,
    pi_witness: &[KoalaBear],
) -> Vec<Target> {
    let (lqd, cs) = transition_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_t, constraints: &cs };
    verify_membership_block_proof_with_pi(builder, pw, bundle, pi_witness, false, false, false, false, false, false, &ai)
}

/// Builds the in-circuit verifier for a transition block proof, exposing its public inputs.
pub fn verify_transition_block_proof(
    builder: &mut CircuitBuilder<KoalaBear, D, NHO>,
    pw: &mut PartialWitness<KoalaBear>,
    bundle: &MembershipBundle,
) -> Vec<Target> {
    verify_transition_block_proof_with_pi(builder, pw, bundle, &bundle.pis)
}

/// Seed recursion common data for the KoalaBear cyclic IVC; start point of the fixed-point loop.
pub fn common_data_for_recursion_kb(
) -> plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO> {
    use plonky2::gates::noop::NoopGate;
    let builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let data = builder.build::<C>();
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let proof = builder.add_virtual_proof_with_pis(&data.common);
    let vd = builder.add_virtual_verifier_data(data.common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&proof, &vd, &data.common);
    let data = builder.build::<C>();
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let proof = builder.add_virtual_proof_with_pis(&data.common);
    let vd = builder.add_virtual_verifier_data(data.common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&proof, &vd, &data.common);
    force_constant_gate(&mut builder);
    while builder.num_gates() < 1 << 12 {
        builder.add_gate(NoopGate, vec![]);
    }
    builder.build::<C>().common
}

/// Forces a ConstantGate into the builder's gate set without placing an instance.
pub fn force_constant_gate(builder: &mut CircuitBuilder<KoalaBear, D, NHO>) {
    use plonky2::gates::constant::ConstantGate;
    use plonky2::gates::gate::GateRef;
    let num_consts = builder.config.num_constants;
    builder.add_gate_to_gate_set(GateRef::new(ConstantGate::new(num_consts)));
}
