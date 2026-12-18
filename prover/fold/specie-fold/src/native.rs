//! Native (out-of-circuit) reference machinery for the inner STARK proof that the wrap circuit
//! re-verifies: transcript replay, quotient domains, selectors, constraint folding and FRI queries.
//!
//! Layer: this file works on the INNER p3 membership proof (`Proof<MyConfig2>`). Every
//! extension-field value is a `Challenge2`; the outer plonky2 extension type does not appear.
//! The two layers have independent degrees, so values cross layers only through explicit
//! conversions such as `challenge2_to_base`.
//!
//! Security-critical: the native FRI-query check reads `config::fri_params()` (the production
//! constants), not fixed development constants. Using development constants here would leave a
//! gap of roughly 36 bits of inner soundness. `gadgets.rs` and `wrap.rs` hold related logic.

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


/// Converts an inner-field element to its base-field limbs (one per inner degree).
pub fn challenge2_to_base(e: Challenge2) -> [KoalaBear; D_INNER] {
    let s = e.as_base_slice();
    core::array::from_fn(|i| s[i])
}
pub fn log2_strict(n: usize) -> usize {
    assert!(n.is_power_of_two());
    n.trailing_zeros() as usize
}
pub fn reverse_bits_len(x: usize, bits: usize) -> usize {
    let mut r = 0usize;
    for i in 0..bits {
        r |= ((x >> i) & 1) << (bits - 1 - i);
    }
    r
}

/// An inner STARK proof together with its public inputs and trace depth.
pub struct MembershipBundle {
    pub proof: p3_uni_stark::Proof<MyConfig2>,
    pub pis: Vec<KoalaBear>,
    pub depth: usize,
}

/// Challenges (alphas, zeta, fold betas, query indices) replayed from a proof's transcript.
pub struct Transcript2 {
    pub constraint_alpha: Challenge2,
    pub pcs_alpha: Challenge2,
    pub zeta: Challenge2,
    pub betas: Vec<Challenge2>,
    pub query_indices: Vec<usize>,
}
pub fn native_transcript2(bundle: &MembershipBundle) -> Transcript2 {
    let proof = &bundle.proof;
    let mut ch = Challenger2::new(SpeciePerm16);
    ch.observe(KoalaBear::from_canonical_usize(proof.degree_bits));
    ch.observe(proof.commitments.trace.clone());
    ch.observe(proof.commitments.preprocessed.clone());
    ch.observe_slice(&bundle.pis);
    let constraint_alpha: Challenge2 = ch.sample_ext_element();
    ch.observe(proof.commitments.quotient_chunks.clone());
    let zeta: Challenge2 = ch.sample();
    {
        let ov = &proof.opened_values;
        for &y in ov
            .trace_local
            .iter()
            .chain(ov.trace_next.iter())
            .chain(ov.preprocessed_local.iter())
            .chain(ov.preprocessed_next.iter())
            .chain(ov.quotient_chunks.iter().flatten())
        {
            ch.observe_ext_element(y);
        }
    }
    let pcs_alpha: Challenge2 = ch.sample_ext_element();
    let mut betas = Vec::new();
    for comm in &proof.opening_proof.commit_phase_commits {
        ch.observe(comm.clone());
        let beta: Challenge2 = ch.sample_ext_element();
        betas.push(beta);
    }
    ch.observe_ext_element(proof.opening_proof.final_poly);
    let (_lb, num_queries, pow_bits) = crate::config::fri_params();
    let _ok = ch.check_witness(pow_bits, proof.opening_proof.pow_witness);
    let log_max_height = proof.opening_proof.commit_phase_commits.len() + fri_params().0;
    let query_indices: Vec<usize> =
        (0..num_queries).map(|_| ch.sample_bits(log_max_height)).collect();
    Transcript2 { constraint_alpha, pcs_alpha, zeta, betas, query_indices }
}

pub struct RoTerm2 {
    pub p_at_x: KoalaBear,
    pub p_at_z: Challenge2,
    pub z: Challenge2,
    pub x: Challenge2,
    pub log_height: usize,
}
pub fn native_reduced_openings_for(
    bundle: &MembershipBundle,
    tr: &Transcript2,
    query_i: usize,
    index: usize,
) -> (Vec<(usize, Challenge2)>, Vec<RoTerm2>) {
    let proof = &bundle.proof;
    let log_global_max_height = proof.opening_proof.commit_phase_commits.len() + fri_params().0;
    let alpha = tr.pcs_alpha;
    let zeta = tr.zeta;
    let degree_bits = proof.degree_bits;
    let trace_log_height = degree_bits + fri_params().0;
    let g_trace = Challenge2::two_adic_generator(degree_bits);
    let zeta_next = zeta * g_trace;
    let query = &proof.opening_proof.query_proofs[query_i];
    let input_proof = &query.input_proof;

    let mut terms: Vec<RoTerm2> = Vec::new();
    let mut reduced: BTreeMap<usize, (Challenge2, Challenge2)> = BTreeMap::new();
    {
        let batch_opening = &input_proof[0];
        let log_height = trace_log_height;
        let bits_reduced = log_global_max_height - log_height;
        let rev_reduced_index = reverse_bits_len(index >> bits_reduced, log_height);
        let x = Challenge2::from_base(
            KoalaBear::generator()
                * KoalaBear::two_adic_generator(log_height).exp_u64(rev_reduced_index as u64),
        );
        let mat_opening = batch_opening.opened_values[0].clone();
        let entry = reduced.entry(log_height).or_insert((Challenge2::one(), Challenge2::zero()));
        let pts: [(Challenge2, &Vec<Challenge2>); 2] = [
            (zeta, &proof.opened_values.trace_local),
            (zeta_next, &proof.opened_values.trace_next),
        ];
        for (z, ps_at_z) in pts {
            for (&p_at_x, &p_at_z) in mat_opening.iter().zip(ps_at_z) {
                let q = (-p_at_z + Challenge2::from_base(p_at_x)) / (-z + x);
                entry.1 += entry.0 * q;
                entry.0 *= alpha;
                terms.push(RoTerm2 { p_at_x, p_at_z, z, x, log_height });
            }
        }
    }
    {
        let batch_opening = &input_proof[1];
        let log_height = trace_log_height;
        let bits_reduced = log_global_max_height - log_height;
        let rev_reduced_index = reverse_bits_len(index >> bits_reduced, log_height);
        let x = Challenge2::from_base(
            KoalaBear::generator()
                * KoalaBear::two_adic_generator(log_height).exp_u64(rev_reduced_index as u64),
        );
        let mat_opening = batch_opening.opened_values[0].clone();
        let entry = reduced.entry(log_height).or_insert((Challenge2::one(), Challenge2::zero()));
        let pts: [(Challenge2, &Vec<Challenge2>); 2] = [
            (zeta, &proof.opened_values.preprocessed_local),
            (zeta_next, &proof.opened_values.preprocessed_next),
        ];
        for (z, ps_at_z) in pts {
            for (&p_at_x, &p_at_z) in mat_opening.iter().zip(ps_at_z) {
                let q = (-p_at_z + Challenge2::from_base(p_at_x)) / (-z + x);
                entry.1 += entry.0 * q;
                entry.0 *= alpha;
                terms.push(RoTerm2 { p_at_x, p_at_z, z, x, log_height });
            }
        }
    }
    {
        let batch_opening = &input_proof[2];
        let log_height = trace_log_height;
        let bits_reduced = log_global_max_height - log_height;
        let rev_reduced_index = reverse_bits_len(index >> bits_reduced, log_height);
        let x = Challenge2::from_base(
            KoalaBear::generator()
                * KoalaBear::two_adic_generator(log_height).exp_u64(rev_reduced_index as u64),
        );
        let entry = reduced.entry(log_height).or_insert((Challenge2::one(), Challenge2::zero()));
        for (chunk_idx, ps_at_z) in proof.opened_values.quotient_chunks.iter().enumerate() {
            let mat_opening = &batch_opening.opened_values[chunk_idx];
            for (&p_at_x, &p_at_z) in mat_opening.iter().zip(ps_at_z) {
                let q = (-p_at_z + Challenge2::from_base(p_at_x)) / (-zeta + x);
                entry.1 += entry.0 * q;
                entry.0 *= alpha;
                terms.push(RoTerm2 { p_at_x, p_at_z, z: zeta, x, log_height });
            }
        }
    }
    let ro_desc: Vec<(usize, Challenge2)> =
        reduced.into_iter().rev().map(|(lh, (_a, ro))| (lh, ro)).collect();
    (ro_desc, terms)
}

pub fn native_fold_row(index: usize, log_height: usize, beta: Challenge2, e0: Challenge2, e1: Challenge2) -> Challenge2 {
    let g = Challenge2::two_adic_generator(log_height + 1);
    let xs0 = g.exp_u64(reverse_bits_len(index, log_height) as u64);
    let xs1 = xs0 * Challenge2::two_adic_generator(1);
    e0 + (beta - xs0) * (e1 - e0) / (xs1 - xs0)
}

pub struct LayerTrace2 {
    pub log_folded_height: usize,
    pub index_pair: usize,
    pub index_sibling_mod2: usize,
    pub siblings_path: Vec<[KoalaBear; 8]>,
    pub comm: [KoalaBear; 8],
    pub evals0: Challenge2,
    pub evals1: Challenge2,
    pub folded_out: Challenge2,
    pub ro_add: bool,
}

pub fn native_fri_query(
    bundle: &MembershipBundle,
    tr: &Transcript2,
    query_i: usize,
    index0: usize,
    ro_desc: &[(usize, Challenge2)],
) -> Vec<LayerTrace2> {
    let proof = &bundle.proof;
    let log_global_max_height = proof.opening_proof.commit_phase_commits.len() + fri_params().0;
    let query = &proof.opening_proof.query_proofs[query_i];
    let log_max_height = log_global_max_height;
    let mut idx = index0;
    let mut folded_eval = Challenge2::zero();
    assert!(
        ro_desc.len() == 1 && ro_desc[0].0 == log_max_height,
        "GHSA-f69f: single-AIR native_fri_query expects exactly one reduced opening at log_max_height"
    );
    let mut ro_iter = ro_desc.iter().copied().peekable();
    let mut traces = Vec::new();
    let num_layers = tr.betas.len();
    for (li, log_folded_height) in (0..log_max_height).rev().take(num_layers).enumerate() {
        let mut ro_add = false;
        if let Some(&(lh, ro)) = ro_iter.peek() {
            if lh == log_folded_height + 1 {
                folded_eval += ro;
                ro_add = true;
                ro_iter.next();
            }
        }
        let beta = tr.betas[li];
        let comm: [KoalaBear; 8] = proof.opening_proof.commit_phase_commits[li].into();
        let step = &query.commit_phase_openings[li];
        let sibling_value: Challenge2 = step.sibling_value;
        let index_sibling = idx ^ 1;
        let index_pair = idx >> 1;
        let mut evals = [folded_eval, folded_eval];
        evals[index_sibling % 2] = sibling_value;
        let path: Vec<[KoalaBear; 8]> = step.opening_proof.iter().copied().collect();
        let folded_out = native_fold_row(index_pair, log_folded_height, beta, evals[0], evals[1]);
        traces.push(LayerTrace2 {
            log_folded_height,
            index_pair,
            index_sibling_mod2: index_sibling % 2,
            siblings_path: path,
            comm,
            evals0: evals[0],
            evals1: evals[1],
            folded_out,
            ro_add,
        });
        idx = index_pair;
        folded_eval = folded_out;
    }
    if !skip_native_final_poly_check() {
        assert_eq!(
            challenge2_to_base(folded_eval),
            challenge2_to_base(proof.opening_proof.final_poly),
            "native verify_query[{query_i}] folded_eval must equal final_poly"
        );
    }
    traces
}

#[cfg(feature = "test-seams")]
thread_local! {
    static SKIP_NATIVE_FINAL_POLY_CHECK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn skip_native_final_poly_check() -> bool {
    #[cfg(feature = "test-seams")]
    {
        SKIP_NATIVE_FINAL_POLY_CHECK.with(|s| s.get())
    }
    #[cfg(not(feature = "test-seams"))]
    {
        false
    }
}

/// Test-only guard that skips the native final-polynomial assert on this thread until dropped.
#[cfg(feature = "test-seams")]
pub struct SkipNativeFinalPolyCheck(bool);
#[cfg(feature = "test-seams")]
impl SkipNativeFinalPolyCheck {
    #[must_use]
    pub fn set() -> Self {
        Self(SKIP_NATIVE_FINAL_POLY_CHECK.with(|s| s.replace(true)))
    }
}
#[cfg(feature = "test-seams")]
impl Drop for SkipNativeFinalPolyCheck {
    fn drop(&mut self) {
        SKIP_NATIVE_FINAL_POLY_CHECK.with(|s| s.set(self.0));
    }
}

pub struct QuotientDomains2 {
    pub chunk_log_n: usize,
    pub chunk_shifts: Vec<Challenge2>,
}
pub fn native_quotient_domains(bundle: &MembershipBundle, log_quotient_degree: usize) -> QuotientDomains2 {
    let degree = 1usize << bundle.proof.degree_bits;
    let quotient_degree = 1usize << log_quotient_degree;
    let trace_domain: TwoAdicMultiplicativeCoset<Val2> =
        TwoAdicMultiplicativeCoset { log_n: log2_strict(degree), shift: Val2::one() };
    let quotient_domain =
        trace_domain.create_disjoint_domain(1 << (bundle.proof.degree_bits + log_quotient_degree));
    let chunks = quotient_domain.split_domains(quotient_degree);
    let chunk_shifts: Vec<Challenge2> = chunks.iter().map(|d| Challenge2::from_base(d.shift)).collect();
    QuotientDomains2 { chunk_log_n: chunks[0].log_n, chunk_shifts }
}
pub fn zp_at_point(p: Challenge2, shift: Challenge2, log_n: usize) -> Challenge2 {
    let u = p * shift.inverse();
    let mut acc = u;
    for _ in 0..log_n {
        acc = acc * acc;
    }
    acc - Challenge2::one()
}
/// Returns the e-th monomial of the inner field's basis, for e below the inner degree.
pub fn ef_monomial(e: usize) -> Challenge2 {
    let mut coeffs = [KoalaBear::zero(); D_INNER];
    coeffs[e] = KoalaBear::one();
    Challenge2::from_base_slice(&coeffs)
}
pub fn native_quotient(bundle: &MembershipBundle, tr: &Transcript2, qd: &QuotientDomains2) -> Challenge2 {
    let zeta = tr.zeta;
    let num_chunks = qd.chunk_shifts.len();
    let zps: Vec<Challenge2> = (0..num_chunks)
        .map(|i| {
            (0..num_chunks)
                .filter(|&j| j != i)
                .map(|j| {
                    let zp_zeta = zp_at_point(zeta, qd.chunk_shifts[j], qd.chunk_log_n);
                    let zp_first = zp_at_point(qd.chunk_shifts[i], qd.chunk_shifts[j], qd.chunk_log_n);
                    zp_zeta * zp_first.inverse()
                })
                .product::<Challenge2>()
        })
        .collect();
    let mut quotient = Challenge2::zero();
    for (ch_i, ch) in bundle.proof.opened_values.quotient_chunks.iter().enumerate() {
        for (e_i, &c) in ch.iter().enumerate() {
            quotient += zps[ch_i] * ef_monomial(e_i) * c;
        }
    }
    quotient
}

pub struct Selectors2 {
    pub is_first_row: Challenge2,
    pub is_last_row: Challenge2,
    pub is_transition: Challenge2,
    pub inv_zeroifier: Challenge2,
}
pub fn native_selectors(degree_bits: usize, zeta: Challenge2) -> Selectors2 {
    let log_n = degree_bits;
    let g = Challenge2::two_adic_generator(log_n);
    let unshifted = zeta;
    let mut z_h = unshifted;
    for _ in 0..log_n {
        z_h = z_h * z_h;
    }
    let z_h = z_h - Challenge2::one();
    Selectors2 {
        is_first_row: z_h / (unshifted - Challenge2::one()),
        is_last_row: z_h / (unshifted - g.inverse()),
        is_transition: unshifted - g.inverse(),
        inv_zeroifier: z_h.inverse(),
    }
}
pub fn native_folded(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(
        RowMajorMatrixView::new_row(&ov.trace_local),
        RowMajorMatrixView::new_row(&ov.trace_next),
    );
    let preprocessed = VerticalPair::new(
        RowMajorMatrixView::new_row(&ov.preprocessed_local),
        RowMajorMatrixView::new_row(&ov.preprocessed_next),
    );
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main, preprocessed,
        public_values: &bundle.pis,
        is_first_row: sels.is_first_row,
        is_last_row: sels.is_last_row,
        is_transition: sels.is_transition,
        alpha,
        accumulator: Challenge2::zero(),
    };
    MembershipAir.eval(&mut folder);
    folder.accumulator
}

/// Evaluates the constraint polynomial folded with alpha at the opening point, natively.
pub fn native_folded_t(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(
        RowMajorMatrixView::new_row(&ov.trace_local),
        RowMajorMatrixView::new_row(&ov.trace_next),
    );
    let preprocessed = VerticalPair::new(
        RowMajorMatrixView::new_row(&ov.preprocessed_local),
        RowMajorMatrixView::new_row(&ov.preprocessed_next),
    );
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main, preprocessed,
        public_values: &bundle.pis,
        is_first_row: sels.is_first_row,
        is_last_row: sels.is_last_row,
        is_transition: sels.is_transition,
        alpha,
        accumulator: Challenge2::zero(),
    };
    TransitionAir.eval(&mut folder);
    folder.accumulator
}
