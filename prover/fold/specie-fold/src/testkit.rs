//! Test-lane helpers for the fold crate: AIR mirrors, chain builders and soundness negatives.
//!
//! Provides local Membership and Transition AIR mirrors, builders for real membership, transition,
//! block and bridge (lock, release, register, aggregate) proofs, and fixtures for aggregate
//! known-answer tests. Many helpers build a deliberately corrupted witness or proof, so tests
//! can assert that the verifier or weld refuses it for the intended reason. Functions ending in
//! `_for_test` inject a violation and are never used on a production path.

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

static BRIDGE_SUBPROFILE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn set_bridge_subprofile(on: bool) {
    BRIDGE_SUBPROFILE.store(on, std::sync::atomic::Ordering::Relaxed);
}

#[inline]
pub(crate) fn bridge_subprofile_enabled() -> bool {
    BRIDGE_SUBPROFILE.load(std::sync::atomic::Ordering::Relaxed)
        || std::env::var_os("SPECIE_BRIDGE_SUBPROFILE").is_some()
}

#[inline]
pub(crate) fn log_bridge_subprofile(name: &str, deg_bits: usize, build_s: f64, prove_s: f64, verify_s: f64) {
    if bridge_subprofile_enabled() {
        eprintln!(
            "[bridge-subprofile] {name:<34} 2^{deg_bits:<2}  build={build_s:7.3}s  prove={prove_s:7.3}s  verify={verify_s:6.3}s  total={:7.3}s",
            build_s + prove_s + verify_s
        );
    }
}


#[rustfmt::skip]
pub const EXTERNAL_CONSTANTS: [[u32; 16]; 8] = [
    [0x7EE56A48,0x11367045,0x12E41941,0x7EBBC12B,0x1970B7D5,0x662B60E8,0x3E4990C6,0x679F91F5,0x350813BB,0x00874AD4,0x28A0081A,0x18FA5872,0x5F25B071,0x5E5D5998,0x5E6FD3E7,0x5B2E2660],
    [0x6F1837BF,0x3FE6182B,0x1EDD7AC5,0x57470D00,0x43D486D5,0x1982C70F,0x0EA53AF9,0x61D6165B,0x51639C00,0x2DEC352C,0x2950E531,0x2D2CB947,0x08256CEF,0x1A0109F6,0x1F51FAF3,0x5CEF1C62],
    [0x3D65E50E,0x33D91626,0x133D5A1E,0x0FF49B0D,0x38900CD1,0x2C22CC3F,0x28852BB2,0x06C65A02,0x7B2CF7BC,0x68016E1A,0x15E16BC0,0x5248149A,0x6DD212A0,0x18D6830A,0x5001BE82,0x64DAC34E],
    [0x5902B287,0x426583A0,0x0C921632,0x3FE028A5,0x245F8E49,0x43BB297E,0x7873DBD9,0x3CC987DF,0x286BB4CE,0x640A8DCD,0x512A8E36,0x03A4CF55,0x481837A2,0x03D6DA84,0x73726AC7,0x760E7FDF],
    [0x43E7DC24,0x259A5D61,0x27E85A3B,0x1B9133FA,0x343E5628,0x485CD4C2,0x16E269F5,0x165B60C6,0x25F683D9,0x124F81F9,0x174331F9,0x77344DC5,0x5A821DBA,0x5FC4177F,0x54153BF5,0x5E3F1194],
    [0x3BDBF191,0x088C84A3,0x68256C9B,0x3C90BBC6,0x6846166A,0x03F4238D,0x463335FB,0x5E3D3551,0x6E59AE6F,0x32D06CC0,0x596293F3,0x6C87EDB2,0x08FC60B5,0x34BCCA80,0x24F007F3,0x62731C6F],
    [0x1E1DB6C6,0x0CA409BB,0x585C1E78,0x56E94EDC,0x16D22734,0x18E11467,0x7B2C3730,0x770075E4,0x35D1B18C,0x22BE3DB5,0x4FB1FBB7,0x477CB3ED,0x7D5311C6,0x5B62AE7D,0x559C5FA8,0x77F15048],
    [0x3211570B,0x490FEF6A,0x77EC311F,0x2247171B,0x4E0AC711,0x2EDF69C9,0x3B5A8850,0x65809421,0x5619B4AA,0x362019A7,0x6BF9D4ED,0x5B413DFF,0x617E181E,0x5E7AB57B,0x33AD7833,0x3466C7CA],
];
#[rustfmt::skip]
pub const INTERNAL_CONSTANTS: [u32; 20] = [
    0x54DFEB5D,0x7D40AFD6,0x722CB316,0x106A4573,0x45A7CCDB,0x44061375,0x154077A5,0x45744FAA,
    0x4EB5E5EE,0x3794E83F,0x47C7093C,0x5694903C,0x69CB6299,0x373DF84C,0x46A0DF58,0x46B8758A,
    0x3241EBCB,0x0B09D233,0x1AF42357,0x1E66CEC2,
];
#[rustfmt::skip]
pub const INTERNAL_DIAG: [u32; 16] = [
    0x7EFFFFFF,0x00000001,0x00000002,0x3F800001,0x00000003,0x00000004,0x3F800000,0x7EFFFFFE,
    0x7EFFFFFD,0x7E810001,0x6F200001,0x7EFFFF82,0x007F0000,0x0FE00000,0x07F00000,0x0000007F,
];

pub const W: usize = 16;
pub const HF: usize = 4;
pub const PR: usize = 20;
pub const N: usize = 8;
pub const PB: usize = 148;

#[inline] pub fn pbeg(k: usize, i: usize) -> usize { k * W + i }
#[inline] pub fn ppart(k: usize) -> usize { 64 + k }
#[inline] pub fn pend(k: usize, i: usize) -> usize { 84 + k * W + i }
#[inline] pub fn pend_out(i: usize) -> usize { pend(HF - 1, i) }

pub fn external_linear_layer<AF: AbstractField>(state: &mut [AF; W]) {
    for c in 0..4 {
        let b = c * 4;
        let (x0, x1, x2, x3) = (state[b].clone(), state[b + 1].clone(), state[b + 2].clone(), state[b + 3].clone());
        let t01 = x0.clone() + x1.clone();
        let t23 = x2.clone() + x3.clone();
        let t0123 = t01.clone() + t23.clone();
        let t01123 = t0123.clone() + x1;
        let t01233 = t0123 + x3;
        state[b + 3] = t01233.clone() + x0.double();
        state[b + 1] = t01123.clone() + x2.double();
        state[b] = t01123 + t01;
        state[b + 2] = t01233 + t23;
    }
    let sums: [AF; 4] = core::array::from_fn(|k| {
        (0..W).step_by(4).map(|j| state[j + k].clone()).fold(AF::zero(), |a, x| a + x)
    });
    for i in 0..W {
        state[i] = state[i].clone() + sums[i % 4].clone();
    }
}

pub fn internal_linear_layer<AF: AbstractField>(state: &mut [AF; W]) {
    let full_sum: AF = state.iter().cloned().fold(AF::zero(), |a, x| a + x);
    for i in 0..W {
        state[i] = full_sum.clone() + state[i].clone() * AF::from_canonical_u32(INTERNAL_DIAG[i]);
    }
}

/// Native Poseidon2 over a width-16 input; returns the trace block and 8 output words.
pub fn perm_native(input: &[KoalaBear; W]) -> ([KoalaBear; PB], [KoalaBear; N]) {
    let mut blk = [KoalaBear::zero(); PB];
    let mut state = *input;
    external_linear_layer(&mut state);
    for k in 0..HF {
        for i in 0..W { state[i] = (state[i] + KoalaBear::from_canonical_u32(EXTERNAL_CONSTANTS[k][i])).cube(); }
        external_linear_layer(&mut state);
        for i in 0..W { blk[pbeg(k, i)] = state[i]; }
    }
    for k in 0..PR {
        let s0 = (state[0] + KoalaBear::from_canonical_u32(INTERNAL_CONSTANTS[k])).cube();
        blk[ppart(k)] = s0;
        state[0] = s0;
        internal_linear_layer(&mut state);
    }
    for k in 0..HF {
        for i in 0..W { state[i] = (state[i] + KoalaBear::from_canonical_u32(EXTERNAL_CONSTANTS[HF + k][i])).cube(); }
        external_linear_layer(&mut state);
        for i in 0..W { blk[pend(k, i)] = state[i]; }
    }
    let mut out = [KoalaBear::zero(); N];
    out.copy_from_slice(&state[..N]);
    (blk, out)
}

pub fn emit_perm<AB, G>(b: &mut AB, mut state: [AB::Expr; W], base: usize, l: &G) -> [AB::Expr; N]
where
    AB: AirBuilder<F = KoalaBear>,
    G: Fn(usize) -> AB::Expr,
{
    external_linear_layer(&mut state);
    for k in 0..HF {
        for i in 0..W { state[i] = (state[i].clone() + AB::Expr::from_canonical_u32(EXTERNAL_CONSTANTS[k][i])).cube(); }
        external_linear_layer(&mut state);
        for i in 0..W { b.assert_eq(state[i].clone(), l(base + pbeg(k, i))); state[i] = l(base + pbeg(k, i)); }
    }
    for k in 0..PR {
        let s0 = (state[0].clone() + AB::Expr::from_canonical_u32(INTERNAL_CONSTANTS[k])).cube();
        b.assert_eq(s0, l(base + ppart(k)));
        state[0] = l(base + ppart(k));
        internal_linear_layer(&mut state);
    }
    for k in 0..HF {
        for i in 0..W { state[i] = (state[i].clone() + AB::Expr::from_canonical_u32(EXTERNAL_CONSTANTS[HF + k][i])).cube(); }
        external_linear_layer(&mut state);
        for i in 0..W { b.assert_eq(state[i].clone(), l(base + pend(k, i))); state[i] = l(base + pend(k, i)); }
    }
    core::array::from_fn(|i| l(base + pend_out(i)))
}

pub const BIT: usize = 0;
pub const NODE: usize = 1;
pub const SIB: usize = 9;
pub const INPUT: usize = 17;
pub const PERM: usize = 33;
pub const WIDTH: usize = PERM + PB;
#[inline] pub fn out(i: usize) -> usize { PERM + pend_out(i) }

pub type Word = [KoalaBear; N];

pub fn order(node: &Word, sib: &Word, bit: bool) -> [KoalaBear; W] {
    let mut s = [KoalaBear::zero(); W];
    let (l, r) = if bit { (sib, node) } else { (node, sib) };
    s[..N].copy_from_slice(l);
    s[N..].copy_from_slice(r);
    s
}

pub fn fill_row(node: &Word, sib: &Word, bit: bool) -> ([KoalaBear; WIDTH], Word) {
    let mut row = [KoalaBear::zero(); WIDTH];
    row[BIT] = KoalaBear::from_bool(bit);
    row[NODE..NODE + N].copy_from_slice(node);
    row[SIB..SIB + N].copy_from_slice(sib);
    let input = order(node, sib, bit);
    row[INPUT..INPUT + W].copy_from_slice(&input);
    let (blk, o) = perm_native(&input);
    row[PERM..PERM + PB].copy_from_slice(&blk);
    (row, o)
}

/// Folds a leaf with its siblings and direction bits up to the Merkle root.
pub fn compute_root(leaf: &Word, sibs: &[Word], bits: &[bool]) -> Word {
    let mut node = *leaf;
    for r in 0..sibs.len() { node = fill_row(&node, &sibs[r], bits[r]).1; }
    node
}

pub fn build_trace(leaf: &Word, sibs: &[Word], bits: &[bool]) -> RowMajorMatrix<KoalaBear> {
    let d = sibs.len();
    assert!(d.is_power_of_two());
    let mut values = Vec::with_capacity(d * WIDTH);
    let mut node = *leaf;
    for r in 0..d {
        let (row, o) = fill_row(&node, &sibs[r], bits[r]);
        values.extend_from_slice(&row);
        node = o;
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub struct MembershipAir;

impl<FF> BaseAir<FF> for MembershipAir {
    fn width(&self) -> usize { WIDTH }
}

impl<AB: AirBuilderWithPublicValues<F = KoalaBear>> Air<AB> for MembershipAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let (local, next) = (main.row_slice(0), main.row_slice(1));
        let local: &[AB::Var] = &local;
        let next: &[AB::Var] = &next;
        let pis = builder.public_values();
        let leaf: Vec<AB::Expr> = (0..N).map(|i| pis[i].into()).collect();
        let root: Vec<AB::Expr> = (0..N).map(|i| pis[N + i].into()).collect();
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let bit = l(BIT);
        let one = AB::Expr::one();

        builder.assert_zero(bit.clone() * (bit.clone() - one.clone()));
        for i in 0..N {
            let node = l(NODE + i);
            let sib = l(SIB + i);
            builder.assert_eq(l(INPUT + i), (one.clone() - bit.clone()) * node.clone() + bit.clone() * sib.clone());
            builder.assert_eq(l(INPUT + N + i), (one.clone() - bit.clone()) * sib + bit.clone() * node);
        }
        let input: [AB::Expr; W] = core::array::from_fn(|i| l(INPUT + i));
        let _ = emit_perm(builder, input, PERM, &l);

        for i in 0..N {
            builder.when_first_row().assert_eq(l(NODE + i), leaf[i].clone());
            builder.when_transition().assert_eq(next[NODE + i].into(), l(out(i)));
            builder.when_last_row().assert_eq(l(out(i)), root[i].clone());
        }
    }
}

pub fn demo_path(depth: usize) -> (Word, Vec<Word>, Vec<bool>) {
    let leaf: Word = core::array::from_fn(|j| KoalaBear::from_canonical_u64((j + 1) as u64));
    let sibs: Vec<Word> = (0..depth)
        .map(|r| core::array::from_fn(|j| KoalaBear::from_canonical_u64((100 + r * 8 + j) as u64)))
        .collect();
    let bits: Vec<bool> = (0..depth).map(|r| (r * 0x9E37 + 1) & 1 == 1).collect();
    (leaf, sibs, bits)
}

pub fn run_membership_proof(depth: usize) {
    assert!(depth.is_power_of_two());
    let (leaf, sibs, bits) = demo_path(depth);
    let root = compute_root(&leaf, &sibs, &bits);

    {
        let input = order(&leaf, &sibs[0], bits[0]);
        let (_, out_native) = perm_native(&input);
        let mut full = input;
        permute16(&mut full);
        assert_eq!(&full[..N], &out_native[..], "perm_native output must equal permute16 (Specie frozen hash)");
    }

    let trace = build_trace(&leaf, &sibs, &bits);
    let degree_bits = trace.height().trailing_zeros();
    assert_eq!(trace.height(), depth, "membership trace height == depth (one row per Merkle level)");

    let perm = SpeciePerm16;
    let hash = MyHash::new(perm);
    let compress = MyCompress::new(perm);
    let val_mmcs = ValMmcs::new(hash, compress);
    let challenge_mmcs = ChallengeMmcs::new(val_mmcs.clone());
    let dft = Dft {};
    let num_queries = 28;
    let fri_config = FriConfig { log_blowup: 2, num_queries, proof_of_work_bits: 8, mmcs: challenge_mmcs };
    let pcs = Pcs::new(dft, val_mmcs, fri_config);
    let config = MyConfig::new(pcs, Challenger::new(perm));

    let mut pis = Vec::with_capacity(2 * N);
    pis.extend_from_slice(&leaf);
    pis.extend_from_slice(&root);

    let air = MembershipAir;

    let mut samples = Vec::new();
    let mut proof_opt = None;
    for _ in 0..5 {
        let mut challenger = Challenger::new(perm);
        let t0 = Instant::now();
        let proof = prove(&config, &air, &mut challenger, trace.clone(), &pis);
        samples.push(t0.elapsed().as_secs_f64());
        proof_opt = Some(proof);
    }
    samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let prove_secs = samples[samples.len() / 2];
    let proof = proof_opt.unwrap();

    let mut challenger = Challenger::new(perm);
    verify(&config, &air, &mut challenger, &proof, &pis)
        .expect("real Specie-structure depth-N membership proof must verify natively");

    println!("specie_membership_air depth={depth}:");
    println!("  trace_height (rows)  = {depth}  (degree_bits = {degree_bits})");
    println!("  trace_width (cols)   = {WIDTH}  (incl. {PB}-col Poseidon2 perm block)");
    println!("  num FRI queries      = {num_queries}");
    println!("  PROVE wall time      = {prove_secs:.3}s");
}

pub fn make_membership_proof(depth: usize) -> MembershipBundle {
    make_membership_proof_with_pow_bits(depth, crate::config::fri_params().2)
}

pub fn make_membership_proof_with_pow_bits(depth: usize, pow_bits: usize) -> MembershipBundle {
    let b = membership_proof_at(depth, pow_bits);
    let mut challenger = Challenger2::new(SpeciePerm16);
    verify(&crate::config::make_config2_with_pow_bits(pow_bits), &MembershipAir, &mut challenger, &b.proof, &b.pis)
        .expect("membership proof must verify natively");
    b
}

#[cfg(feature = "test-seams")]
fn make_membership_proof_unverified(depth: usize) -> MembershipBundle {
    membership_proof_at(depth, crate::config::fri_params().2)
}

fn membership_proof_at(depth: usize, pow_bits: usize) -> MembershipBundle {
    assert!(depth.is_power_of_two());
    let (leaf, sibs, bits) = demo_path(depth);
    let root = compute_root(&leaf, &sibs, &bits);
    let trace = build_trace(&leaf, &sibs, &bits);
    assert_eq!(trace.height(), depth);

    let config = crate::config::make_config2_with_pow_bits(pow_bits);
    let mut pis = Vec::with_capacity(2 * N);
    pis.extend_from_slice(&leaf);
    pis.extend_from_slice(&root);

    let mut challenger = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &MembershipAir, &mut challenger, trace, &pis);
    MembershipBundle { proof, pis, depth }
}
pub fn membership_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    (
        get_log_quotient_degree::<KoalaBear, MembershipAir>(&MembershipAir, 0, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, MembershipAir>(&MembershipAir, 0, bundle.pis.len()),
    )
}
pub fn transition_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    (
        get_log_quotient_degree::<KoalaBear, TransitionAir>(&TransitionAir, 0, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, TransitionAir>(&TransitionAir, 0, bundle.pis.len()),
    )
}

pub struct EFFolder<'a> {
    pub main: VerticalPair<RowMajorMatrixView<'a, Challenge2>, RowMajorMatrixView<'a, Challenge2>>,
    pub public_values: &'a [Challenge2],
    pub is_first_row: Challenge2,
    pub is_last_row: Challenge2,
    pub is_transition: Challenge2,
    pub alpha: Challenge2,
    pub accumulator: Challenge2,
}
impl<'a> AirBuilder for EFFolder<'a> {
    type F = KoalaBear;
    type Expr = Challenge2;
    type Var = Challenge2;
    type M = VerticalPair<RowMajorMatrixView<'a, Challenge2>, RowMajorMatrixView<'a, Challenge2>>;
    fn main(&self) -> Self::M {
        self.main
    }
    fn is_first_row(&self) -> Self::Expr {
        self.is_first_row
    }
    fn is_last_row(&self) -> Self::Expr {
        self.is_last_row
    }
    fn is_transition_window(&self, size: usize) -> Self::Expr {
        assert_eq!(size, 2);
        self.is_transition
    }
    fn assert_zero<I: Into<Self::Expr>>(&mut self, x: I) {
        let x: Challenge2 = x.into();
        self.accumulator = self.accumulator * self.alpha + x;
    }
}
impl<'a> AirBuilderWithPublicValues for EFFolder<'a> {
    type PublicVar = Challenge2;
    fn public_values(&self) -> &[Self::PublicVar] {
        self.public_values
    }
}
#[allow(dead_code)]
pub fn ef_fold_membership(ml: &[Challenge2], mn: &[Challenge2], pubs: &[Challenge2], sels: &Selectors2, alpha: Challenge2) -> Challenge2 {
    let main = VerticalPair::new(
        RowMajorMatrixView::new_row(ml),
        RowMajorMatrixView::new_row(mn),
    );
    let mut folder = EFFolder {
        main,
        public_values: pubs,
        is_first_row: sels.is_first_row,
        is_last_row: sels.is_last_row,
        is_transition: sels.is_transition,
        alpha,
        accumulator: Challenge2::zero(),
    };
    MembershipAir.eval(&mut folder);
    folder.accumulator
}

/// The single witness perturbations a membership-wrap negative test can apply.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WrapCorruption {
    None,
    Commit,
    FriSibling,
    Pow,
    QueryIndex,
    OpenedValue,
    InputOpening,
    UngroundPow,
    AirMismatch,
    TraceRowKernel,
    QuotientRowKernel,
    #[cfg(feature = "test-seams")]
    ForgedFinalPoly,
}

pub const PCS_ALPHA_KERNEL_LEN: usize = D_INNER + 1;

pub fn pcs_alpha_kernel(alpha: Challenge2) -> [KoalaBear; PCS_ALPHA_KERNEL_LEN] {
    const DEG: usize = D_INNER;
    let pw: Vec<Challenge2> = (0..=DEG as u64).map(|k| alpha.exp_u64(k)).collect();
    let mut m: Vec<Vec<KoalaBear>> = (0..DEG)
        .map(|r| {
            let coord = |e: &Challenge2| -> KoalaBear { AbstractExtensionField::<KoalaBear>::as_base_slice(e)[r] };
            let mut row: Vec<KoalaBear> = (0..DEG).map(|c| coord(&pw[c])).collect();
            row.push(-coord(&pw[DEG]));
            row
        })
        .collect();
    for c in 0..DEG {
        let piv = (c..DEG)
            .find(|&r| !m[r][c].is_zero())
            .expect("1, alpha, ..., alpha^(D_INNER-1) must be a basis");
        m.swap(c, piv);
        let inv = m[c][c].inverse();
        for k in c..=DEG {
            m[c][k] *= inv;
        }
        for r in 0..DEG {
            if r != c && !m[r][c].is_zero() {
                let f = m[r][c];
                for k in c..=DEG {
                    let v = m[c][k];
                    m[r][k] -= f * v;
                }
            }
        }
    }
    let d: [KoalaBear; PCS_ALPHA_KERNEL_LEN] =
        core::array::from_fn(|k| if k < DEG { m[k][DEG] } else { KoalaBear::one() });
    let sum: Challenge2 = (0..=DEG).map(|k| pw[k] * Challenge2::from_base(d[k])).sum();
    assert!(sum.is_zero(), "pcs_alpha kernel does not cancel");
    d
}

fn add_kernel_to_query0_row(
    bundle: &mut MembershipBundle,
    batch: usize,
    d: [KoalaBear; PCS_ALPHA_KERNEL_LEN],
) {
    let rows = &mut bundle.proof.opening_proof.query_proofs[0].input_proof[batch].opened_values;
    let cells: usize = rows.iter().map(|r| r.len()).sum();
    assert!(
        cells >= PCS_ALPHA_KERNEL_LEN,
        "a row of {cells} cells has no nonzero pcs_alpha kernel (needs {PCS_ALPHA_KERNEL_LEN})"
    );
    let mut k = 0;
    for row in rows.iter_mut() {
        for v in row.iter_mut() {
            if k < PCS_ALPHA_KERNEL_LEN {
                *v += d[k];
                k += 1;
            }
        }
    }
}

/// Builds, proves and verifies the membership wrap with at most one witness corrupted.
pub fn membership_wrap_attempt(pis: &[KoalaBear], c: WrapCorruption) -> std::thread::Result<Result<bool, String>> {
    use WrapCorruption as W;
    let bundle = if c == W::UngroundPow {
        let natively_accepted = |b: &MembershipBundle| {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let mut ch = Challenger2::new(SpeciePerm16);
                verify(&make_config2(), &MembershipAir, &mut ch, &b.proof, &b.pis).is_ok()
            }))
            .unwrap_or(false)
        };
        (0..16)
            .map(|_| make_membership_proof_with_pow_bits(8, 0))
            .find(|b| !natively_accepted(b))
            .expect("16 zero-bit proofs all satisfied the active grinding bits")
    } else {
        make_membership_proof(8)
    };
    #[cfg(feature = "test-seams")]
    let bundle = if c == W::ForgedFinalPoly {
        let b = {
            let prev = p3_fri::prover::FORGE_FINAL_POLY_DELTA.with(|d| d.replace(1));
            let b = std::panic::catch_unwind(|| make_membership_proof_unverified(8));
            p3_fri::prover::FORGE_FINAL_POLY_DELTA.with(|d| d.set(prev));
            b.unwrap_or_else(|e| std::panic::resume_unwind(e))
        };
        let natively_accepted = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut ch = Challenger2::new(SpeciePerm16);
            verify(&make_config2(), &MembershipAir, &mut ch, &b.proof, &b.pis).is_ok()
        }))
        .unwrap_or(false);
        assert!(!natively_accepted, "the forged final polynomial verifies natively; it forges nothing");
        b
    } else {
        bundle
    };
    let mut bundle = bundle;
    if c == W::TraceRowKernel || c == W::QuotientRowKernel {
        let d = pcs_alpha_kernel(crate::native::native_transcript2(&bundle).pcs_alpha);
        add_kernel_to_query0_row(&mut bundle, if c == W::TraceRowKernel { 0 } else { 2 }, d);
    }
    let f = pis.to_vec();
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        #[cfg(feature = "test-seams")]
        let _skip = (c == W::ForgedFinalPoly).then(crate::native::SkipNativeFinalPolyCheck::set);
        let config = CircuitConfig::standard_recursion_config_kb();
        let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(config);
        let mut pw = PartialWitness::<KoalaBear>::new();
        let (lqd, mut cs) = membership_ai(&bundle);
        if c == W::AirMismatch {
            cs[0] = cs[0].clone() + KoalaBear::one();
        }
        let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded, constraints: &cs };
        let _ = verify_membership_block_proof_with_pi(
            &mut builder, &mut pw, &bundle, &f,
            c == W::Commit, c == W::FriSibling, c == W::Pow, c == W::QueryIndex, c == W::OpenedValue, c == W::InputOpening,
            &ai,
        );
        let data = builder.build::<C>();
        data.prove(pw).map(|p| data.verify(p).is_ok()).map_err(|e| format!("{e:?}"))
    }))
}

/// The transition-specific forgeries a transition-wrap negative test can apply.
#[derive(Clone, Copy)]
pub enum TransitionForge {
    None,
    Pi(usize),
    WrongAir,
}

pub fn transition_wrap_attempt(forge: TransitionForge) -> std::thread::Result<Result<bool, String>> {
    let bundle = make_transition_proof(8);
    let mut f = bundle.pis.clone();
    if let TransitionForge::Pi(i) = forge {
        f[i] += KoalaBear::one();
    }
    let wrong_air = matches!(forge, TransitionForge::WrongAir);
    let forged_pi = matches!(forge, TransitionForge::Pi(_));
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        let config = CircuitConfig::standard_recursion_config_kb();
        let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(config);
        let mut pw = PartialWitness::<KoalaBear>::new();
        if wrong_air {
            let (lqd, cs) = membership_ai(&bundle);
            let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded, constraints: &cs };
            let _ = verify_membership_block_proof_with_pi(
                &mut builder, &mut pw, &bundle, &f,
                false, false, false, false, false, false, &ai,
            );
        } else if forged_pi {
            let _ = verify_transition_block_proof_with_pi(&mut builder, &mut pw, &bundle, &f);
        } else {
            let _ = verify_transition_block_proof(&mut builder, &mut pw, &bundle);
        }
        let data = builder.build::<C>();
        data.prove(pw).map(|p| data.verify(p).is_ok()).map_err(|e| format!("{e:?}"))
    }))
}


pub fn time_native_membership_prove(depth: usize, samples_n: usize) -> (f64, usize, usize) {
    assert!(depth.is_power_of_two());
    let (leaf, sibs, bits) = demo_path(depth);
    let root = compute_root(&leaf, &sibs, &bits);
    let trace = build_trace(&leaf, &sibs, &bits);
    assert_eq!(trace.height(), depth);
    let degree_bits = depth.trailing_zeros() as usize;

    let config = make_config2();
    let mut pis = Vec::with_capacity(2 * N);
    pis.extend_from_slice(&leaf);
    pis.extend_from_slice(&root);

    let mut samples = Vec::with_capacity(samples_n);
    let mut last = None;
    for _ in 0..samples_n {
        let mut challenger = Challenger2::new(SpeciePerm16);
        let t0 = Instant::now();
        let proof = prove(&config, &MembershipAir, &mut challenger, trace.clone(), &pis);
        samples.push(t0.elapsed().as_secs_f64());
        last = Some(proof);
    }
    samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let median = samples[samples.len() / 2];

    let proof = last.unwrap();
    let mut challenger = Challenger2::new(SpeciePerm16);
    verify(&config, &MembershipAir, &mut challenger, &proof, &pis)
        .expect("real depth-N membership proof must verify natively");
    let native_bytes = serde_cbor::to_vec(&proof).expect("native proof serializes").len();

    (median, degree_bits, native_bytes)
}

pub const T_BIT: usize = 0;
pub const T_ONODE: usize = 1;
pub const T_NNODE: usize = 9;
pub const T_SIB: usize = 17;
pub const T_OIN: usize = 25;
pub const T_NIN: usize = 41;
pub const T_OPERM: usize = 57;
pub const T_NPERM: usize = T_OPERM + PB;
pub const T_WIDTH: usize = T_NPERM + PB;
#[inline] pub fn t_o_out(i: usize) -> usize { T_OPERM + pend_out(i) }
#[inline] pub fn t_n_out(i: usize) -> usize { T_NPERM + pend_out(i) }

pub fn t_fill_row(onode: &Word, nnode: &Word, sib: &Word, bit: bool) -> ([KoalaBear; T_WIDTH], Word, Word) {
    let mut row = [KoalaBear::zero(); T_WIDTH];
    row[T_BIT] = KoalaBear::from_bool(bit);
    row[T_ONODE..T_ONODE + N].copy_from_slice(onode);
    row[T_NNODE..T_NNODE + N].copy_from_slice(nnode);
    row[T_SIB..T_SIB + N].copy_from_slice(sib);
    let oin = order(onode, sib, bit);
    let nin = order(nnode, sib, bit);
    row[T_OIN..T_OIN + W].copy_from_slice(&oin);
    row[T_NIN..T_NIN + W].copy_from_slice(&nin);
    let (ob, oo) = perm_native(&oin);
    let (nb, no) = perm_native(&nin);
    row[T_OPERM..T_OPERM + PB].copy_from_slice(&ob);
    row[T_NPERM..T_NPERM + PB].copy_from_slice(&nb);
    (row, oo, no)
}

pub fn t_compute_roots(leaf_o: &Word, leaf_n: &Word, sibs: &[Word], bits: &[bool]) -> (Word, Word) {
    let (mut o, mut n) = (*leaf_o, *leaf_n);
    for r in 0..sibs.len() {
        let (_, oo, no) = t_fill_row(&o, &n, &sibs[r], bits[r]);
        o = oo; n = no;
    }
    (o, n)
}

pub fn t_build_trace(leaf_o: &Word, leaf_n: &Word, sibs: &[Word], bits: &[bool]) -> RowMajorMatrix<KoalaBear> {
    let d = sibs.len();
    assert!(d.is_power_of_two());
    let mut values = Vec::with_capacity(d * T_WIDTH);
    let (mut o, mut n) = (*leaf_o, *leaf_n);
    for r in 0..d {
        let (row, oo, no) = t_fill_row(&o, &n, &sibs[r], bits[r]);
        values.extend_from_slice(&row);
        o = oo; n = no;
    }
    RowMajorMatrix::new(values, T_WIDTH)
}

pub struct TransitionAir;
impl<FF> BaseAir<FF> for TransitionAir {
    fn width(&self) -> usize { T_WIDTH }
}
impl<AB: AirBuilderWithPublicValues<F = KoalaBear>> Air<AB> for TransitionAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let (local, next) = (main.row_slice(0), main.row_slice(1));
        let local: &[AB::Var] = &local;
        let next: &[AB::Var] = &next;
        let pis = builder.public_values();
        let leaf_o: Vec<AB::Expr> = (0..N).map(|i| pis[i].into()).collect();
        let leaf_n: Vec<AB::Expr> = (0..N).map(|i| pis[N + i].into()).collect();
        let old_root: Vec<AB::Expr> = (0..N).map(|i| pis[2 * N + i].into()).collect();
        let new_root: Vec<AB::Expr> = (0..N).map(|i| pis[3 * N + i].into()).collect();
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let bit = l(T_BIT);
        let one = AB::Expr::one();

        builder.assert_zero(bit.clone() * (bit.clone() - one.clone()));
        for i in 0..N {
            let (onode, nnode, sib) = (l(T_ONODE + i), l(T_NNODE + i), l(T_SIB + i));
            builder.assert_eq(l(T_OIN + i), (one.clone() - bit.clone()) * onode.clone() + bit.clone() * sib.clone());
            builder.assert_eq(l(T_OIN + N + i), (one.clone() - bit.clone()) * sib.clone() + bit.clone() * onode);
            builder.assert_eq(l(T_NIN + i), (one.clone() - bit.clone()) * nnode.clone() + bit.clone() * sib.clone());
            builder.assert_eq(l(T_NIN + N + i), (one.clone() - bit.clone()) * sib + bit.clone() * nnode);
        }
        let oin: [AB::Expr; W] = core::array::from_fn(|i| l(T_OIN + i));
        let nin: [AB::Expr; W] = core::array::from_fn(|i| l(T_NIN + i));
        let _ = emit_perm(builder, oin, T_OPERM, &l);
        let _ = emit_perm(builder, nin, T_NPERM, &l);
        for i in 0..N {
            builder.when_first_row().assert_eq(l(T_ONODE + i), leaf_o[i].clone());
            builder.when_first_row().assert_eq(l(T_NNODE + i), leaf_n[i].clone());
            builder.when_transition().assert_eq(next[T_ONODE + i].into(), l(t_o_out(i)));
            builder.when_transition().assert_eq(next[T_NNODE + i].into(), l(t_n_out(i)));
            builder.when_last_row().assert_eq(l(t_o_out(i)), old_root[i].clone());
            builder.when_last_row().assert_eq(l(t_n_out(i)), new_root[i].clone());
        }
    }
}

/// Builds a real transition proof as an AIR-agnostic bundle for the in-circuit verifier.
pub fn make_transition_proof(depth: usize) -> MembershipBundle {
    assert!(depth.is_power_of_two());
    let leaf_o: Word = core::array::from_fn(|j| KoalaBear::from_canonical_u64((j + 1) as u64));
    let leaf_n: Word = core::array::from_fn(|j| KoalaBear::from_canonical_u64((j + 41) as u64));
    let (_, sibs, bits) = demo_path(depth);
    let (old_root, new_root) = t_compute_roots(&leaf_o, &leaf_n, &sibs, &bits);
    let trace = t_build_trace(&leaf_o, &leaf_n, &sibs, &bits);
    let config = make_config2();
    let mut pis = Vec::with_capacity(4 * N);
    pis.extend_from_slice(&leaf_o);
    pis.extend_from_slice(&leaf_n);
    pis.extend_from_slice(&old_root);
    pis.extend_from_slice(&new_root);
    let mut challenger = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &TransitionAir, &mut challenger, trace, &pis);
    let mut challenger = Challenger2::new(SpeciePerm16);
    verify(&config, &TransitionAir, &mut challenger, &proof, &pis).expect("transition proof verifies natively");
    MembershipBundle { proof, pis, depth }
}

pub struct WideAir { w: usize }
impl<FF> BaseAir<FF> for WideAir {
    fn width(&self) -> usize { self.w }
}
impl<AB: AirBuilderWithPublicValues<F = KoalaBear>> Air<AB> for WideAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let c0: AB::Expr = local[0].into();
        let one = AB::Expr::one();
        builder.assert_zero(c0.clone() * (c0 - one));
    }
}
pub fn make_wide_proof(width: usize, depth: usize) -> MembershipBundle {
    assert!(depth.is_power_of_two());
    let mut values = vec![KoalaBear::zero(); depth * width];
    for r in 0..depth { values[r * width] = KoalaBear::from_bool(r & 1 == 1); }
    let trace = RowMajorMatrix::new(values, width);
    let air = WideAir { w: width };
    let config = make_config2();
    let pis: Vec<KoalaBear> = vec![];
    let mut challenger = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut challenger, trace, &pis);
    let mut challenger = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut challenger, &proof, &pis).expect("wide proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn wide_ai(bundle: &MembershipBundle, width: usize) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    let air = WideAir { w: width };
    (
        get_log_quotient_degree::<KoalaBear, WideAir>(&air, 0, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, WideAir>(&air, 0, bundle.pis.len()),
    )
}
pub const MP_STRIDE: usize = W + PB;
pub struct MultiPermAir { k: usize }
impl<FF> BaseAir<FF> for MultiPermAir {
    fn width(&self) -> usize { self.k * MP_STRIDE }
}
impl<AB: AirBuilderWithPublicValues<F = KoalaBear>> Air<AB> for MultiPermAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        for g in 0..self.k {
            let base = g * MP_STRIDE;
            let input: [AB::Expr; W] = core::array::from_fn(|i| l(base + i));
            let _ = emit_perm(builder, input, base + W, &l);
        }
    }
}
pub fn make_multiperm_proof(k: usize, depth: usize) -> MembershipBundle {
    assert!(depth.is_power_of_two());
    let width = k * MP_STRIDE;
    let mut values = vec![KoalaBear::zero(); depth * width];
    for r in 0..depth {
        for g in 0..k {
            let base = r * width + g * MP_STRIDE;
            let input: [KoalaBear; W] =
                core::array::from_fn(|i| KoalaBear::from_canonical_u64((r * 7 + g * 3 + i + 1) as u64));
            for i in 0..W { values[base + i] = input[i]; }
            let (blk, _) = perm_native(&input);
            values[base + W..base + W + PB].copy_from_slice(&blk);
        }
    }
    let trace = RowMajorMatrix::new(values, width);
    let air = MultiPermAir { k };
    let config = make_config2();
    let pis: Vec<KoalaBear> = vec![];
    let mut challenger = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut challenger, trace, &pis);
    let mut challenger = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut challenger, &proof, &pis).expect("multiperm proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn multiperm_ai(bundle: &MembershipBundle, k: usize) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    let air = MultiPermAir { k };
    (
        get_log_quotient_degree::<KoalaBear, MultiPermAir>(&air, 0, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, MultiPermAir>(&air, 0, bundle.pis.len()),
    )
}
pub fn native_folded_mp(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    let k = bundle.proof.opened_values.trace_local.len() / MP_STRIDE;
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
        main, preprocessed, public_values: &bundle.pis,
        is_first_row: sels.is_first_row, is_last_row: sels.is_last_row, is_transition: sels.is_transition,
        alpha, accumulator: Challenge2::zero(),
    };
    MultiPermAir { k }.eval(&mut folder);
    folder.accumulator
}
pub fn native_folded_wide(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    let width = bundle.proof.opened_values.trace_local.len();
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
    WideAir { w: width }.eval(&mut folder);
    folder.accumulator
}

pub struct SelAir {
    pub degree: usize,
}
impl<FF: Field> BaseAir<FF> for SelAir {
    fn width(&self) -> usize {
        2
    }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<FF>> {
        let col: Vec<FF> =
            (0..self.degree).map(|r| if r & 1 == 0 { FF::one() } else { FF::zero() }).collect();
        Some(RowMajorMatrix::new(col, 1))
    }
}
impl<AB: AirBuilderWithPublicValues<F = KoalaBear> + p3_air::PairBuilder> Air<AB> for SelAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let prep = builder.preprocessed();
        let m = main.row_slice(0);
        let p = prep.row_slice(0);
        let a: AB::Expr = m[0].into();
        let b: AB::Expr = m[1].into();
        let sel: AB::Expr = p[0].into();
        let one = AB::Expr::one();
        builder.assert_zero(sel.clone() * (sel.clone() - one));
        builder.assert_zero(sel * (a - b));
    }
}
pub fn make_sel_proof(depth: usize) -> MembershipBundle {
    assert!(depth.is_power_of_two());
    let mut values = vec![KoalaBear::zero(); depth * 2];
    for r in 0..depth {
        let a = KoalaBear::from_canonical_usize(r + 1);
        values[r * 2] = a;
        values[r * 2 + 1] = if r & 1 == 0 { a } else { KoalaBear::from_canonical_usize(r + 9) };
    }
    let trace = RowMajorMatrix::new(values, 2);
    let air = SelAir { degree: depth };
    let config = make_config2();
    let pis: Vec<KoalaBear> = vec![];
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut ch, &proof, &pis).expect("sel proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn sel_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    let air = SelAir { degree: 0 };
    (
        get_log_quotient_degree::<KoalaBear, SelAir>(&air, 1, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, SelAir>(&air, 1, bundle.pis.len()),
    )
}
pub fn native_folded_sel(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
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
        main,
        preprocessed,
        public_values: &bundle.pis,
        is_first_row: sels.is_first_row,
        is_last_row: sels.is_last_row,
        is_transition: sels.is_transition,
        alpha,
        accumulator: Challenge2::zero(),
    };
    SelAir { degree: 0 }.eval(&mut folder);
    folder.accumulator
}

pub const WIDE_SEL_COLS: usize = PCS_ALPHA_KERNEL_LEN + 3;

pub struct WideSelAir {
    pub degree: usize,
}
impl<FF: Field> BaseAir<FF> for WideSelAir {
    fn width(&self) -> usize {
        2
    }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<FF>> {
        let vals: Vec<FF> = (0..self.degree)
            .flat_map(|r| (0..WIDE_SEL_COLS).map(move |k| if (r + k) & 1 == 0 { FF::one() } else { FF::zero() }))
            .collect();
        Some(RowMajorMatrix::new(vals, WIDE_SEL_COLS))
    }
}
impl<AB: AirBuilderWithPublicValues<F = KoalaBear> + p3_air::PairBuilder> Air<AB> for WideSelAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let prep = builder.preprocessed();
        let m = main.row_slice(0);
        let p = prep.row_slice(0);
        let a: AB::Expr = m[0].into();
        let b: AB::Expr = m[1].into();
        for k in 0..WIDE_SEL_COLS {
            let sel: AB::Expr = p[k].into();
            builder.assert_zero(sel.clone() * (sel.clone() - AB::Expr::one()));
            builder.assert_zero(sel * (a.clone() - b.clone()));
        }
    }
}
pub fn make_wide_sel_proof(depth: usize) -> MembershipBundle {
    assert!(depth.is_power_of_two());
    let values: Vec<KoalaBear> =
        (0..depth).flat_map(|r| { let a = KoalaBear::from_canonical_usize(r + 1); [a, a] }).collect();
    let trace = RowMajorMatrix::new(values, 2);
    let air = WideSelAir { degree: depth };
    let config = make_config2();
    let pis: Vec<KoalaBear> = vec![];
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut ch, &proof, &pis).expect("wide-sel proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn wide_sel_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    let air = WideSelAir { degree: 0 };
    (
        get_log_quotient_degree::<KoalaBear, WideSelAir>(&air, WIDE_SEL_COLS, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, WideSelAir>(&air, WIDE_SEL_COLS, bundle.pis.len()),
    )
}
pub fn native_folded_wide_sel(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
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
        main,
        preprocessed,
        public_values: &bundle.pis,
        is_first_row: sels.is_first_row,
        is_last_row: sels.is_last_row,
        is_transition: sels.is_transition,
        alpha,
        accumulator: Challenge2::zero(),
    };
    WideSelAir { degree: 0 }.eval(&mut folder);
    folder.accumulator
}

pub fn wide_sel_wrap_attempt(forge_preprocessed_row: bool) -> std::thread::Result<Result<bool, String>> {
    let mut bundle = make_wide_sel_proof(8);
    if forge_preprocessed_row {
        let d = pcs_alpha_kernel(crate::native::native_transcript2(&bundle).pcs_alpha);
        add_kernel_to_query0_row(&mut bundle, 1, d);
    }
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        let config = CircuitConfig::standard_recursion_config_kb();
        let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(config);
        let mut pw = PartialWitness::<KoalaBear>::new();
        let (lqd, cs) = wide_sel_ai(&bundle);
        let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_wide_sel, constraints: &cs };
        let pis = bundle.pis.clone();
        let _ = verify_membership_block_proof_with_pi(&mut builder, &mut pw, &bundle, &pis, false, false, false, false, false, false, &ai);
        let data = builder.build::<C>();
        data.prove(pw).map(|p| data.verify(p).is_ok()).map_err(|e| format!("{e:?}"))
    }))
}

pub const BLOCK_PERMS: usize = 6;
pub const BLOCK_PREP: usize = 11;
pub const BLOCK_WIDTH: usize = 1098;
pub struct BlockShapeAir {
    pub degree: usize,
}
impl<FF: Field> BaseAir<FF> for BlockShapeAir {
    fn width(&self) -> usize {
        BLOCK_WIDTH
    }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<FF>> {
        let mut vals = Vec::with_capacity(self.degree * BLOCK_PREP);
        for r in 0..self.degree {
            for j in 0..BLOCK_PREP {
                vals.push(if (r + j) & 1 == 0 { FF::one() } else { FF::zero() });
            }
        }
        Some(RowMajorMatrix::new(vals, BLOCK_PREP))
    }
}
impl<AB: AirBuilderWithPublicValues<F = KoalaBear> + p3_air::PairBuilder> Air<AB> for BlockShapeAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        for g in 0..BLOCK_PERMS {
            let base = g * MP_STRIDE;
            let input: [AB::Expr; W] = core::array::from_fn(|i| l(base + i));
            let _ = emit_perm(builder, input, base + W, &l);
        }
        let prep = builder.preprocessed();
        let p = prep.row_slice(0);
        for j in 0..BLOCK_PREP {
            let s: AB::Expr = p[j].into();
            let one = AB::Expr::one();
            builder.assert_zero(s.clone() * (s - one));
        }
    }
}
pub fn make_block_shape_proof(depth: usize) -> MembershipBundle {
    assert!(depth.is_power_of_two());
    let mut values = vec![KoalaBear::zero(); depth * BLOCK_WIDTH];
    for r in 0..depth {
        for g in 0..BLOCK_PERMS {
            let base = r * BLOCK_WIDTH + g * MP_STRIDE;
            let input: [KoalaBear; W] =
                core::array::from_fn(|i| KoalaBear::from_canonical_u64((r * 7 + g * 3 + i + 1) as u64));
            for i in 0..W {
                values[base + i] = input[i];
            }
            let (blk, _) = perm_native(&input);
            values[base + W..base + W + PB].copy_from_slice(&blk);
        }
    }
    let trace = RowMajorMatrix::new(values, BLOCK_WIDTH);
    let air = BlockShapeAir { degree: depth };
    let config = make_config2();
    let pis: Vec<KoalaBear> = vec![];
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut ch, &proof, &pis).expect("block-shape proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn block_shape_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    let air = BlockShapeAir { degree: 0 };
    (
        get_log_quotient_degree::<KoalaBear, BlockShapeAir>(&air, BLOCK_PREP, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, BlockShapeAir>(&air, BLOCK_PREP, bundle.pis.len()),
    )
}
pub fn native_folded_blockshape(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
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
        main,
        preprocessed,
        public_values: &bundle.pis,
        is_first_row: sels.is_first_row,
        is_last_row: sels.is_last_row,
        is_transition: sels.is_transition,
        alpha,
        accumulator: Challenge2::zero(),
    };
    BlockShapeAir { degree: 0 }.eval(&mut folder);
    folder.accumulator
}

pub struct CycTargets {
    pub condition: BoolTarget,
    pub inner: plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO>,
    pub verifier_data_target: plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
    pub common: plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
}

pub fn build_cyclic_ivc_common(
    input_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
) -> (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, CycTargets) {
    use plonky2::hash::hash_types::HashOutTarget;
    type H = Poseidon2KoalaBearHash;
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let one = builder.one();

    let initial_root = builder.add_virtual_hash();
    builder.register_public_inputs(&initial_root.elements);
    let root_in = builder.add_virtual_hash();
    let root_out = builder.hash_n_to_hash_no_pad::<H>(root_in.elements.to_vec());
    builder.register_public_inputs(&root_out.elements);
    let height = builder.add_virtual_public_input();

    let mut common = input_common.clone();
    let verifier_data_target = builder.add_verifier_data_public_inputs();
    common.num_public_inputs = builder.num_public_inputs();

    let condition = builder.add_virtual_bool_target_safe();
    let inner = builder.add_virtual_proof_with_pis(&common);
    let inner_initial: HashOutTarget<NHO> =
        HashOutTarget::try_from(&inner.public_inputs[0..NHO]).unwrap();
    let inner_latest: HashOutTarget<NHO> =
        HashOutTarget::try_from(&inner.public_inputs[NHO..2 * NHO]).unwrap();
    let inner_height = inner.public_inputs[2 * NHO];

    builder.connect_hashes(initial_root, inner_initial);
    for i in 0..NHO {
        let diff = builder.sub(inner_latest.elements[i], initial_root.elements[i]);
        let sel = builder.mul_add(condition.target, diff, initial_root.elements[i]);
        builder.connect(root_in.elements[i], sel);
    }
    let new_height = builder.mul_add(condition.target, inner_height, one);
    builder.connect(height, new_height);

    force_constant_gate(&mut builder);
    builder.conditionally_verify_cyclic_proof_or_dummy::<C>(condition, &inner, &common).unwrap();
    let (data, _success) = builder.try_build_with_options::<C>(true);
    (data, CycTargets { condition, inner, verifier_data_target, common })
}

pub fn build_cyclic_ivc_block(
    input_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    block_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
) -> (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, CycBlockTargets) {
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let one = builder.one();

    let block = builder.add_virtual_proof_with_pis(block_common);
    let block_vd = builder.add_virtual_verifier_data(block_common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&block, &block_vd, block_common);

    let r_latest = builder.add_virtual_hash();
    for i in 0..NHO {
        builder.connect(r_latest.elements[i], block.public_inputs[NHO + i]);
    }
    builder.register_public_inputs(&r_latest.elements);
    let height = builder.add_virtual_public_input();

    let mut common = input_common.clone();
    let verifier_data_target = builder.add_verifier_data_public_inputs();
    common.num_public_inputs = builder.num_public_inputs();

    let condition = builder.add_virtual_bool_target_safe();
    let inner = builder.add_virtual_proof_with_pis(&common);
    let inner_height = inner.public_inputs[NHO];
    let new_height = builder.mul_add(condition.target, inner_height, one);
    builder.connect(height, new_height);

    force_constant_gate(&mut builder);
    builder.conditionally_verify_cyclic_proof_or_dummy::<C>(condition, &inner, &common).unwrap();
    let (data, _success) = builder.try_build_with_options::<C>(true);
    (data, CycBlockTargets { condition, inner, block, block_vd, verifier_data_target, common })
}

/// Builds a chain of n real transition block proofs over one path.
pub fn make_transition_chain(depth: usize, n: usize) -> Vec<MembershipBundle> {
    assert!(depth.is_power_of_two());
    let (_, sibs, bits) = demo_path(depth);
    let config = make_config2();
    let leaf_at = |k: usize| -> Word {
        core::array::from_fn(|j| KoalaBear::from_canonical_u64((j + 1 + k * 40) as u64))
    };
    (0..n)
        .map(|k| {
            let leaf_o = leaf_at(k);
            let leaf_n = leaf_at(k + 1);
            let (old_root, new_root) = t_compute_roots(&leaf_o, &leaf_n, &sibs, &bits);
            let trace = t_build_trace(&leaf_o, &leaf_n, &sibs, &bits);
            let mut pis = Vec::with_capacity(4 * N);
            pis.extend_from_slice(&leaf_o);
            pis.extend_from_slice(&leaf_n);
            pis.extend_from_slice(&old_root);
            pis.extend_from_slice(&new_root);
            let mut ch = Challenger2::new(SpeciePerm16);
            let proof = prove(&config, &TransitionAir, &mut ch, trace, &pis);
            let mut ch = Challenger2::new(SpeciePerm16);
            verify(&config, &TransitionAir, &mut ch, &proof, &pis)
                .expect("chained transition proof must verify natively");
            MembershipBundle { proof, pis, depth }
        })
        .collect()
}

pub fn wrap_transition_block(
    bundle: &MembershipBundle,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_transition_block_proof(&mut bb, &mut bpw, bundle);
    let data = bb.build::<C>();
    let proof = data.prove(bpw).expect("wrapped transition proof must prove");
    data.verify(proof.clone()).expect("wrapped transition proof must verify");
    (data, proof)
}

pub fn build_cyclic_ivc_transition(
    input_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    block_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    old_off: usize,
    new_off: usize,
) -> (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, CycBlockTargets) {
    use plonky2::hash::hash_types::HashOutTarget;
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let one = builder.one();

    let block = builder.add_virtual_proof_with_pis(block_common);
    let block_vd = builder.add_virtual_verifier_data(block_common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&block, &block_vd, block_common);
    let old_root: Vec<Target> = block.public_inputs[old_off..old_off + NHO].to_vec();
    let new_root: Vec<Target> = block.public_inputs[new_off..new_off + NHO].to_vec();

    let initial_root = builder.add_virtual_hash();
    builder.register_public_inputs(&initial_root.elements);
    let r_latest = builder.add_virtual_hash();
    for i in 0..NHO {
        builder.connect(r_latest.elements[i], new_root[i]);
    }
    builder.register_public_inputs(&r_latest.elements);
    let height = builder.add_virtual_public_input();

    let mut common = input_common.clone();
    let verifier_data_target = builder.add_verifier_data_public_inputs();
    common.num_public_inputs = builder.num_public_inputs();

    let condition = builder.add_virtual_bool_target_safe();
    let inner = builder.add_virtual_proof_with_pis(&common);
    let inner_initial: HashOutTarget<NHO> =
        HashOutTarget::try_from(&inner.public_inputs[0..NHO]).unwrap();
    let inner_latest: HashOutTarget<NHO> =
        HashOutTarget::try_from(&inner.public_inputs[NHO..2 * NHO]).unwrap();
    let inner_height = inner.public_inputs[2 * NHO];

    builder.connect_hashes(initial_root, inner_initial);
    for i in 0..NHO {
        let diff = builder.sub(inner_latest.elements[i], initial_root.elements[i]);
        let r_in = builder.mul_add(condition.target, diff, initial_root.elements[i]);
        let delta = builder.sub(r_in, old_root[i]);
        builder.assert_zero(delta);
    }
    let new_height = builder.mul_add(condition.target, inner_height, one);
    builder.connect(height, new_height);

    force_constant_gate(&mut builder);
    builder.conditionally_verify_cyclic_proof_or_dummy::<C>(condition, &inner, &common).unwrap();
    let (data, _success) = builder.try_build_with_options::<C>(true);
    (data, CycBlockTargets { condition, inner, block, block_vd, verifier_data_target, common })
}

pub fn make_transition_chain_seeded(depth: usize, n: usize, seed: u64) -> Vec<MembershipBundle> {
    assert!(depth.is_power_of_two());
    let (_, sibs, bits) = demo_path(depth);
    let config = make_config2();
    let leaf_at = |k: usize| -> Word {
        core::array::from_fn(|j| KoalaBear::from_canonical_u64((j as u64) + 1 + (k as u64) * 40 + seed * 7919))
    };
    (0..n)
        .map(|k| {
            let leaf_o = leaf_at(k);
            let leaf_n = leaf_at(k + 1);
            let (old_root, new_root) = t_compute_roots(&leaf_o, &leaf_n, &sibs, &bits);
            let trace = t_build_trace(&leaf_o, &leaf_n, &sibs, &bits);
            let mut pis = Vec::with_capacity(4 * N);
            pis.extend_from_slice(&leaf_o);
            pis.extend_from_slice(&leaf_n);
            pis.extend_from_slice(&old_root);
            pis.extend_from_slice(&new_root);
            let mut ch = Challenger2::new(SpeciePerm16);
            let proof = prove(&config, &TransitionAir, &mut ch, trace, &pis);
            let mut ch = Challenger2::new(SpeciePerm16);
            verify(&config, &TransitionAir, &mut ch, &proof, &pis).expect("seeded transition proof verifies");
            MembershipBundle { proof, pis, depth }
        })
        .collect()
}

pub fn build_cyclic_ivc_transition2(
    input_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    block_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    old_off: usize,
    new_off: usize,
) -> (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, CycBlock2Targets) {
    use plonky2::hash::hash_types::HashOutTarget;
    let mut builder = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let one = builder.one();

    let block_a = builder.add_virtual_proof_with_pis(block_common);
    let block_a_vd = builder.add_virtual_verifier_data(block_common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&block_a, &block_a_vd, block_common);
    let old_a: Vec<Target> = block_a.public_inputs[old_off..old_off + NHO].to_vec();
    let new_a: Vec<Target> = block_a.public_inputs[new_off..new_off + NHO].to_vec();

    let block_b = builder.add_virtual_proof_with_pis(block_common);
    let block_b_vd = builder.add_virtual_verifier_data(block_common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&block_b, &block_b_vd, block_common);
    let old_b: Vec<Target> = block_b.public_inputs[old_off..old_off + NHO].to_vec();
    let new_b: Vec<Target> = block_b.public_inputs[new_off..new_off + NHO].to_vec();

    let initial_a = builder.add_virtual_hash();
    builder.register_public_inputs(&initial_a.elements);
    let latest_a = builder.add_virtual_hash();
    for i in 0..NHO { builder.connect(latest_a.elements[i], new_a[i]); }
    builder.register_public_inputs(&latest_a.elements);
    let initial_b = builder.add_virtual_hash();
    builder.register_public_inputs(&initial_b.elements);
    let latest_b = builder.add_virtual_hash();
    for i in 0..NHO { builder.connect(latest_b.elements[i], new_b[i]); }
    builder.register_public_inputs(&latest_b.elements);
    let height = builder.add_virtual_public_input();

    let mut common = input_common.clone();
    let verifier_data_target = builder.add_verifier_data_public_inputs();
    common.num_public_inputs = builder.num_public_inputs();

    let condition = builder.add_virtual_bool_target_safe();
    let inner = builder.add_virtual_proof_with_pis(&common);
    let inner_initial_a: HashOutTarget<NHO> = HashOutTarget::try_from(&inner.public_inputs[0..NHO]).unwrap();
    let inner_latest_a: HashOutTarget<NHO> = HashOutTarget::try_from(&inner.public_inputs[NHO..2 * NHO]).unwrap();
    let inner_initial_b: HashOutTarget<NHO> = HashOutTarget::try_from(&inner.public_inputs[2 * NHO..3 * NHO]).unwrap();
    let inner_latest_b: HashOutTarget<NHO> = HashOutTarget::try_from(&inner.public_inputs[3 * NHO..4 * NHO]).unwrap();
    let inner_height = inner.public_inputs[4 * NHO];

    builder.connect_hashes(initial_a, inner_initial_a);
    builder.connect_hashes(initial_b, inner_initial_b);
    for i in 0..NHO {
        let diff_a = builder.sub(inner_latest_a.elements[i], initial_a.elements[i]);
        let in_a = builder.mul_add(condition.target, diff_a, initial_a.elements[i]);
        let d_a = builder.sub(in_a, old_a[i]);
        builder.assert_zero(d_a);
        let diff_b = builder.sub(inner_latest_b.elements[i], initial_b.elements[i]);
        let in_b = builder.mul_add(condition.target, diff_b, initial_b.elements[i]);
        let d_b = builder.sub(in_b, old_b[i]);
        builder.assert_zero(d_b);
    }
    let new_height = builder.mul_add(condition.target, inner_height, one);
    builder.connect(height, new_height);

    force_constant_gate(&mut builder);
    builder.conditionally_verify_cyclic_proof_or_dummy::<C>(condition, &inner, &common).unwrap();
    let (data, _success) = builder.try_build_with_options::<C>(true);
    (data, CycBlock2Targets { condition, inner, block_a, block_a_vd, block_b, block_b_vd, verifier_data_target, common })
}
pub fn make_real_block_chain24(n: usize) -> (Vec<MembershipBundle>, Vec<KoalaBear>, Vec<KoalaBear>) {
    make_real_block_chain24_with(n, None)
}
pub fn make_real_block_chain24_with(n: usize, forged_parent_from: Option<usize>) -> (Vec<MembershipBundle>, Vec<KoalaBear>, Vec<KoalaBear>) {
    use specie_prover::air::block_tx24::{self as pb24, Op as O24, Seg as S24};
    use specie_prover::hash::commitment_of_12;
    use specie_prover::indexed_tree_w24::BlockStateTree as ST24;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let c = C24::frozen();
    let w = |k: u64| -> [KoalaBear; 12] { core::array::from_fn(|j| KoalaBear::from_canonical_u64(k * 12 + j as u64 + 1)) };
    let mut tree = ST24::new(c.clone(), 30);
    let mut cur = (1_000u64, w(7), w(8));
    tree.insert(commitment_of_12(&c, cur.0, &cur.1, &cur.2));
    let genesis = tree.root().to_vec();
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let config = make_config2();
    let mut bundles = Vec::with_capacity(n);
    let mut tip = genesis.clone();
    let mut parent = (BASE_FEE_GENESIS, 0u64, 0u64);
    for k in 0..n as u64 {
        let height = k + 1;
        let built_against = if forged_parent_from.map_or(false, |f| k as usize >= f) { (BASE_FEE_GENESIS, 0, 0) } else { parent };
        let bf = specie_prover::state_machine::base_fee_next(built_against.0, built_against.1, built_against.2);
        assert_eq!(bf, BASE_FEE_GENESIS, "fixture invariant: a 1-tx block's rule baseFee stays at BASE_FEE_GENESIS");
        let em = specie_prover::state_machine::emission(height);
        let out_amt = cur.0 - rfee;
        let (cb_o, cb_s) = (w(100 + k), specie_prover::hash::coinbase_salt_12(&c, height, 0));
        let (out_o, out_s) = (w(300 + k), w(400 + k));
        let segs = vec![
            S24 { op: O24::CoinbaseInsert, amount: em, owner: cb_o, salt: cb_s },
            S24 { op: O24::InputDelete, amount: cur.0, owner: cur.1, salt: cur.2 },
            S24 { op: O24::OutputInsert, amount: out_amt, owner: out_o, salt: out_s },
        ];
        let prev_par = pb24::set_trace_parent_triple(built_against.0, built_against.1, built_against.2);
        let (trace, r_old, r_new) = pb24::build_trace_on_height(&c, 30, em, &segs, &tree, height);
        assert_eq!(r_old.to_vec(), tree.root().to_vec(), "block_tx24 {k} R == live chain root");
        let depth = trace.height();
        let air = specie_prover::air::block_tx24::BlockAir {
            c: c.clone(), depth: 30, segs: 3,
            ops: vec![O24::CoinbaseInsert, O24::InputDelete, O24::OutputInsert], economics: true, derive_emission: true, height,
        };
        let pis = pb24::public_inputs_expiry(&c, &r_old, &r_new, em, &segs, &[], height);
        pb24::set_trace_parent_triple(prev_par.0, prev_par.1, prev_par.2);
        parent = pb24::parent_triple_after(&pis, bf);
        let mut ch = Challenger2::new(SpeciePerm16);
        let proof = prove(&config, &air, &mut ch, trace, &pis);
        let mut chv = Challenger2::new(SpeciePerm16);
        verify(&config, &air, &mut chv, &proof, &pis).expect("chained block_tx24 verifies natively");
        for seg in &segs {
            pb24::apply_seg_to_state(&c, &mut tree, seg, true);
        }
        assert_eq!(tree.root().to_vec(), r_new.to_vec(), "applied root == proven R'");
        tree.commit_block();
        tip = r_new.to_vec();
        cur = (out_amt, out_o, out_s);
        bundles.push(MembershipBundle { proof, pis, depth });
    }
    (bundles, genesis, tip)
}
pub fn make_one_block24_at_base_fee(base_fee: u64) -> Option<(MembershipBundle, Vec<KoalaBear>, Vec<KoalaBear>)> {
    use specie_prover::air::block_tx24::{self as pb24, Op as O24, Seg as S24, PI_HEIGHT};
    use specie_prover::hash::commitment_of_12;
    use specie_prover::indexed_tree_w24::BlockStateTree as ST24;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    use specie_prover::state_machine::{emission, realized_fee, vsize};
    let c = C24::frozen();
    let w = |k: u64| -> [KoalaBear; 12] { core::array::from_fn(|j| KoalaBear::from_canonical_u64(k * 12 + j as u64 + 1)) };
    let mut tree = ST24::new(c.clone(), 30);
    let cur = (1_000u64, w(7), w(8));
    tree.insert(commitment_of_12(&c, cur.0, &cur.1, &cur.2));
    let genesis = tree.root().to_vec();
    let height = 1u64;
    let em = emission(height);
    let rfee = realized_fee(base_fee, vsize(1, 1, 1));
    let (cb_o, cb_s) = (w(100), specie_prover::hash::coinbase_salt_12(&c, height, 0));
    let (out_o, out_s) = (w(300), w(400));
    let segs = vec![
        S24 { op: O24::CoinbaseInsert, amount: em, owner: cb_o, salt: cb_s },
        S24 { op: O24::InputDelete, amount: cur.0, owner: cur.1, salt: cur.2 },
        S24 { op: O24::OutputInsert, amount: cur.0 - rfee, owner: out_o, salt: out_s },
    ];
    let prev = pb24::set_trace_base_fee(base_fee);
    let (trace, r_old, r_new) = pb24::build_trace_on_height(&c, 30, em, &segs, &tree, height);
    let depth = trace.height();
    let air = pb24::BlockAir { c: c.clone(), depth: 30, segs: 3, ops: vec![O24::CoinbaseInsert, O24::InputDelete, O24::OutputInsert], economics: true, derive_emission: true, height };
    let mut pis = pb24::public_inputs_fee(&c, &r_old, &r_new, em, base_fee, &segs);
    pis[PI_HEIGHT] = specie_prover::poseidon2::F::new((height & 0xFFFF) as u32);
    pis[PI_HEIGHT + 1] = specie_prover::poseidon2::F::new(((height >> 16) & 0xFFFF) as u32);
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    pb24::set_trace_base_fee(prev);
    let mut chv = Challenger2::new(SpeciePerm16);
    if verify(&config, &air, &mut chv, &proof, &pis).is_err() {
        return None;
    }
    for seg in &segs { pb24::apply_seg_to_state(&c, &mut tree, seg, true); }
    let tip = r_new.to_vec();
    Some((MembershipBundle { proof, pis, depth }, genesis, tip))
}

pub fn nonmem24_air() -> specie_prover::air::nonmem_order24::NonmemOrder24Air {
    specie_prover::air::nonmem_order24::NonmemOrder24Air {
        c: specie_prover::poseidon2_w24::Consts24::frozen(),
    }
}
pub fn native_folded_nonmem24(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(RowMajorMatrixView::new_row(&ov.trace_local), RowMajorMatrixView::new_row(&ov.trace_next));
    let preprocessed = VerticalPair::new(RowMajorMatrixView::new_row(&ov.preprocessed_local), RowMajorMatrixView::new_row(&ov.preprocessed_next));
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main, preprocessed, public_values: &bundle.pis,
        is_first_row: sels.is_first_row, is_last_row: sels.is_last_row, is_transition: sels.is_transition,
        alpha, accumulator: Challenge2::zero(),
    };
    nonmem24_air().eval(&mut folder);
    folder.accumulator
}
pub fn real_nonmem24_ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
    use specie_prover::air::nonmem_order24::NonmemOrder24Air as NO;
    let air = nonmem24_air();
    (
        get_log_quotient_degree::<KoalaBear, NO>(&air, 0, bundle.pis.len()),
        get_symbolic_constraints::<KoalaBear, NO>(&air, 0, bundle.pis.len()),
    )
}
pub fn wrap_real_nonmem24(
    bundle: &MembershipBundle,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (lqd, cs) = real_nonmem24_ai(bundle);
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_nonmem24, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let tb = Instant::now();
    let data = bb.build::<C>();
    let build_s = tb.elapsed().as_secs_f64();
    let tp = Instant::now();
    let proof = data.prove(bpw).expect("real nonmem-order wrap must prove");
    let prove_s = tp.elapsed().as_secs_f64();
    let tv = Instant::now();
    data.verify(proof.clone()).expect("real nonmem-order wrap must verify");
    let verify_s = tv.elapsed().as_secs_f64();
    log_bridge_subprofile("wrap_real_nonmem24", data.common.degree_bits(), build_s, prove_s, verify_s);
    (data, proof)
}
pub fn make_real_nonmem_proof24(low_v: &[KoalaBear; 12], key: &[KoalaBear; 12], low_next: &[KoalaBear; 12], idx: u32) -> MembershipBundle {
    use specie_prover::air::nonmem_order24 as no;
    use specie_prover::nullifier_w24::leaf_hash_12;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let leaf_old = leaf_hash_12(&c, low_v, low_next, idx);
    let pis = no::public_inputs(&leaf_old, low_v, key, low_next, idx);
    let trace = no::build_trace(&c, low_v, key, low_next, idx, 2);
    let depth = trace.height();
    let config = make_config2();
    let air = nonmem24_air();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut chv, &proof, &pis).expect("nonmem-order proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn make_real_bridge_op_fold_proof24(bd_in: &[KoalaBear; 12], op_type: u32, tx_index: u32, pair: &[KoalaBear; 12], slot: u32) -> MembershipBundle {
    use specie_prover::air::bridge_op_fold24 as bof;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let pis = bof::public_inputs(&c, bd_in, op_type, tx_index, pair, slot);
    let trace = bof::build_trace(&c, bd_in, op_type, tx_index, pair, slot, 2);
    let depth = trace.height();
    let config = make_config2();
    let air = bof::BridgeOpFold24Air { c: c.clone() };
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut chv, &proof, &pis).expect("bridge-op-fold proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn make_real_nullifier_leaf_proof24(chain_id: &[KoalaBear; 12], nf: &[KoalaBear; 12], next_value: &[KoalaBear; 12], next_index: u32) -> MembershipBundle {
    use specie_prover::air::nullifier_leaf24 as nl;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let pis = nl::public_inputs(&c, chain_id, nf, next_value, next_index);
    let trace = nl::build_trace(&c, chain_id, nf, next_value, next_index, 2);
    let depth = trace.height();
    let config = make_config2();
    let air = nl::NullifierLeaf24Air { c: c.clone() };
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut chv, &proof, &pis).expect("nullifier-leaf proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn make_real_chain_id_fold_proof24(param_words: &[[KoalaBear; 12]; 5]) -> MembershipBundle {
    use specie_prover::air::chain_id_fold24 as cf;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let pis = cf::public_inputs(&c, param_words);
    let trace = cf::build_trace(&c, param_words, 2);
    let depth = trace.height();
    let config = make_config2();
    let air = cf::ChainIdFold24Air { c: c.clone() };
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut chv, &proof, &pis).expect("chain_id-fold proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn make_real_nullifier_leaf_hash_proof24(v: &[KoalaBear; 12], next_value: &[KoalaBear; 12], next_index: u32) -> MembershipBundle {
    use specie_prover::air::nullifier_leaf_hash24 as nlh;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let pis = nlh::public_inputs(&c, v, next_value, next_index);
    let trace = nlh::build_trace(&c, v, next_value, next_index, 2);
    let depth = trace.height();
    let config = make_config2();
    let air = nlh::NullifierLeafHash24Air { c: c.clone() };
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut chv, &proof, &pis).expect("nullifier-leaf-hash proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn make_real_lock_pair_proof24(a_lock: u64, mint: &[KoalaBear; 12]) -> MembershipBundle {
    use specie_prover::air::bridge_lock_pair24 as blp;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let pis = blp::public_inputs(&c, a_lock, mint);
    let trace = blp::build_trace(&c, a_lock, mint, 2);
    let depth = trace.height();
    let config = make_config2();
    let air = blp::BridgeLockPair24Air { c: c.clone() };
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut chv, &proof, &pis).expect("lock-pair proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn make_real_mintcommit_proof24(chain_id: &[KoalaBear; 12], mint_selector: u32, dest: &[KoalaBear; 12], nonce: &[KoalaBear; 12]) -> MembershipBundle {
    use specie_prover::air::mint_commitment24 as mc;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let pis = mc::public_inputs(&c, chain_id, mint_selector, dest, nonce);
    let trace = mc::build_trace(&c, chain_id, mint_selector, dest, nonce, 2);
    let depth = trace.height();
    let config = make_config2();
    let air = mc::MintCommitment24Air { c: c.clone() };
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut chv, &proof, &pis).expect("mint-commitment proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn make_real_bridge_release_coin_proof24(net: u64, dest: &[KoalaBear; 12], nf: &[KoalaBear; 12]) -> MembershipBundle {
    use specie_prover::air::bridge_release_coin24 as bc;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let (trace, coin) = bc::build_trace(&c, net, dest, nf, 2);
    let pis = bc::public_inputs(net, dest, nf, &coin);
    let depth = trace.height();
    let config = make_config2();
    let air = bc::BridgeReleaseCoin24Air { c: c.clone() };
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut chv, &proof, &pis).expect("release-coin proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn make_real_bridge_pair_proof24(a: &[KoalaBear; 12], b: &[KoalaBear; 12]) -> MembershipBundle {
    use specie_prover::air::bridge_pair24 as bp;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let pis = bp::public_inputs(&c, a, b);
    let trace = bp::build_trace(&c, a, b, 2);
    let depth = trace.height();
    let config = make_config2();
    let air = bp::BridgePair24Air { c: c.clone() };
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut chv, &proof, &pis).expect("bridge-pair proof verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn make_real_nullifier_splice_proof24() -> (MembershipBundle, [KoalaBear; 12], [KoalaBear; 12], u32, [KoalaBear; 12]) {
    use specie_prover::air::registry_transition24 as rt;
    use specie_prover::nullifier_w24::{leaf_hash, nf_key, Leaf, Nullifier, DEPTH};
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let mut q = Nullifier::seeded();
    let cid: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(0xC0DE + i as u32));
    let a: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(1000 + i as u32));
    let b: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(5000 + i as u32));
    q.insert(&c, &cid, &a).unwrap();
    q.insert(&c, &cid, &b).unwrap();
    let fresh: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(3000 + i as u32));
    let v = nf_key(&c, &cid, &fresh);
    let low_idx = q.low_leaf(&v);
    let low = q.leaves[&low_idx].clone();
    let leaf_old = leaf_hash(&c, &low);
    let path = q.path(&c, low_idx);
    let bits: Vec<bool> = (0..DEPTH).map(|l| (low_idx >> l) & 1 == 1).collect();
    let spliced = Leaf { v: low.v, next_index: q.h, next_value: v };
    let leaf_new = leaf_hash(&c, &spliced);
    let (o, nn) = rt::roots(&c, &leaf_old, &leaf_new, &path, &bits);
    assert_eq!(o, q.root(&c), "splice old fold == Q root");
    let pis = rt::public_inputs(&leaf_old, &leaf_new, &o, &nn, &bits);
    let trace = rt::build_trace(&c, &leaf_old, &leaf_new, &path, &bits);
    let depth = trace.height();
    let config = make_config2();
    let air = registry24_air();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut chv, &proof, &pis).expect("nullifier splice verifies natively");
    (MembershipBundle { proof, pis, depth }, low.v, low.next_value, low.next_index as u32, v)
}

macro_rules! wrap_lane {
    ($air_ty:path, $air_ctor:expr, $folded:ident, $ai:ident, $wrap:ident) => {
        pub fn $folded(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
            let ov = &bundle.proof.opened_values;
            let main = VerticalPair::new(RowMajorMatrixView::new_row(&ov.trace_local), RowMajorMatrixView::new_row(&ov.trace_next));
            let preprocessed = VerticalPair::new(RowMajorMatrixView::new_row(&ov.preprocessed_local), RowMajorMatrixView::new_row(&ov.preprocessed_next));
            let mut folder = VerifierConstraintFolder::<MyConfig2> {
                main, preprocessed, public_values: &bundle.pis,
                is_first_row: sels.is_first_row, is_last_row: sels.is_last_row, is_transition: sels.is_transition,
                alpha, accumulator: Challenge2::zero(),
            };
            let air = $air_ctor; air.eval(&mut folder); folder.accumulator
        }
        pub fn $ai(bundle: &MembershipBundle) -> (usize, Vec<SymbolicExpression<KoalaBear>>) {
            let air = $air_ctor;
            (get_log_quotient_degree::<KoalaBear, $air_ty>(&air, 0, bundle.pis.len()),
             get_symbolic_constraints::<KoalaBear, $air_ty>(&air, 0, bundle.pis.len()))
        }
        pub fn $wrap(bundle: &MembershipBundle) -> (
            plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
            plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
        ) {
            let (lqd, cs) = $ai(bundle);
            let ai = AirInputs { log_quotient_degree: lqd, folded_fn: $folded, constraints: &cs };
            let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
            let mut bpw = PartialWitness::<KoalaBear>::new();
            let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, bundle, &bundle.pis, false, false, false, false, false, false, &ai);
            let tb = Instant::now();
            let data = bb.build::<C>();
            let build_s = tb.elapsed().as_secs_f64();
            let tp = Instant::now();
            let proof = data.prove(bpw).expect("wrap must prove");
            let prove_s = tp.elapsed().as_secs_f64();
            let tv = Instant::now();
            data.verify(proof.clone()).expect("wrap must verify");
            let verify_s = tv.elapsed().as_secs_f64();
            log_bridge_subprofile(stringify!($wrap), data.common.degree_bits(), build_s, prove_s, verify_s);
            (data, proof)
        }
    };
}
wrap_lane!(specie_prover::air::balance_weld24::BalanceWeld24Air, specie_prover::air::balance_weld24::BalanceWeld24Air, native_folded_balance24, real_balance24_ai, wrap_real_balance24);
wrap_lane!(specie_prover::air::mono_advance24::MonoAdvance24Air, specie_prover::air::mono_advance24::MonoAdvance24Air, native_folded_mono24, real_mono24_ai, wrap_real_mono24);
wrap_lane!(specie_prover::air::registry_leaf24::RegistryLeaf24Air, specie_prover::air::registry_leaf24::RegistryLeaf24Air { c: specie_prover::poseidon2_w24::Consts24::frozen() }, native_folded_regleaf24, real_regleaf24_ai, wrap_real_regleaf24);
wrap_lane!(specie_prover::air::bridge_op_fold24::BridgeOpFold24Air, specie_prover::air::bridge_op_fold24::BridgeOpFold24Air { c: specie_prover::poseidon2_w24::Consts24::frozen() }, native_folded_bof24, real_bof24_ai, wrap_real_bof24);
wrap_lane!(specie_prover::air::bridge_lock_pair24::BridgeLockPair24Air, specie_prover::air::bridge_lock_pair24::BridgeLockPair24Air { c: specie_prover::poseidon2_w24::Consts24::frozen() }, native_folded_lockpair24, real_lockpair24_ai, wrap_real_lockpair24);
wrap_lane!(specie_prover::air::mint_commitment24::MintCommitment24Air, specie_prover::air::mint_commitment24::MintCommitment24Air { c: specie_prover::poseidon2_w24::Consts24::frozen() }, native_folded_mintcommit24, real_mintcommit24_ai, wrap_real_mintcommit24);
wrap_lane!(specie_prover::air::bridge_pair24::BridgePair24Air, specie_prover::air::bridge_pair24::BridgePair24Air { c: specie_prover::poseidon2_w24::Consts24::frozen() }, native_folded_pair24, real_pair24_ai, wrap_real_pair24);
wrap_lane!(specie_prover::air::nullifier_leaf24::NullifierLeaf24Air, specie_prover::air::nullifier_leaf24::NullifierLeaf24Air { c: specie_prover::poseidon2_w24::Consts24::frozen() }, native_folded_nleaf24, real_nleaf24_ai, wrap_real_nleaf24);
wrap_lane!(specie_prover::air::nullifier_leaf_hash24::NullifierLeafHash24Air, specie_prover::air::nullifier_leaf_hash24::NullifierLeafHash24Air { c: specie_prover::poseidon2_w24::Consts24::frozen() }, native_folded_nlh24, real_nlh24_ai, wrap_real_nlh24);
wrap_lane!(specie_prover::air::chain_id_fold24::ChainIdFold24Air, specie_prover::air::chain_id_fold24::ChainIdFold24Air { c: specie_prover::poseidon2_w24::Consts24::frozen() }, native_folded_cidfold24, real_cidfold24_ai, wrap_real_cidfold24);
wrap_lane!(specie_prover::air::bridge_release_coin24::BridgeReleaseCoin24Air, specie_prover::air::bridge_release_coin24::BridgeReleaseCoin24Air { c: specie_prover::poseidon2_w24::Consts24::frozen() }, native_folded_coin24, real_coin24_ai, wrap_real_coin24);

pub fn make_real_balance_proof24(bal_old: u64, bal_new: u64, amount: u64, is_debit: bool) -> MembershipBundle {
    use specie_prover::air::balance_weld24 as bw;
    let pis = bw::public_inputs(bal_old, bal_new, amount, is_debit);
    let trace = bw::build_trace(bal_old, bal_new, amount, is_debit, 2);
    let depth = trace.height();
    let air = bw::BalanceWeld24Air;
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&make_config2(), &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&make_config2(), &air, &mut chv, &proof, &pis).expect("balance weld verifies natively");
    MembershipBundle { proof, pis, depth }
}
pub fn make_real_regleaf_proof24(e: &specie_prover::registry_w24::Entry) -> MembershipBundle {
    use specie_prover::air::registry_leaf24 as rl;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let pis = rl::public_inputs(&c, &e.chain_id, &e.anchor_state, e.mono, e.balance, &e.next_value, e.next_index as u32);
    let trace = rl::build_trace(&c, &e.chain_id, &e.anchor_state, e.mono, e.balance, &e.next_value, e.next_index as u32, 2);
    let depth = trace.height();
    let air = rl::RegistryLeaf24Air { c: c.clone() };
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&make_config2(), &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&make_config2(), &air, &mut chv, &proof, &pis).expect("registry leaf decode verifies natively");
    MembershipBundle { proof, pis, depth }
}

pub fn verify_pinned_component(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    name: &'static str,
    dat: &plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
) -> plonky2::plonk::proof::ProofWithPublicInputsTarget<D, NHO> {
    let span0 = b.num_copy_constraints();
    let p = b.add_virtual_proof_with_pis(&dat.common);
    let vd = b.constant_verifier_data::<C>(&dat.verifier_only);
    b.verify_proof::<C>(&p, &vd, &dat.common);
    track_component(b, name, &p.public_inputs, span0);
    p
}

struct TrackedComponent { builder: usize, name: &'static str, pis: Vec<Target>, span: (usize, usize) }
thread_local! { static TRACKED_COMPONENTS: core::cell::RefCell<Vec<TrackedComponent>> = const { core::cell::RefCell::new(Vec::new()) }; }
fn builder_id(b: &CircuitBuilder<KoalaBear, D, NHO>) -> usize { b as *const _ as usize }
pub fn track_component(b: &CircuitBuilder<KoalaBear, D, NHO>, name: &'static str, pis: &[Target], span0: usize) {
    let span1 = b.num_copy_constraints();
    TRACKED_COMPONENTS.with(|t| t.borrow_mut().push(TrackedComponent { builder: builder_id(b), name, pis: pis.to_vec(), span: (span0, span1) }));
}
/// A (composition, component, PI range, reason) entry for public inputs left free by design.
pub type PiWaiver = (&'static str, &'static str, core::ops::Range<usize>, &'static str);
const PREPROC: &str = "PREPROC: the wrap's 8 preprocessed-commitment PIs; this AIR reads no preprocessed column (width-1 dummy)";

use specie_prover::air::chain_id_fold24 as cfpi;
const CFW: usize = specie_prover::poseidon2_w24::N2;
const PREPROC_FREE: &[(&str, &str)] = &[
    ("wrap_composed_credit", "bw"),
    ("wrap_composed_credit", "f"),
    ("wrap_composed_credit", "ln"),
    ("wrap_composed_credit", "lo"),
    ("wrap_composed_debit", "bw"),
    ("wrap_composed_debit", "f"),
    ("wrap_composed_debit", "ln"),
    ("wrap_composed_debit", "lo"),
    ("wrap_composed_lock_with_opfold_slot", "bo"),
    ("wrap_composed_lock_with_opfold_slot", "bw"),
    ("wrap_composed_lock_with_opfold_slot", "f"),
    ("wrap_composed_lock_with_opfold_slot", "ln"),
    ("wrap_composed_lock_with_opfold_slot", "lo"),
    ("wrap_composed_lock_with_opfold_slot", "lp"),
    ("wrap_composed_lock_with_opfold_slot", "mc"),
    ("wrap_composed_register", "cf"),
    ("wrap_composed_register", "fa"),
    ("wrap_composed_register", "fb"),
    ("wrap_composed_register", "no"),
    ("wrap_composed_register", "of"),
    ("wrap_composed_register", "pr"),
    ("wrap_composed_register", "rl"),
    ("wrap_composed_register", "rlo"),
    ("wrap_composed_register", "rls"),
    ("wrap_composed_release", "co"),
    ("wrap_composed_release", "of"),
    ("wrap_composed_release", "pr"),
    ("wrap_composed_release_bridged", "cfp"),
    ("wrap_composed_release_bridged", "co"),
    ("wrap_composed_release_bridged", "of"),
    ("wrap_composed_release_bridged", "pr"),
    ("wrap_composed_release_nullifier", "fa"),
    ("wrap_composed_release_nullifier", "fb"),
    ("wrap_composed_release_nullifier", "nl"),
    ("wrap_composed_release_nullifier", "nls"),
    ("wrap_composed_release_nullifier", "no"),
];

const PI_WELD_WAIVERS: &[PiWaiver] = &[
    ("wrap_composed_credit", "f", 48..49, "INDEX: in-place update slot of the credited leaf"),
    ("wrap_composed_debit", "f", 48..49, "INDEX: in-place update slot of the debited leaf"),
    ("wrap_composed_credit", "bw", 8..10, "UNUSED in this TEST-ONLY composition (the cyclic-IVC credit-chain demo): the balance weld's amount limbs; the PRODUCTION credit (wrap_composed_lock_with_opfold_slot) welds them to the lock pair's a_lock"),
    ("wrap_composed_insert", "fa", 12..24, "UNUSED in the TEST-ONLY insert demo: A.leaf_new (the spliced predecessor) — production welds it to the decoded spliced leaf"),
    ("wrap_composed_insert", "fa", 48..57, "INDEX + PREPROC (test-only insert demo)"),
    ("wrap_composed_insert", "fb", 0..24, "UNUSED in the TEST-ONLY insert demo: B.leaf_old / B.leaf_new — production pins leaf_old to EMPTY and welds leaf_new to the decoded new leaf"),
    ("wrap_composed_insert", "fb", 48..57, "INDEX + PREPROC (test-only insert demo; production welds B.index to the spliced predecessor's next_index)"),
    ("wrap_composed_insert", "no", 12..57, "UNUSED in the TEST-ONLY insert demo: nonmem's low_v / key / low_next / low_next_index and PREPROC — production welds them to the decoded leaves and the inserted key"),
    ("wrap_composed_lock_with_opfold_slot", "f", 48..49, "INDEX: in-place update slot of the credited leaf"),
    ("wrap_composed_lock_with_opfold_slot", "bo", 13..14, "PREIMAGE: tx_index of the folded op word (bd_out exposed; the block AIR's BDACC weld binds the word)"),
    ("wrap_composed_lock_with_opfold_slot", "mc", 12..37, "PREIMAGE: the mint opening (mint_selector, dest, nonce) of C; C is welded to the lock pair's mint — the depositor's own secret"),
    ("wrap_composed_register", "fa", 48..49, "INDEX: in-place splice slot of the low leaf"),
    ("wrap_composed_register", "no", 0..12, "UNUSED: nonmem's leaf binding is the nullifier-leaf hash shape; the registry gap bounds are bound through the decoded low leaf (no.low_v == rlo.chain_id, no.low_next == rlo.next_value, rlo.leaf == fa.leaf_old)"),
    ("wrap_composed_register", "cf", cfpi::BURN_CONTRACT_OFF..cfpi::BURN_CONTRACT_OFF + CFW,
     "PREIMAGE: burn_contract, a param of the folded chain_id; the registration binds it through chain_id, and the release path is where a burn's contract is welded against it"),
    ("wrap_composed_register", "cf", cfpi::RECOVERY_RULE_OFF..cfpi::RECOVERY_RULE_OFF + CFW,
     "PREIMAGE: recovery_rule, a param of the folded chain_id; registered and disclosed at launch but inert (the anchor-advance path is deferred)"),
    ("wrap_composed_register", "cf", cfpi::RELEASE_VK_COMMIT_OFF..cfpi::RELEASE_VK_COMMIT_OFF + CFW,
     "PREIMAGE: release_vk_commit, free by design — permissionless containment: every chain supplies its OWN verifier of the frozen profile's shape, and the release path checks the supplied VK against this commitment"),
    ("wrap_composed_register", "cf", cfpi::CFG_OFF..cfpi::CFG_OFF + CFW,
     "PREIMAGE: the config Word of the folded chain_id; its version limb and ten reserved limbs are pinned in-AIR, staleness_window is free"),
    ("wrap_composed_register", "of", 13..14, "PREIMAGE: tx_index of the folded op word (bd_out exposed; block BDACC weld)"),
    ("wrap_composed_release_nullifier", "fa", 48..49, "INDEX: in-place splice slot of the predecessor leaf"),
    ("wrap_composed_release_bridged", "co", 2..12, "PREIMAGE: the amount word's canonical zero limbs (net is limbs 0/1, range-checked); any other value changes RC ⇒ pair.a ⇒ bd_out, which the block AIR's BDACC weld rejects"),
    ("wrap_composed_release_bridged", "of", 13..14, "PREIMAGE: tx_index of the folded op word (bd_out exposed; block BDACC weld)"),
    ("wrap_composed_release_bridged", "of", 38..40, "PREIMAGE: the released coin's slot limbs of the folded op word (bd_out exposed; the block AIR's BDACC weld binds the recorded slot)"),
    ("wrap_composed_release_bridged", "bp", 72..84, "PREIMAGE: burn_id, the per-burn locator the burn AIR hashes into nf (nf welded to the coin / nullifier)"),
    ("wrap_composed_release_bridged", "cfp", cfpi::RECOVERY_RULE_OFF..cfpi::RECOVERY_RULE_OFF + CFW,
     "PREIMAGE: recovery_rule, a param of the folded chain_id; no release weld reads it (the anchor-advance path is deferred), and chain_id binds it"),
    ("wrap_composed_release_bridged", "cfp", cfpi::CFG_OFF..cfpi::CFG_OFF + CFW,
     "PREIMAGE: the config Word of the folded chain_id; its version limb and ten reserved limbs are pinned in-AIR, staleness_window is free"),
    ("wrap_composed_release", "co", 2..12, "PREIMAGE: the amount word's canonical zero limbs (net is limbs 0/1); any other value changes RC ⇒ pair.a ⇒ bd_out (block BDACC weld)"),
    ("wrap_composed_release", "co", 12..24, "PREIMAGE: dest of the released coin ⇒ RC ⇒ pair.a ⇒ bd_out (the block AIR's op-4 leaf carries the same dest); the PRODUCTION release (wrap_composed_release_bridged) additionally welds it to the burn proof's dest"),
    ("wrap_composed_release", "of", 13..14, "PREIMAGE: tx_index of the folded op word (bd_out exposed; block BDACC weld)"),
    ("wrap_composed_release", "of", 38..40, "PREIMAGE: the released coin's slot limbs of the folded op word (bd_out exposed; block BDACC weld)"),
    ("wrap_bridge_root_from_aggregate", "p", 0..24, "UNUSED: the aggregate's entering roots (reg_old, null_old) — this test model derives bridgeRoot from the exit roots only; the production step (c_bridge_fold_weld) threads them to the previous aggregate"),
    ("wrap_bridge_root_from_aggregate", "p", 48..60, "UNUSED: the aggregate's bd_in — the production step threads it (ZERO12 for the block's first op); this test model exposes bd_out only"),
    ("wrap_uniform_op", "rg_p", 48..60, "UNUSED: the register wrap's exposed chain_id; already bound inside that wrap (chain_id == pair.a/b ⇒ bd_out)"),
];
pub const PI_WELD_GATE_STRICT: bool = true;
fn pi_weld_gate_strict() -> bool {
    PI_WELD_GATE_STRICT || matches!(std::env::var("SPECIE_PI_WELD_STRICT").ok().as_deref().map(|v| v.trim().to_ascii_lowercase()), Some(v) if v == "1" || v == "true")
}
/// Runs the public-input weld gate over every tracked component on the builder, then clears them.
pub fn finish_composition(func: &'static str, b: &CircuitBuilder<KoalaBear, D, NHO>) {
    finish_composition_with_waivers(func, b, &[])
}
pub fn finish_composition_with_waivers(func: &'static str, b: &CircuitBuilder<KoalaBear, D, NHO>, extra_waivers: &[PiWaiver]) {
    let id = builder_id(b);
    let comps: Vec<TrackedComponent> = TRACKED_COMPONENTS.with(|t| {
        let mut all = t.borrow_mut();
        let (mine, rest): (Vec<_>, Vec<_>) = all.drain(..).partition(|c| c.builder == id);
        *all = rest;
        mine
    });
    if comps.is_empty() { return; }
    let unbound = pi_weld_unbound(func, b, &comps, extra_waivers);
    if unbound.is_empty() { return; }
    if pi_weld_gate_strict() {
        panic!("PI-WELD GATE: {} unbound component public input(s):\n  - {}", unbound.len(), unbound.join("\n  - "));
    }
    for u in &unbound { eprintln!("PI-WELD-GATE report: {u}"); }
}
fn pi_weld_unbound(func: &str, b: &CircuitBuilder<KoalaBear, D, NHO>, comps: &[TrackedComponent], extra_waivers: &[PiWaiver]) -> Vec<String> {
    use std::collections::{HashMap, HashSet};
    assert!(comps.len() <= 64, "PI-weld gate: at most 64 tracked components per composition");
    let mut owner: HashMap<Target, u8> = HashMap::new();
    for (k, c) in comps.iter().enumerate() { for t in &c.pis { owner.insert(*t, k as u8); } }
    let exposed: HashSet<Target> = b.public_input_targets().iter().copied().collect();
    #[derive(Clone, Copy, Default)]
    struct Facts { exposed: bool, non_pi: bool, owners: u64 }
    let mut index: HashMap<Target, u32> = HashMap::new();
    let mut parent: Vec<u32> = Vec::new();
    let mut size: Vec<u32> = Vec::new();
    let mut facts: Vec<Facts> = Vec::new();
    let mut index_of = |t: Target, parent: &mut Vec<u32>, size: &mut Vec<u32>, facts: &mut Vec<Facts>| -> u32 {
        *index.entry(t).or_insert_with(|| {
            let i = parent.len() as u32;
            parent.push(i);
            size.push(1);
            facts.push(Facts {
                exposed: exposed.contains(&t),
                non_pi: !owner.contains_key(&t),
                owners: owner.get(&t).map(|k| 1u64 << *k).unwrap_or(0),
            });
            i
        })
    };
    fn find(parent: &mut [u32], mut x: u32) -> u32 {
        while parent[x as usize] != x {
            let g = parent[parent[x as usize] as usize];
            parent[x as usize] = g;
            x = g;
        }
        x
    }
    let pairs = b.copy_constraint_pairs();
    for (k, &(x, y)) in pairs.iter().enumerate() {
        if comps.iter().any(|c| k >= c.span.0 && k < c.span.1) { continue; }
        if x == y { continue; }
        let (ix, iy) = (index_of(x, &mut parent, &mut size, &mut facts), index_of(y, &mut parent, &mut size, &mut facts));
        let (mut rx, mut ry) = (find(&mut parent, ix), find(&mut parent, iy));
        if rx == ry { continue; }
        if size[rx as usize] < size[ry as usize] { core::mem::swap(&mut rx, &mut ry); }
        parent[ry as usize] = rx;
        size[rx as usize] += size[ry as usize];
        let fy = facts[ry as usize];
        let fx = &mut facts[rx as usize];
        fx.exposed |= fy.exposed; fx.non_pi |= fy.non_pi; fx.owners |= fy.owners;
    }
    let mut unbound: Vec<String> = Vec::new();
    for (k, c) in comps.iter().enumerate() {
        for (i, t) in c.pis.iter().enumerate() {
            if exposed.contains(t) { continue; }
            if let Some(&ix) = index.get(t) {
                let f = facts[find(&mut parent, ix) as usize];
                if f.exposed || f.non_pi || (f.owners & !(1u64 << k)) != 0 { continue; }
            }
            if PREPROC_FREE.contains(&(func, c.name)) && i + 8 >= c.pis.len() { continue; }
            let waived = PI_WELD_WAIVERS.iter().chain(extra_waivers.iter()).any(|(f, n, r, _)| *f == func && *n == c.name && r.contains(&i));
            if waived { continue; }
            unbound.push(format!("{func}: {}.public_inputs[{i}] is neither welded to anything outside its own component, exposed, nor waived", c.name));
        }
    }
    for (k, c) in comps.iter().enumerate() {
        let _ = k;
        for (f, n, r, why) in PI_WELD_WAIVERS.iter().chain(extra_waivers.iter()) {
            if *f != func || *n != c.name { continue; }
            if r.end > c.pis.len() {
                unbound.push(format!(
                    "{func}: the waiver on {}.public_inputs[{}..{}] names PIs this component does not have \
                     (it has {}) — the AIR shrank under the row; re-derive the range or delete it. Reason given: {why}",
                    c.name, r.start, r.end, c.pis.len()
                ));
            }
        }
    }
    unbound
}

#[cfg(feature = "test-seams")]
thread_local! { static BALANCE_DIRECTION_FORGE: core::cell::Cell<Option<bool>> = const { core::cell::Cell::new(None) }; }
#[cfg(feature = "test-seams")]
pub fn set_balance_direction_forge_for_test(v: Option<bool>) -> Option<bool> { BALANCE_DIRECTION_FORGE.with(|c| c.replace(v)) }
#[cfg(feature = "test-seams")]
fn balance_direction(default: bool) -> bool { BALANCE_DIRECTION_FORGE.with(|c| c.get()).unwrap_or(default) }
#[cfg(not(feature = "test-seams"))]
fn balance_direction(default: bool) -> bool { default }
#[cfg(feature = "test-seams")]
thread_local! { static BALANCE_AMOUNT_FORGE: core::cell::Cell<Option<u64>> = const { core::cell::Cell::new(None) }; }
#[cfg(feature = "test-seams")]
pub fn set_balance_amount_forge_for_test(v: Option<u64>) -> Option<u64> { BALANCE_AMOUNT_FORGE.with(|c| c.replace(v)) }
#[cfg(feature = "test-seams")]
fn balance_amount(default: u64) -> u64 { BALANCE_AMOUNT_FORGE.with(|c| c.get()).unwrap_or(default) }
#[cfg(not(feature = "test-seams"))]
fn balance_amount(default: u64) -> u64 { default }
#[cfg(feature = "test-seams")]
pub struct BalanceAmountForge(Option<u64>);
#[cfg(feature = "test-seams")]
impl BalanceAmountForge { pub fn set(a: u64) -> Self { Self(set_balance_amount_forge_for_test(Some(a))) } }
#[cfg(feature = "test-seams")]
impl Drop for BalanceAmountForge { fn drop(&mut self) { set_balance_amount_forge_for_test(self.0); } }
#[cfg(feature = "test-seams")]
thread_local! { static MINT_CHAIN_FORGE: core::cell::Cell<Option<[KoalaBear; 12]>> = const { core::cell::Cell::new(None) }; }
#[cfg(feature = "test-seams")]
thread_local! { static MINT_WORD_FORGE: core::cell::Cell<Option<[KoalaBear; 12]>> = const { core::cell::Cell::new(None) }; }
#[cfg(feature = "test-seams")]
pub fn set_mint_chain_forge_for_test(v: Option<[KoalaBear; 12]>) -> Option<[KoalaBear; 12]> { MINT_CHAIN_FORGE.with(|c| c.replace(v)) }
#[cfg(feature = "test-seams")]
pub fn set_mint_word_forge_for_test(v: Option<[KoalaBear; 12]>) -> Option<[KoalaBear; 12]> { MINT_WORD_FORGE.with(|c| c.replace(v)) }
#[cfg(feature = "test-seams")]
fn mint_chain(default: [KoalaBear; 12]) -> [KoalaBear; 12] { MINT_CHAIN_FORGE.with(|c| c.get()).unwrap_or(default) }
#[cfg(not(feature = "test-seams"))]
fn mint_chain(default: [KoalaBear; 12]) -> [KoalaBear; 12] { default }
#[cfg(feature = "test-seams")]
fn mint_word(default: [KoalaBear; 12]) -> [KoalaBear; 12] { MINT_WORD_FORGE.with(|c| c.get()).unwrap_or(default) }
#[cfg(not(feature = "test-seams"))]
fn mint_word(default: [KoalaBear; 12]) -> [KoalaBear; 12] { default }
#[cfg(feature = "test-seams")]
pub struct MintChainForge(Option<[KoalaBear; 12]>);
#[cfg(feature = "test-seams")]
impl MintChainForge { pub fn set(v: [KoalaBear; 12]) -> Self { Self(set_mint_chain_forge_for_test(Some(v))) } }
#[cfg(feature = "test-seams")]
impl Drop for MintChainForge { fn drop(&mut self) { set_mint_chain_forge_for_test(self.0); } }
#[cfg(feature = "test-seams")]
pub struct MintWordForge(Option<[KoalaBear; 12]>);
#[cfg(feature = "test-seams")]
impl MintWordForge { pub fn set(v: [KoalaBear; 12]) -> Self { Self(set_mint_word_forge_for_test(Some(v))) } }
#[cfg(feature = "test-seams")]
impl Drop for MintWordForge { fn drop(&mut self) { set_mint_word_forge_for_test(self.0); } }
#[cfg(feature = "test-seams")]
pub struct BalanceDirectionForge(Option<bool>);
#[cfg(feature = "test-seams")]
impl BalanceDirectionForge { pub fn set(d: bool) -> Self { Self(set_balance_direction_forge_for_test(Some(d))) } }
#[cfg(feature = "test-seams")]
impl Drop for BalanceDirectionForge { fn drop(&mut self) { set_balance_direction_forge_for_test(self.0); } }

#[cfg(feature = "test-seams")]
pub fn sample_cache_pristine_for_test() -> bool {
    BALANCE_DIRECTION_FORGE.with(|c| c.get().is_none())
        && BALANCE_AMOUNT_FORGE.with(|c| c.get().is_none())
        && MINT_CHAIN_FORGE.with(|c| c.get().is_none())
        && MINT_WORD_FORGE.with(|c| c.get().is_none())
}

pub fn wrap_composed_credit(
    fold: &MembershipBundle, e_old: &specie_prover::registry_w24::Entry,
    e_new: &specie_prover::registry_w24::Entry, amount: u64, is_debit: bool,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (fd, fp) = wrap_real_registry24(fold);
    let (lo_d, lo_p) = wrap_real_regleaf24(&make_real_regleaf_proof24(e_old));
    let (ln_d, ln_p) = wrap_real_regleaf24(&make_real_regleaf_proof24(e_new));
    let (bw_d, bw_p) = wrap_real_balance24(&make_real_balance_proof24(e_old.balance, e_new.balance, amount, is_debit));
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let f = verify_pinned_component(&mut b, "f", &fd);
    let lo = verify_pinned_component(&mut b, "lo", &lo_d);
    let ln = verify_pinned_component(&mut b, "ln", &ln_d);
    let bw = verify_pinned_component(&mut b, "bw", &bw_d);
    for i in 0..12 {
        b.connect(f.public_inputs[i], lo.public_inputs[43 + i]);
        b.connect(f.public_inputs[12 + i], ln.public_inputs[43 + i]);
    }
    for i in 0..4 {
        b.connect(lo.public_inputs[26 + i], bw.public_inputs[i]);
        b.connect(ln.public_inputs[26 + i], bw.public_inputs[4 + i]);
    }
    for i in (0..26).chain(30..43) { b.connect(lo.public_inputs[i], ln.public_inputs[i]); }
    let dir_claim = b.constant(KoalaBear::from_bool(is_debit));
    b.connect(bw.public_inputs[10], dir_claim);
    for i in 24..48 { b.register_public_input(f.public_inputs[i]); }
    finish_composition("wrap_composed_credit", &b);
    let data = b.build::<C>();
    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&f, &fp);
    pw.set_proof_with_pis_target(&lo, &lo_p);
    pw.set_proof_with_pis_target(&ln, &ln_p);
    pw.set_proof_with_pis_target(&bw, &bw_p);
    let proof = data.prove(pw).expect("composed-credit component must prove");
    data.verify(proof.clone()).expect("composed-credit component must verify");
    (data, proof)
}

pub fn wrap_composed_debit(
    fold: &MembershipBundle, e_old: &specie_prover::registry_w24::Entry,
    e_new: &specie_prover::registry_w24::Entry, amount: u64,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (fd, fp) = wrap_real_registry24(fold);
    let (lo_d, lo_p) = wrap_real_regleaf24(&make_real_regleaf_proof24(e_old));
    let (ln_d, ln_p) = wrap_real_regleaf24(&make_real_regleaf_proof24(e_new));
    let (bw_d, bw_p) = wrap_real_balance24(&make_real_balance_proof24(e_old.balance, e_new.balance, balance_amount(amount), balance_direction(true)));
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let f = verify_pinned_component(&mut b, "f", &fd);
    let lo = verify_pinned_component(&mut b, "lo", &lo_d);
    let ln = verify_pinned_component(&mut b, "ln", &ln_d);
    let bw = verify_pinned_component(&mut b, "bw", &bw_d);
    for i in 0..12 {
        b.connect(f.public_inputs[i], lo.public_inputs[43 + i]);
        b.connect(f.public_inputs[12 + i], ln.public_inputs[43 + i]);
    }
    for i in 0..4 {
        b.connect(lo.public_inputs[26 + i], bw.public_inputs[i]);
        b.connect(ln.public_inputs[26 + i], bw.public_inputs[4 + i]);
    }
    let dir_debit = b.one();
    b.connect(bw.public_inputs[10], dir_debit);                       // is_debit == 1 (a release DEBITS the reserve)
    for i in (0..26).chain(30..43) { b.connect(lo.public_inputs[i], ln.public_inputs[i]); }
    for i in 24..48 { b.register_public_input(f.public_inputs[i]); }
    for i in 0..12 { b.register_public_input(lo.public_inputs[i]); }
    for i in 8..10 { b.register_public_input(bw.public_inputs[i]); }
    finish_composition("wrap_composed_debit", &b);
    let tb = Instant::now();
    let data = b.build::<C>();
    let build_s = tb.elapsed().as_secs_f64();
    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&f, &fp);
    pw.set_proof_with_pis_target(&lo, &lo_p);
    pw.set_proof_with_pis_target(&ln, &ln_p);
    pw.set_proof_with_pis_target(&bw, &bw_p);
    let tp = Instant::now();
    let proof = data.prove(pw).expect("composed-debit component must prove");
    let prove_s = tp.elapsed().as_secs_f64();
    let tv = Instant::now();
    data.verify(proof.clone()).expect("composed-debit component must verify");
    let verify_s = tv.elapsed().as_secs_f64();
    log_bridge_subprofile("wrap_composed_debit", data.common.degree_bits(), build_s, prove_s, verify_s);
    (data, proof)
}

/// Wraps a composed bridge-lock component: the full op-type-3 transition.
pub fn wrap_composed_lock(
    fold: &MembershipBundle, e_old: &specie_prover::registry_w24::Entry,
    e_new: &specie_prover::registry_w24::Entry, a_lock: u64, mint_selector: u32,
    dest: &[KoalaBear; 12], nonce: &[KoalaBear; 12],
    bd_in: &[KoalaBear; 12], tx_index: u32,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    wrap_composed_lock_with_opfold_slot(fold, e_old, e_new, a_lock, mint_selector, dest, nonce, bd_in, tx_index, 0)
}
#[allow(clippy::too_many_arguments)]
pub fn wrap_composed_lock_with_opfold_slot(
    fold: &MembershipBundle, e_old: &specie_prover::registry_w24::Entry,
    e_new: &specie_prover::registry_w24::Entry, a_lock: u64, mint_selector: u32,
    dest: &[KoalaBear; 12], nonce: &[KoalaBear; 12],
    bd_in: &[KoalaBear; 12], tx_index: u32, opfold_slot: u32,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let mint_cid = mint_chain(e_old.chain_id);
    let mint = mint_word(specie_prover::hash::mint_commitment_12(&c24, mint_selector, &mint_cid, dest, nonce));
    let pair = specie_prover::air::bridge_lock_pair24::lock_pair(&c24, a_lock, &mint);
    let (fd, fp) = wrap_real_registry24(fold);
    let (lo_d, lo_p) = wrap_real_regleaf24(&make_real_regleaf_proof24(e_old));
    let (ln_d, ln_p) = wrap_real_regleaf24(&make_real_regleaf_proof24(e_new));
    let (bw_d, bw_p) = wrap_real_balance24(&make_real_balance_proof24(e_old.balance, e_new.balance, balance_amount(a_lock), balance_direction(false)));
    let (lp_d, lp_p) = wrap_real_lockpair24(&make_real_lock_pair_proof24(a_lock, &mint));
    let (bo_d, bo_p) = wrap_real_bof24(&make_real_bridge_op_fold_proof24(bd_in, 3, tx_index, &pair, opfold_slot));
    let (mc_d, mc_p) = wrap_real_mintcommit24(&make_real_mintcommit_proof24(&mint_cid, mint_selector, dest, nonce));
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let f = verify_pinned_component(&mut b, "f", &fd);
    let lo = verify_pinned_component(&mut b, "lo", &lo_d);
    let ln = verify_pinned_component(&mut b, "ln", &ln_d);
    let bw = verify_pinned_component(&mut b, "bw", &bw_d);
    let lp = verify_pinned_component(&mut b, "lp", &lp_d);
    let bo = verify_pinned_component(&mut b, "bo", &bo_d);
    let mc = verify_pinned_component(&mut b, "mc", &mc_d);
    for i in 0..12 {
        b.connect(f.public_inputs[i], lo.public_inputs[43 + i]);
        b.connect(f.public_inputs[12 + i], ln.public_inputs[43 + i]);
    }
    for i in 0..4 {
        b.connect(lo.public_inputs[26 + i], bw.public_inputs[i]);
        b.connect(ln.public_inputs[26 + i], bw.public_inputs[4 + i]);
    }
    for i in (0..26).chain(30..43) { b.connect(lo.public_inputs[i], ln.public_inputs[i]); }
    let dir_credit = b.zero();
    b.connect(bw.public_inputs[10], dir_credit);                      // is_debit == 0 (a lock CREDITS the reserve)
    for i in 0..2 { b.connect(lp.public_inputs[i], bw.public_inputs[8 + i]); }       // lockpair.a_lock == balance.amount
    for i in 0..12 { b.connect(lp.public_inputs[14 + i], bo.public_inputs[14 + i]); }
    let three = b.constant(KoalaBear::from_canonical_u32(3));
    b.connect(bo.public_inputs[12], three);
    let zero_slot = b.zero();
    b.connect(bo.public_inputs[38], zero_slot);
    b.connect(bo.public_inputs[39], zero_slot);
    for i in 0..12 { b.connect(mc.public_inputs[i], lo.public_inputs[i]); }          // mc.committed chain_id == credited leaf chain_id (regleaf CHAIN_ID = PI[0..12])
    for i in 0..12 { b.connect(mc.public_inputs[37 + i], lp.public_inputs[2 + i]); } // mc.C == lock pair's mint (lockpair MINT = PI[2..14]) ⇒ the folded mint provably opens to the credited chain
    for i in 24..48 { b.register_public_input(f.public_inputs[i]); }
    for i in 0..12 { b.register_public_input(bo.public_inputs[i]); }
    for i in 26..38 { b.register_public_input(bo.public_inputs[i]); }
    finish_composition("wrap_composed_lock_with_opfold_slot", &b);
    let tb = Instant::now();
    let data = b.build::<C>();
    let build_s = tb.elapsed().as_secs_f64();
    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&f, &fp);
    pw.set_proof_with_pis_target(&lo, &lo_p);
    pw.set_proof_with_pis_target(&ln, &ln_p);
    pw.set_proof_with_pis_target(&bw, &bw_p);
    pw.set_proof_with_pis_target(&lp, &lp_p);
    pw.set_proof_with_pis_target(&bo, &bo_p);
    pw.set_proof_with_pis_target(&mc, &mc_p);
    let tp = Instant::now();
    let proof = data.prove(pw).expect("composed-lock component must prove");
    let prove_s = tp.elapsed().as_secs_f64();
    let tv = Instant::now();
    data.verify(proof.clone()).expect("composed-lock component must verify");
    let verify_s = tv.elapsed().as_secs_f64();
    log_bridge_subprofile("wrap_composed_lock", data.common.degree_bits(), build_s, prove_s, verify_s);
    (data, proof)
}

pub fn make_composed_credit_chain24(n: usize) -> (Vec<(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>)>, Vec<KoalaBear>, Vec<KoalaBear>) {
    use specie_prover::air::registry_transition24 as rt;
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    use specie_prover::registry_w24::{leaf_hash, word_of, Registry};
    let c = C24::frozen();
    let mut reg = Registry::seeded();
    let cid = word_of(0x2718);
    let idx = reg.register(&cid, &word_of(0x9931)).unwrap();
    reg.credit(&cid, 100_000).unwrap();
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let genesis = reg.root(&c).to_vec();
    let config = make_config2();
    let air = registry24_air();
    let a_lock = 1000u64;
    let mut wraps = Vec::with_capacity(n);
    let mut tip = genesis.clone();
    for _ in 0..n {
        let e_old = reg.leaves[&idx].clone();
        let leaf_old = leaf_hash(&c, &e_old);
        let old_root = reg.root(&c);
        let path = reg.path(&c, idx);
        reg.credit(&cid, a_lock).unwrap();
        let e_new = reg.leaves[&idx].clone();
        let new_root = reg.root(&c);
        let leaf_new = leaf_hash(&c, &e_new);
        let (o, nn) = rt::roots(&c, &leaf_old, &leaf_new, &path, &bits);
        let pis = rt::public_inputs(&leaf_old, &leaf_new, &old_root, &new_root, &bits);
        let trace = rt::build_trace(&c, &leaf_old, &leaf_new, &path, &bits);
        let depth = trace.height();
        let mut ch = Challenger2::new(SpeciePerm16);
        let proof = prove(&config, &air, &mut ch, trace, &pis);
        let fold_bundle = MembershipBundle { proof, pis, depth };
        wraps.push(wrap_composed_credit(&fold_bundle, &e_old, &e_new, a_lock, false));
        tip = new_root.to_vec();
        let _ = (o, nn);
    }
    (wraps, genesis, tip)
}

pub fn make_one_composed_lock24() -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12], [KoalaBear; 12],
) {
    compose_lock_scenario24(false)
}

pub fn compose_lock_scenario24(corrupt_anchor: bool) -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12], [KoalaBear; 12],
) {
    use specie_prover::air::registry_transition24 as rt;
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::{Consts24 as C24, ZERO12};
    use specie_prover::registry_w24::{leaf_hash, word_of, Registry};
    let c = C24::frozen();
    let mut reg = Registry::seeded();
    let cid = word_of(0x2718);
    let (mint_selector, dest, nonce) = (7u32, word_of(0xDE57), word_of(0x0CE));
    let mint = specie_prover::hash::mint_commitment_12(&c, mint_selector, &cid, &dest, &nonce);
    let idx = reg.register(&cid, &word_of(0x9931)).unwrap();
    reg.credit(&cid, 210_000).unwrap();
    let a_lock = 25_000u64;
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = reg.leaves[&idx].clone();
    let leaf_old = leaf_hash(&c, &e_old);
    let old_root = reg.root(&c);
    let path = reg.path(&c, idx);
    reg.credit(&cid, a_lock).unwrap();
    let mut e_new = reg.leaves[&idx].clone();
    if corrupt_anchor { e_new.anchor_state = word_of(0xBAD); }
    let leaf_new = leaf_hash(&c, &e_new);
    let new_root = rt::roots(&c, &leaf_old, &leaf_new, &path, &bits).1;
    let (o, nn) = rt::roots(&c, &leaf_old, &leaf_new, &path, &bits);
    let fold_pis = rt::public_inputs(&leaf_old, &leaf_new, &old_root, &new_root, &bits);
    let fold_trace = rt::build_trace(&c, &leaf_old, &leaf_new, &path, &bits);
    let fold_depth = fold_trace.height();
    let config = make_config2();
    let air = registry24_air();
    let mut ch = Challenger2::new(SpeciePerm16);
    let fold_proof = prove(&config, &air, &mut ch, fold_trace, &fold_pis);
    let fold_bundle = MembershipBundle { proof: fold_proof, pis: fold_pis, depth: fold_depth };
    let bd_in = ZERO12;
    let wrap = wrap_composed_lock(&fold_bundle, &e_old, &e_new, a_lock, mint_selector, &dest, &nonce, &bd_in, 0);
    let bd_out: [KoalaBear; 12] = core::array::from_fn(|i| wrap.1.public_inputs[36 + i]);
    let _ = (o, nn);
    (wrap, old_root.to_vec(), new_root.to_vec(), bd_out, mint)
}


pub fn make_one_composed_debit24() -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12], u64,
) {
    compose_debit_scenario24(false)
}

pub fn compose_debit_scenario24(corrupt_anchor: bool) -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12], u64,
) {
    use specie_prover::air::registry_transition24 as rt;
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    use specie_prover::registry_w24::{leaf_hash, word_of, Registry};
    let c = C24::frozen();
    let mut reg = Registry::seeded();
    let cid = word_of(0x5150);
    let idx = reg.register(&cid, &word_of(0x9931)).unwrap();
    reg.credit(&cid, 300_000).unwrap();
    let amount = 40_000u64;
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = reg.leaves[&idx].clone();
    let leaf_old = leaf_hash(&c, &e_old);
    let old_root = reg.root(&c);
    let path = reg.path(&c, idx);
    reg.debit(&cid, amount).unwrap();
    let mut e_new = reg.leaves[&idx].clone();
    if corrupt_anchor { e_new.anchor_state = word_of(0xBAD); }
    let leaf_new = leaf_hash(&c, &e_new);
    let new_root = rt::roots(&c, &leaf_old, &leaf_new, &path, &bits).1;
    let fold_pis = rt::public_inputs(&leaf_old, &leaf_new, &old_root, &new_root, &bits);
    let fold_trace = rt::build_trace(&c, &leaf_old, &leaf_new, &path, &bits);
    let fold_depth = fold_trace.height();
    let config = make_config2();
    let air = registry24_air();
    let mut ch = Challenger2::new(SpeciePerm16);
    let fold_proof = prove(&config, &air, &mut ch, fold_trace, &fold_pis);
    let fold_bundle = MembershipBundle { proof: fold_proof, pis: fold_pis, depth: fold_depth };
    let wrap = wrap_composed_debit(&fold_bundle, &e_old, &e_new, amount);
    (wrap, old_root.to_vec(), new_root.to_vec(), cid, amount)
}

pub fn make_fold_proof24(leaf_old: &[KoalaBear; 12], leaf_new: &[KoalaBear; 12], path: &[[KoalaBear; 12]], bits: &[bool]) -> MembershipBundle {
    use specie_prover::air::registry_transition24 as rt;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let (o, n) = rt::roots(&c, leaf_old, leaf_new, path, bits);
    let pis = rt::public_inputs(leaf_old, leaf_new, &o, &n, bits);
    let trace = rt::build_trace(&c, leaf_old, leaf_new, path, bits);
    let depth = trace.height();
    let air = registry24_air();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&make_config2(), &air, &mut ch, trace, &pis);
    let mut chv = Challenger2::new(SpeciePerm16);
    verify(&make_config2(), &air, &mut chv, &proof, &pis).expect("fold verifies natively");
    MembershipBundle { proof, pis, depth }
}

pub fn wrap_composed_insert(fold_a: &MembershipBundle, fold_b: &MembershipBundle, nonmem: &MembershipBundle) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (fa_d, fa_p) = wrap_real_registry24(fold_a);
    let (fb_d, fb_p) = wrap_real_registry24(fold_b);
    let (no_d, no_p) = wrap_real_nonmem24(nonmem);
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let fa = verify_pinned_component(&mut b, "fa", &fa_d);
    let fb = verify_pinned_component(&mut b, "fb", &fb_d);
    let no = verify_pinned_component(&mut b, "no", &no_d);
    for i in 0..12 {
        b.connect(fa.public_inputs[36 + i], fb.public_inputs[24 + i]);
        b.connect(no.public_inputs[i], fa.public_inputs[i]);
    }
    for i in 0..12 { b.register_public_input(fa.public_inputs[24 + i]); }
    for i in 0..12 { b.register_public_input(fb.public_inputs[36 + i]); }
    finish_composition("wrap_composed_insert", &b);
    let data = b.build::<C>();
    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&fa, &fa_p);
    pw.set_proof_with_pis_target(&fb, &fb_p);
    pw.set_proof_with_pis_target(&no, &no_p);
    let proof = data.prove(pw).expect("composed-insert component must prove");
    data.verify(proof.clone()).expect("composed-insert component must verify");
    (data, proof)
}

pub fn wrap_composed_release_nullifier(fold_a: &MembershipBundle, fold_b: &MembershipBundle, nonmem: &MembershipBundle, nleaf: &MembershipBundle, nleaf_spliced: &MembershipBundle, prev: &crate::bundle::SlotOpening) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (fa_d, fa_p) = wrap_real_registry24(fold_a);
    let (fb_d, fb_p) = wrap_real_registry24(fold_b);
    let (no_d, no_p) = wrap_real_nonmem24(nonmem);
    let (nl_d, nl_p) = wrap_real_nleaf24(nleaf);
    let (nls_d, nls_p) = wrap_real_nlh24(nleaf_spliced);
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let fa = verify_pinned_component(&mut b, "fa", &fa_d);
    let fb = verify_pinned_component(&mut b, "fb", &fb_d);
    let no = verify_pinned_component(&mut b, "no", &no_d);
    let nl = verify_pinned_component(&mut b, "nl", &nl_d);
    let nls = verify_pinned_component(&mut b, "nls", &nls_d);
    for i in 0..12 {
        b.connect(fa.public_inputs[36 + i], fb.public_inputs[24 + i]);
        b.connect(no.public_inputs[i], fa.public_inputs[i]);
        b.connect(nl.public_inputs[37 + i], no.public_inputs[24 + i]);
        b.connect(nl.public_inputs[49 + i], fb.public_inputs[12 + i]);
        b.connect(nls.public_inputs[i], no.public_inputs[12 + i]);
        b.connect(nls.public_inputs[12 + i], no.public_inputs[24 + i]);
        b.connect(nls.public_inputs[25 + i], fa.public_inputs[12 + i]);
        b.connect(nl.public_inputs[24 + i], no.public_inputs[36 + i]);
        let zero = b.zero();
        b.connect(fb.public_inputs[i], zero);                            // B.leaf_old == EMPTY (ZERO12)
    }
    b.connect(nl.public_inputs[36], no.public_inputs[48]);
    b.connect(fb.public_inputs[specie_prover::air::registry_transition24::PI_INDEX], nls.public_inputs[24]);
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let prev_leaf_t: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    let prev_sibs_t: Vec<[Target; 12]> = (0..prev.siblings.len()).map(|_| core::array::from_fn(|_| b.add_virtual_target())).collect();
    let prev_root = crate::gadgets::c_slot_opening_root(&mut b, &c24, fb.public_inputs[specie_prover::air::registry_transition24::PI_INDEX], &prev_leaf_t, &prev_sibs_t);
    for i in 0..12 { b.connect(prev_root[i], fb.public_inputs[24 + i]); } // opening(index − 1) ∈ the prior root (allocation, nullifier)
    let prev_all_zero = crate::gadgets::c_all_zero12(&mut b, &prev_leaf_t);
    b.assert_zero(prev_all_zero.target);                                // slot index − 1 is OCCUPIED (allocation, nullifier)
    for i in 24..36 { b.register_public_input(fa.public_inputs[i]); }
    for i in 36..48 { b.register_public_input(fb.public_inputs[i]); }
    for i in 12..24 { b.register_public_input(nl.public_inputs[i]); }
    for i in 0..12 { b.register_public_input(nl.public_inputs[i]); }
    finish_composition("wrap_composed_release_nullifier", &b);
    let tb = Instant::now();
    let data = b.build::<C>();
    let build_s = tb.elapsed().as_secs_f64();
    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&fa, &fa_p);
    pw.set_proof_with_pis_target(&fb, &fb_p);
    pw.set_proof_with_pis_target(&no, &no_p);
    pw.set_proof_with_pis_target(&nl, &nl_p);
    pw.set_proof_with_pis_target(&nls, &nls_p);
    for i in 0..12 { pw.set_target(prev_leaf_t[i], prev.leaf[i]); }
    for (l, s) in prev.siblings.iter().enumerate() { for i in 0..12 { pw.set_target(prev_sibs_t[l][i], s[i]); } }
    let tp = Instant::now();
    let proof = data.prove(pw).expect("composed-release-nullifier component must prove");
    let prove_s = tp.elapsed().as_secs_f64();
    let tv = Instant::now();
    data.verify(proof.clone()).expect("composed-release-nullifier component must verify");
    let verify_s = tv.elapsed().as_secs_f64();
    log_bridge_subprofile("wrap_composed_release_nullifier", data.common.degree_bits(), build_s, prove_s, verify_s);
    (data, proof)
}

pub fn build_release_nullifier_side(chain_id: &[KoalaBear; 12], nf: &[KoalaBear; 12]) -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>,
) {
    use specie_prover::nullifier_w24::Nullifier;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let mut q = Nullifier::seeded();
    let a: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(1000 + i as u32));
    let bb: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(5_000_000 + i as u32));
    q.insert(&c, chain_id, &a).unwrap();
    q.insert(&c, chain_id, &bb).unwrap();
    build_release_nullifier_side_on(&mut q, chain_id, nf)
}

pub fn build_release_nullifier_side_on(q: &mut specie_prover::nullifier_w24::Nullifier, chain_id: &[KoalaBear; 12], nf: &[KoalaBear; 12]) -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>,
) {
    build_release_nullifier_side_on_corrupt(q, chain_id, nf, false)
}

pub fn build_release_nullifier_side_on_corrupt(q: &mut specie_prover::nullifier_w24::Nullifier, chain_id: &[KoalaBear; 12], nf: &[KoalaBear; 12], corrupt_repoint: bool) -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>,
) {
    use specie_prover::nullifier_w24::{nf_key, Leaf, DEPTH};
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let v = nf_key(&c, chain_id, nf);
    let repoint: [KoalaBear; 12] = if corrupt_repoint {
        core::array::from_fn(|i| KoalaBear::from_canonical_u32(0xDEAD + i as u32))
    } else {
        v
    };
    let low_idx = q.low_leaf(&v);
    let low = q.leaves[&low_idx].clone();
    let new_idx = q.h;
    let path_low = q.path(&c, low_idx);
    let low_spliced = Leaf { v: low.v, next_index: new_idx, next_value: repoint };
    q.leaves.insert(low_idx, low_spliced);
    let path_h = q.path(&c, new_idx);
    let prev = null_slot_opening(&c, q, new_idx - 1);
    let new_leaf_entry = Leaf { v, next_index: low.next_index, next_value: low.next_value };
    q.leaves.insert(new_idx, new_leaf_entry);
    q.h += 1;
    build_release_null_wrap_core(&c, &low, low_idx, &path_low, new_idx, &path_h, &prev, chain_id, nf, &repoint)
}

fn build_release_null_wrap_core(
    c: &specie_prover::poseidon2_w24::Consts24,
    low: &specie_prover::nullifier_w24::Leaf,
    low_idx: u64,
    path_low: &[specie_prover::poseidon2_w24::Word12],
    new_idx: u64,
    path_h: &[specie_prover::poseidon2_w24::Word12],
    prev: &crate::bundle::SlotOpening,
    chain_id: &[KoalaBear; 12],
    nf: &[KoalaBear; 12],
    repoint: &[KoalaBear; 12],
) -> SideWrapOut {
    use specie_prover::nullifier_w24::{leaf_hash, nf_key, Leaf, DEPTH};
    use specie_prover::poseidon2_w24::ZERO12;
    let v = nf_key(c, chain_id, nf);
    let bits_of = |idx: u64| -> Vec<bool> { (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect() };
    let low_spliced = Leaf { v: low.v, next_index: new_idx, next_value: *repoint };
    let fold_a = make_fold_proof24(&leaf_hash(c, low), &leaf_hash(c, &low_spliced), path_low, &bits_of(low_idx));
    let new_leaf_entry = Leaf { v, next_index: low.next_index, next_value: low.next_value };
    let fold_b = make_fold_proof24(&ZERO12, &leaf_hash(c, &new_leaf_entry), path_h, &bits_of(new_idx));
    let nonmem = make_real_nonmem_proof24(&low.v, &v, &low.next_value, low.next_index as u32);
    let nleaf = make_real_nullifier_leaf_proof24(chain_id, nf, &new_leaf_entry.next_value, new_leaf_entry.next_index as u32);
    let nleaf_spliced = make_real_nullifier_leaf_hash_proof24(&low.v, repoint, new_idx as u32);
    let wrap = wrap_composed_release_nullifier(&fold_a, &fold_b, &nonmem, &nleaf, &nleaf_spliced, prev);
    let old_root: Vec<KoalaBear> = fold_a.pis[24..36].to_vec();
    let new_root: Vec<KoalaBear> = fold_b.pis[36..48].to_vec();
    (wrap, old_root, new_root)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NullMalice {
    WrongSuccessor,
    WrongSuccessorIndex,
    OccupiedDestination { victim_idx: u64 },
    WrongIndex,
    DistinctKey { replay_nf: [KoalaBear; 12] },
    FakePredecessor,
    RootDiscontinuity,
    BrokenSplicedLeaf,
    SkipSlot,
    ForgedPredecessorOpening,
}
pub fn build_release_nullifier_side_malicious(q: &specie_prover::nullifier_w24::Nullifier, chain_id: &[KoalaBear; 12], nf: &[KoalaBear; 12], malice: NullMalice) -> SideWrapOut {
    use specie_prover::nullifier_w24::{leaf_hash, nf_key, Leaf, DEPTH};
    use specie_prover::poseidon2_w24::{Consts24 as C24, ZERO12};
    let c = C24::frozen();
    let v = nf_key(&c, chain_id, nf);
    let bits_of = |idx: u64| -> Vec<bool> { (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect() };
    let mut q = q.clone();
    let low_idx = q.low_leaf(&v);
    let low = q.leaves[&low_idx].clone();
    let path_low = q.path(&c, low_idx);
    let pre_splice = q.clone();
    let (new_idx, dest_old_leaf) = match malice {
        NullMalice::OccupiedDestination { victim_idx } => (victim_idx, Some(q.leaves[&victim_idx].clone())),
        NullMalice::SkipSlot | NullMalice::ForgedPredecessorOpening => (q.h + 1, None),
        _ => (q.h, None),
    };
    let pointed_idx = if malice == NullMalice::WrongIndex { q.h + 1 } else { new_idx };
    let low_spliced = Leaf { v: low.v, next_index: pointed_idx, next_value: v };
    let written_low = if malice == NullMalice::BrokenSplicedLeaf { Leaf { v: low.v, next_index: pointed_idx + 1, next_value: v } } else { low_spliced.clone() };
    let fold_a = make_fold_proof24(&leaf_hash(&c, &low), &leaf_hash(&c, &written_low), &path_low, &bits_of(low_idx));
    q.leaves.insert(low_idx, written_low);
    let (path_h, mut prev) = if malice == NullMalice::RootDiscontinuity {
        (pre_splice.path(&c, new_idx), null_slot_opening(&c, &pre_splice, new_idx - 1))
    } else {
        (q.path(&c, new_idx), null_slot_opening(&c, &q, new_idx - 1))
    };
    if malice == NullMalice::ForgedPredecessorOpening {
        prev.leaf = core::array::from_fn(|i| KoalaBear::from_canonical_u32(0x5EED + i as u32));
    }
    let claimed_low_index = if malice == NullMalice::FakePredecessor { low.next_index + 1 } else { low.next_index };
    let (succ_value, succ_index) = match malice {
        NullMalice::WrongSuccessor => (ZERO12, low.next_index),
        NullMalice::WrongSuccessorIndex => (low.next_value, 0u64),
        _ => (low.next_value, claimed_low_index),
    };
    let (inserted_nf, inserted_v) = match malice { NullMalice::DistinctKey { replay_nf } => (replay_nf, nf_key(&c, chain_id, &replay_nf)), _ => (*nf, v) };
    let new_leaf_entry = Leaf { v: inserted_v, next_index: succ_index, next_value: succ_value };
    let leaf_old_b = dest_old_leaf.map(|l| leaf_hash(&c, &l)).unwrap_or(ZERO12);
    let fold_b = make_fold_proof24(&leaf_old_b, &leaf_hash(&c, &new_leaf_entry), &path_h, &bits_of(new_idx));
    let nonmem = make_real_nonmem_proof24(&low.v, &v, &low.next_value, claimed_low_index as u32);
    let nleaf = make_real_nullifier_leaf_proof24(chain_id, &inserted_nf, &new_leaf_entry.next_value, new_leaf_entry.next_index as u32);
    let nleaf_spliced = make_real_nullifier_leaf_hash_proof24(&low.v, &v, pointed_idx as u32);
    let wrap = wrap_composed_release_nullifier(&fold_a, &fold_b, &nonmem, &nleaf, &nleaf_spliced, &prev);
    (wrap, fold_a.pis[24..36].to_vec(), fold_b.pis[36..48].to_vec())
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegMalice {
    WrongIndex,
    OccupiedDestination { victim_idx: u64 },
    SkipSlot,
    ForgedPredecessorOpening,
    WrongSuccessor,
}
pub fn compose_register_malicious24(malice: RegMalice) -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
) {
    use specie_prover::bridge_register::chain_id_12;
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::{Consts24 as C24, ZERO12};
    use specie_prover::registry_w24::{leaf_hash, word_of, Entry, Registry};
    let c = C24::frozen();
    let mut reg = Registry::seeded();
    reg.register(&word_of(0x1000), &word_of(0x9931)).unwrap();
    reg.register(&word_of(0x9000), &word_of(0x9932)).unwrap();
    if malice == RegMalice::WrongSuccessor {
        let top: [KoalaBear; 12] = core::array::from_fn(|_| KoalaBear::from_canonical_u32(<KoalaBear as p3_field::PrimeField32>::ORDER_U32 - 1));
        reg.register(&top, &word_of(0x9933)).unwrap();
    }
    let anchor_genesis = word_of(0xA17C);
    let param_words: [[KoalaBear; 12]; 5] = [
        word_of(0x3333), anchor_genesis, word_of(0x4444), word_of(0x6666), specie_prover::bridge_verify::conformant_cfg_word(100),
    ];
    let chain_id = chain_id_12(&c, &param_words);
    let bits_of = |idx: u64| -> Vec<bool> { (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect() };
    let low_idx = reg.low_leaf(&chain_id);
    let low = reg.leaves[&low_idx].clone();
    let (written_idx, pointed_idx) = match malice {
        RegMalice::WrongIndex => (reg.h, reg.h + 1),
        RegMalice::OccupiedDestination { victim_idx } => {
            assert!(victim_idx != low_idx && reg.leaves.contains_key(&victim_idx), "victim must be an existing leaf other than the predecessor");
            (victim_idx, victim_idx)
        }
        RegMalice::SkipSlot | RegMalice::ForgedPredecessorOpening => (reg.h + 1, reg.h + 1),
        RegMalice::WrongSuccessor => (reg.h, reg.h),
    };
    let path_low = reg.path(&c, low_idx);
    let mut low_spliced = low.clone();
    low_spliced.next_index = pointed_idx;
    low_spliced.next_value = chain_id;
    let fold_a = make_fold_proof24(&leaf_hash(&c, &low), &leaf_hash(&c, &low_spliced), &path_low, &bits_of(low_idx));
    let regleaf_low_spliced = make_real_regleaf_proof24(&low_spliced);
    reg.leaves.insert(low_idx, low_spliced);
    let dest_old = reg.leaves.get(&written_idx).map(|e| leaf_hash(&c, e)).unwrap_or(ZERO12);
    let path_h = reg.path(&c, written_idx);
    let mut prev = reg_slot_opening(&c, &reg, written_idx - 1);
    if malice == RegMalice::ForgedPredecessorOpening {
        prev.leaf = word_of(0x5EED);
    }
    if malice == RegMalice::WrongSuccessor {
        assert_ne!(low.next_value, ZERO12, "WrongSuccessor precondition: the low leaf must have a real (non-+∞) successor");
    }
    let succ_value = if malice == RegMalice::WrongSuccessor { ZERO12 } else { low.next_value };
    let new_entry = Entry { chain_id, anchor_state: anchor_genesis, mono: 0, balance: 0, next_index: low.next_index, next_value: succ_value };
    let fold_b = make_fold_proof24(&dest_old, &leaf_hash(&c, &new_entry), &path_h, &bits_of(written_idx));
    let nonmem = make_real_nonmem_proof24(&low.chain_id, &chain_id, &low.next_value, low.next_index as u32);
    let regleaf_low = make_real_regleaf_proof24(&low);
    let regleaf_new = make_real_regleaf_proof24(&new_entry);
    let cidfold = make_real_chain_id_fold_proof24(&param_words);
    let pair_bundle = make_real_bridge_pair_proof24(&chain_id, &chain_id);
    let pair_v: [KoalaBear; 12] = core::array::from_fn(|i| pair_bundle.pis[24 + i]);
    let opfold_bundle = make_real_bridge_op_fold_proof24(&ZERO12, 5, 0, &pair_v, 0);
    (wrap_composed_register(&fold_a, &fold_b, &nonmem, &regleaf_low, &regleaf_low_spliced, &regleaf_new, &cidfold, &pair_bundle, &opfold_bundle, &prev),)
}
pub fn compose_register_wrong_index24() -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
) {
    compose_register_malicious24(RegMalice::WrongIndex)
}
pub fn compose_register_occupied_destination24(victim_idx: u64) -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
) {
    compose_register_malicious24(RegMalice::OccupiedDestination { victim_idx })
}

pub fn build_release_nullifier_side_from_splice(
    splice: &crate::bundle::NullSplice,
    chain_id: &[KoalaBear; 12],
    nf: &[KoalaBear; 12],
) -> SideWrapOut {
    use specie_prover::nullifier_w24::{nf_key, Leaf};
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let low = Leaf { v: splice.low.low_key, next_index: splice.low.low_next_index, next_value: splice.low.low_next_value };
    let v = nf_key(&c, chain_id, nf);
    build_release_null_wrap_core(&c, &low, splice.low.low_index, &splice.low.siblings, splice.new_index, &splice.new_siblings, &splice.prev, chain_id, nf, &v)
}

pub fn make_corrupt_release_nullifier_splice() {
    use specie_prover::nullifier_w24::Nullifier;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let mut q = Nullifier::seeded();
    let chain_id: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(0xC0DE + i as u32));
    let a: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(1000 + i as u32));
    let bb: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(5_000_000 + i as u32));
    q.insert(&c, &chain_id, &a).unwrap();
    q.insert(&c, &chain_id, &bb).unwrap();
    let nf: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(2000 + i as u32));
    let _ = build_release_nullifier_side_on_corrupt(&mut q, &chain_id, &nf, true);
}

pub fn make_one_composed_release_nullifier24() -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12], [KoalaBear; 12],
) {
    let chain_id: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(0xC0DE + i as u32));
    let nf: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(2000 + i as u32));
    let (wrap, old_root, new_root) = build_release_nullifier_side(&chain_id, &nf);
    (wrap, old_root, new_root, nf, chain_id)
}

pub fn build_release_debit_side(chain_id: &[KoalaBear; 12], net: u64) -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>,
) {
    use specie_prover::poseidon2_w24::Consts24 as C24;
    use specie_prover::registry_w24::{word_of, Registry};
    let _c = C24::frozen();
    let mut reg = Registry::seeded();
    reg.register(chain_id, &word_of(0x9931)).unwrap();
    reg.credit(chain_id, 210_000 + net).unwrap();
    build_release_debit_side_on(&mut reg, chain_id, net)
}

pub use crate::bundle::{null_slot_opening, reg_slot_opening};
type SideWrapOut = (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>,
);

fn build_release_debit_wrap_core(
    c: &specie_prover::poseidon2_w24::Consts24,
    e_old: &specie_prover::registry_w24::Entry,
    e_new: &specie_prover::registry_w24::Entry,
    sibs: &[specie_prover::poseidon2_w24::Word12],
    bits: &[bool],
    gross: u64,
) -> SideWrapOut {
    use specie_prover::air::registry_transition24 as rt;
    use specie_prover::registry_w24::leaf_hash;
    let leaf_old = leaf_hash(c, e_old);
    let leaf_new = leaf_hash(c, e_new);
    let (old_root, new_root) = rt::roots(c, &leaf_old, &leaf_new, sibs, bits);
    let fold_pis = rt::public_inputs(&leaf_old, &leaf_new, &old_root, &new_root, &bits);
    let fold_trace = rt::build_trace(c, &leaf_old, &leaf_new, sibs, bits);
    let fold_depth = fold_trace.height();
    let mut ch = Challenger2::new(SpeciePerm16);
    let fold_proof = prove(&make_config2(), &registry24_air(), &mut ch, fold_trace, &fold_pis);
    let fold_bundle = MembershipBundle { proof: fold_proof, pis: fold_pis, depth: fold_depth };
    let wrap = wrap_composed_debit(&fold_bundle, e_old, e_new, gross);
    (wrap, old_root.to_vec(), new_root.to_vec())
}

pub fn build_release_debit_side_on(reg: &mut specie_prover::registry_w24::Registry, chain_id: &[KoalaBear; 12], gross: u64) -> SideWrapOut {
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let idx = reg.index_of(chain_id).expect("chain_id must be registered before debit");
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = reg.leaves[&idx].clone();
    let path = reg.path(&c, idx);
    reg.debit(chain_id, gross).unwrap();
    let e_new = reg.leaves[&idx].clone();
    build_release_debit_wrap_core(&c, &e_old, &e_new, &path, &bits, gross)
}

#[cfg(feature = "test-seams")]
pub fn build_release_debit_side_credited_for_test(reg: &specie_prover::registry_w24::Registry, chain_id: &[KoalaBear; 12], gross: u64) -> SideWrapOut {
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let idx = reg.index_of(chain_id).expect("chain_id must be registered");
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = reg.leaves[&idx].clone();
    let path = reg.path(&c, idx);
    let mut e_new = e_old.clone();
    e_new.balance = e_old.balance.checked_add(gross).expect("forged credit overflows u64");
    let _forge = BalanceDirectionForge::set(false);
    build_release_debit_wrap_core(&c, &e_old, &e_new, &path, &bits, gross)
}

#[cfg(feature = "test-seams")]
pub fn build_release_debit_side_amount_decoupled_for_test(reg: &specie_prover::registry_w24::Registry, chain_id: &[KoalaBear; 12], gross: u64, under: u64) -> SideWrapOut {
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let idx = reg.index_of(chain_id).expect("chain_id must be registered");
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = reg.leaves[&idx].clone();
    let path = reg.path(&c, idx);
    let mut e_new = e_old.clone();
    e_new.balance = e_old.balance.checked_sub(gross - under).expect("forged under-debit underflows the entry");
    let _forge = BalanceAmountForge::set(gross - under);
    build_release_debit_wrap_core(&c, &e_old, &e_new, &path, &bits, gross)
}

pub fn build_release_debit_side_from_path(reg_path: &crate::bundle::RegPath, gross: u64) -> SideWrapOut {
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let idx = reg_path.index;
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = bundle_reg_entry_to_domain(&reg_path.entry);
    let mut e_new = e_old.clone();
    e_new.balance = e_new.balance.checked_sub(gross).expect("release debit underflow (reserve < gross)");
    build_release_debit_wrap_core(&c, &e_old, &e_new, &reg_path.siblings, &bits, gross)
}

/// Wraps the full release assembly, cross-welding the nullifier, debit and coin sides.
pub fn wrap_composed_release(
    null_wrap: &(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    debit_wrap: &(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    coin: &MembershipBundle, pair: &MembershipBundle, opfold: &MembershipBundle,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (co_d, co_p) = wrap_real_coin24(coin);
    let (pr_d, pr_p) = wrap_real_pair24(pair);
    let (of_d, of_p) = wrap_real_bof24(opfold);
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let nw = verify_pinned_component(&mut b, "nw", &null_wrap.0);
    let dw = verify_pinned_component(&mut b, "dw", &debit_wrap.0);
    let co = verify_pinned_component(&mut b, "co", &co_d);
    let pr = verify_pinned_component(&mut b, "pr", &pr_d);
    let of = verify_pinned_component(&mut b, "of", &of_d);
    for i in 0..12 {
        b.connect(co.public_inputs[24 + i], nw.public_inputs[24 + i]);
        b.connect(co.public_inputs[24 + i], pr.public_inputs[12 + i]);
        b.connect(co.public_inputs[36 + i], pr.public_inputs[i]);
        b.connect(pr.public_inputs[24 + i], of.public_inputs[14 + i]);
        b.connect(dw.public_inputs[24 + i], nw.public_inputs[36 + i]);
    }
    let four = b.constant(KoalaBear::from_canonical_u32(4));
    b.connect(of.public_inputs[12], four);
    let _ = b.split_le(co.public_inputs[0], 16);
    let _ = b.split_le(co.public_inputs[1], 16);
    let ffee = b.constant(KoalaBear::from_canonical_u32(specie_prover::state_machine::F_FEE as u32));
    let sum_lo = b.add(co.public_inputs[0], ffee);
    let bits = b.split_le(sum_lo, 17);
    let gross_lo = b.le_sum(bits[0..16].iter());
    b.connect(dw.public_inputs[36], gross_lo);
    let gross_hi = b.add(co.public_inputs[1], bits[16].target);
    b.connect(dw.public_inputs[37], gross_hi);
    for i in 0..24 { b.register_public_input(nw.public_inputs[i]); }
    for i in 0..24 { b.register_public_input(dw.public_inputs[i]); }
    for i in 0..12 { b.register_public_input(of.public_inputs[i]); }
    for i in 26..38 { b.register_public_input(of.public_inputs[i]); }
    finish_composition("wrap_composed_release", &b);
    let tb = Instant::now();
    let data = b.build::<C>();
    let build_s = tb.elapsed().as_secs_f64();
    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&nw, &null_wrap.1);
    pw.set_proof_with_pis_target(&dw, &debit_wrap.1);
    pw.set_proof_with_pis_target(&co, &co_p);
    pw.set_proof_with_pis_target(&pr, &pr_p);
    pw.set_proof_with_pis_target(&of, &of_p);
    let tp = Instant::now();
    let proof = data.prove(pw).expect("composed-release component must prove");
    let prove_s = tp.elapsed().as_secs_f64();
    let tv = Instant::now();
    data.verify(proof.clone()).expect("composed-release component must verify");
    let verify_s = tv.elapsed().as_secs_f64();
    log_bridge_subprofile("wrap_composed_release (NO burn)", data.common.degree_bits(), build_s, prove_s, verify_s);
    (data, proof)
}

/// Wraps the full release including the in-fold burn-proof verifier for bridge-in.
#[allow(clippy::too_many_arguments)]
pub fn wrap_composed_release_bridged(
    c24: &specie_prover::poseidon2_w24::Consts24,
    null_wrap: &(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    debit_wrap: &(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    coin: &MembershipBundle, pair: &MembershipBundle, opfold: &MembershipBundle,
    burn_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    burn_vo: &plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>,
    burn_proof: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    cfold_wrap: &(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
) -> Option<(
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
)> {
    use specie_prover::bridge_verify::{PI_AMOUNT, PI_CHAIN, PI_DEST, PI_NF};
    let (co_d, co_p) = wrap_real_coin24(coin);
    let (pr_d, pr_p) = wrap_real_pair24(pair);
    let (of_d, of_p) = wrap_real_bof24(opfold);
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let nw = verify_pinned_component(&mut b, "nw", &null_wrap.0);
    let dw = verify_pinned_component(&mut b, "dw", &debit_wrap.0);
    let co = verify_pinned_component(&mut b, "co", &co_d);
    let pr = verify_pinned_component(&mut b, "pr", &pr_d);
    let of = verify_pinned_component(&mut b, "of", &of_d);
    let bp_span0 = b.num_copy_constraints();
    let bp = b.add_virtual_proof_with_pis(burn_common);
    let bvd = b.add_virtual_verifier_data(burn_common.config.fri_config.cap_height);
    b.verify_proof::<C>(&bp, &bvd, burn_common);
    track_component(&b, "bp", &bp.public_inputs, bp_span0);
    let commit = c_vk_commit_field(&mut b, c24, &bvd);
    let cfp_span0 = b.num_copy_constraints();
    let cfp = b.add_virtual_proof_with_pis(&cfold_wrap.0.common);
    let cf_vd = b.constant_verifier_data::<C>(&cfold_wrap.0.verifier_only);
    b.verify_proof::<C>(&cfp, &cf_vd, &cfold_wrap.0.common);
    track_component(&b, "cfp", &cfp.public_inputs, cfp_span0);
    // ---- the ORIGINAL five-part release welds (identical to wrap_composed_release) ----
    for i in 0..12 {
        b.connect(co.public_inputs[24 + i], nw.public_inputs[24 + i]);
        b.connect(co.public_inputs[24 + i], pr.public_inputs[12 + i]);
        b.connect(co.public_inputs[36 + i], pr.public_inputs[i]);
        b.connect(pr.public_inputs[24 + i], of.public_inputs[14 + i]);
        b.connect(dw.public_inputs[24 + i], nw.public_inputs[36 + i]);
    }
    let four = b.constant(KoalaBear::from_canonical_u32(4));
    b.connect(of.public_inputs[12], four);
    let _ = b.split_le(co.public_inputs[0], 16);
    let _ = b.split_le(co.public_inputs[1], 16);
    let ffee = b.constant(KoalaBear::from_canonical_u32(specie_prover::state_machine::F_FEE as u32));
    let sum_lo = b.add(co.public_inputs[0], ffee);
    let bits = b.split_le(sum_lo, 17);
    let gross_lo = b.le_sum(bits[0..16].iter());
    b.connect(dw.public_inputs[36], gross_lo);
    let gross_hi = b.add(co.public_inputs[1], bits[16].target);
    b.connect(dw.public_inputs[37], gross_hi);
    let floor = b.constant(KoalaBear::from_canonical_u32(specie_prover::state_machine::FLOOR as u32));
    let two16 = b.constant(KoalaBear::from_canonical_u32(1u32 << 16));
    let lo_probe = b.add(co.public_inputs[0], two16);
    let lo_probe = b.sub(lo_probe, floor);
    let lo_bits = b.split_le(lo_probe, 17);
    let one = b.one();
    let borrow = b.sub(one, lo_bits[16].target);
    let hi = b.sub(co.public_inputs[1], borrow);
    let _ = b.split_le(hi, 16);
    let burn = crate::pi_view::BurnPIsView::of(&bp.public_inputs);
    let cfv = crate::pi_view::ChainIdFoldPIs::of(&cfp);
    let commit_w = crate::pi_view::Word::<crate::pi_view::role::VkCommit>::tagged(core::array::from_fn(|i| commit[i]));
    crate::pi_view::connect_word(&mut b, commit_w, cfv.release_vk_commit());
    crate::pi_view::connect_word(&mut b, cfv.chain_id(), burn.remote_chain_id());
    crate::pi_view::connect_word(&mut b, burn.anchored_head(), cfv.anchor_genesis());
    crate::pi_view::connect_word(&mut b, burn.burn_contract(), cfv.burn_contract());
    let coin_v = crate::pi_view::ReleaseCoinPIs::of(&co);
    crate::pi_view::connect_word(&mut b, burn.dest_owner(), coin_v.dest_owner());
    crate::pi_view::connect_word(&mut b, burn.nf(), coin_v.nf());
    let zero = b.zero();
    for i in 0..12 {
        b.connect(bp.public_inputs[PI_CHAIN + i], dw.public_inputs[24 + i]);
    }
    {
        let d_release = crate::pipeline::release_preproc_commitment();
        for (k, &limb) in d_release.iter().enumerate() {
            let want = b.constant(limb);
            b.connect(bp.public_inputs[specie_prover::bridge_verify::NUM_PIS + k], want);
        }
    }
    b.connect(bp.public_inputs[PI_AMOUNT], gross_lo);
    b.connect(bp.public_inputs[PI_AMOUNT + 1], gross_hi);
    for i in 2..12 {
        b.connect(bp.public_inputs[PI_AMOUNT + i], zero);
    }
    for i in 0..24 { b.register_public_input(nw.public_inputs[i]); }
    for i in 0..24 { b.register_public_input(dw.public_inputs[i]); }
    for i in 0..12 { b.register_public_input(of.public_inputs[i]); }
    for i in 26..38 { b.register_public_input(of.public_inputs[i]); }
    finish_composition("wrap_composed_release_bridged", &b);
    let tb = Instant::now();
    let data = b.build::<C>();
    let build_s = tb.elapsed().as_secs_f64();
    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&nw, &null_wrap.1);
    pw.set_proof_with_pis_target(&dw, &debit_wrap.1);
    pw.set_proof_with_pis_target(&co, &co_p);
    pw.set_proof_with_pis_target(&pr, &pr_p);
    pw.set_proof_with_pis_target(&of, &of_p);
    pw.set_proof_with_pis_target(&bp, burn_proof);
    pw.set_cap_target(&bvd.constants_sigmas_cap, &burn_vo.constants_sigmas_cap);
    pw.set_hash_target(bvd.circuit_digest, burn_vo.circuit_digest);
    pw.set_proof_with_pis_target(&cfp, &cfold_wrap.1);
    let tp = Instant::now();
    let proof = data.prove(pw).ok()?;
    let prove_s = tp.elapsed().as_secs_f64();
    let tv = Instant::now();
    data.verify(proof.clone()).ok()?;
    let verify_s = tv.elapsed().as_secs_f64();
    log_bridge_subprofile("wrap_composed_release_bridged", data.common.degree_bits(), build_s, prove_s, verify_s);
    Some((data, proof))
}

pub fn make_one_composed_release24() -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12],
) {
    use specie_prover::poseidon2_w24::ZERO12;
    let chain_id: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(0xC0DE + i as u32));
    let nf: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(2000 + i as u32));
    let dest: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(700 + i as u32));
    let net = 40_000u64;
    let bd_in = ZERO12;
    let (null_wrap, null_old, null_new) = build_release_nullifier_side(&chain_id, &nf);
    let (debit_wrap, reg_old, reg_new) = build_release_debit_side(&chain_id, net + specie_prover::state_machine::F_FEE);
    let coin_bundle = make_real_bridge_release_coin_proof24(net, &dest, &nf);
    let rc: [KoalaBear; 12] = core::array::from_fn(|i| coin_bundle.pis[36 + i]);
    let pair_bundle = make_real_bridge_pair_proof24(&rc, &nf);
    let pair_v: [KoalaBear; 12] = core::array::from_fn(|i| pair_bundle.pis[24 + i]);
    let opfold_bundle = make_real_bridge_op_fold_proof24(&bd_in, 4, 0, &pair_v, 0);
    let wrap = wrap_composed_release(&null_wrap, &debit_wrap, &coin_bundle, &pair_bundle, &opfold_bundle);
    let bd_out: [KoalaBear; 12] = core::array::from_fn(|i| wrap.1.public_inputs[60 + i]);
    (wrap, null_old, null_new, reg_old, reg_new, bd_out)
}

/// Builds the frozen burn-proof envelope common that release verification pins.
pub fn canonical_burn_common() -> plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO> {
    use specie_prover::bridge_verify::{expected_nf, BurnPIs};
    use specie_prover::poseidon2_w24::{Consts24 as C24, ZERO12};
    let c = C24::frozen();
    let pis = BurnPIs {
        remote_chain_id: ZERO12, anchored_head: ZERO12, burn_contract: ZERO12, amount: 1,
        dest_owner: ZERO12, nf: expected_nf(&c, &ZERO12, &ZERO12), burn_id: ZERO12,
    };
    wrap_real_burn(&make_burn_bundle(&pis)).0.common
}

pub fn make_one_composed_release24_bridged() -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12],
) {
    use specie_prover::bridge_register::chain_id_12;
    use specie_prover::bridge_verify::{expected_nf, BurnPIs};
    use specie_prover::poseidon2_w24::{Consts24 as C24, ZERO12};
    use specie_prover::registry_w24::{word_of, Registry};
    use specie_prover::nullifier_w24::Nullifier;
    let c = C24::frozen();
    let sample = |s: u32| -> [KoalaBear; 12] { core::array::from_fn(|i| KoalaBear::from_canonical_u32(s.wrapping_mul(0x9E37).wrapping_add(i as u32).wrapping_add(1))) };
    let (net, dest, burn_id) = (40_000u64, sample(0x2000), sample(0x7001));
    let vk_commit = wrap_vk_commit_field(&wrap_real_burn(&make_burn_bundle(&BurnPIs {
        remote_chain_id: sample(1), anchored_head: sample(2), burn_contract: sample(3), amount: 1, dest_owner: sample(4),
        nf: expected_nf(&c, &sample(1), &sample(6)), burn_id: sample(6),
    })).0);
    let param_words: [[KoalaBear; 12]; 5] = [sample(0x12), sample(0x13), sample(0x14), vk_commit, specie_prover::bridge_verify::conformant_cfg_word(100)];
    let chain_id = chain_id_12(&c, &param_words);
    let mut reg = Registry::seeded();
    reg.register(&chain_id, &param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS]).unwrap();
    reg.credit(&chain_id, 500_000).unwrap();
    let mut q = Nullifier::seeded();
    q.insert(&c, &chain_id, &word_of(0x11)).unwrap();
    q.insert(&c, &chain_id, &word_of(0x5_000_000)).unwrap();
    let gross = net + specie_prover::state_machine::F_FEE;
    let nf = expected_nf(&c, &chain_id, &burn_id);
    let (burn_d, burn_p) = wrap_real_burn(&make_burn_bundle(&BurnPIs {
        remote_chain_id: chain_id, anchored_head: param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS], burn_contract: param_words[specie_prover::tx_wire::pw::BURN_CONTRACT], amount: gross, dest_owner: dest, nf, burn_id,
    }));
    let cfold_wrap = wrap_real_cidfold24(&make_real_chain_id_fold_proof24(&param_words));
    let (null_wrap, null_old, null_new) = build_release_nullifier_side_on(&mut q, &chain_id, &nf);
    let (debit_wrap, reg_old, reg_new) = build_release_debit_side_on(&mut reg, &chain_id, gross);
    let coin_bundle = make_real_bridge_release_coin_proof24(net, &dest, &nf);
    let rc: [KoalaBear; 12] = core::array::from_fn(|i| coin_bundle.pis[36 + i]);
    let pair_bundle = make_real_bridge_pair_proof24(&rc, &nf);
    let pair_v: [KoalaBear; 12] = core::array::from_fn(|i| pair_bundle.pis[24 + i]);
    let opfold_bundle = make_real_bridge_op_fold_proof24(&ZERO12, 4, 0, &pair_v, 0);
    let wrap = wrap_composed_release_bridged(
        &c, &null_wrap, &debit_wrap, &coin_bundle, &pair_bundle, &opfold_bundle,
        &burn_d.common, &burn_d.verifier_only, &burn_p, &cfold_wrap,
    )
    .expect("sample composed-release bake must prove (infallible bootstrap — FoldProver::new stays panic-on-bug)");
    let bd_out: [KoalaBear; 12] = core::array::from_fn(|i| wrap.1.public_inputs[60 + i]);
    (wrap, null_old, null_new, reg_old, reg_new, bd_out)
}

#[allow(clippy::too_many_arguments)]
pub fn build_release_op_on_bridged(
    reg: &mut specie_prover::registry_w24::Registry, q: &mut specie_prover::nullifier_w24::Nullifier,
    chain_id: &[KoalaBear; 12], nf: &[KoalaBear; 12], net: u64, dest: &[KoalaBear; 12], bd_in: &[KoalaBear; 12],
    tx_index: u32, slot: u32,
    burn_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    burn_vo: &plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>,
    burn_proof: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    param_words: &[[KoalaBear; 12]; 5],
) -> Option<(
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12],
)> {
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let null_side = build_release_nullifier_side_on(q, chain_id, nf);
    let gross = net + specie_prover::state_machine::F_FEE;
    let debit_side = build_release_debit_side_on(reg, chain_id, gross);
    build_release_assemble_core(&c, null_side, debit_side, net, dest, nf, bd_in, tx_index, slot, burn_common, burn_vo, burn_proof, param_words)
}

type ReleaseOpOut = (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12],
);

#[allow(clippy::too_many_arguments)]
fn build_release_assemble_core(
    c: &specie_prover::poseidon2_w24::Consts24,
    null_side: SideWrapOut,
    debit_side: SideWrapOut,
    net: u64, dest: &[KoalaBear; 12], nf: &[KoalaBear; 12], bd_in: &[KoalaBear; 12], tx_index: u32,
    slot: u32,
    burn_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    burn_vo: &plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>,
    burn_proof: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    param_words: &[[KoalaBear; 12]; 5],
) -> Option<ReleaseOpOut> {
    let (null_wrap, null_old, null_new) = null_side;
    let (debit_wrap, reg_old, reg_new) = debit_side;
    let coin_bundle = make_real_bridge_release_coin_proof24(net, dest, nf);
    let rc: [KoalaBear; 12] = core::array::from_fn(|i| coin_bundle.pis[36 + i]);
    let pair_bundle = make_real_bridge_pair_proof24(&rc, nf);
    let pair_v: [KoalaBear; 12] = core::array::from_fn(|i| pair_bundle.pis[24 + i]);
    let opfold_bundle = make_real_bridge_op_fold_proof24(bd_in, 4, tx_index, &pair_v, slot);
    let cfold_wrap = wrap_real_cidfold24(&make_real_chain_id_fold_proof24(param_words));
    let wrap = wrap_composed_release_bridged(
        c, &null_wrap, &debit_wrap, &coin_bundle, &pair_bundle, &opfold_bundle,
        burn_common, burn_vo, burn_proof, &cfold_wrap,
    )?;
    let bd_out: [KoalaBear; 12] = core::array::from_fn(|i| wrap.1.public_inputs[60 + i]);
    Some((wrap, null_old, null_new, reg_old, reg_new, bd_out))
}

#[allow(clippy::too_many_arguments)]
pub fn build_release_op_from_witness(
    reg_path: &crate::bundle::RegPath,
    null_splice: &crate::bundle::NullSplice,
    chain_id: &[KoalaBear; 12], nf: &[KoalaBear; 12], net: u64, dest: &[KoalaBear; 12], bd_in: &[KoalaBear; 12],
    tx_index: u32, slot: u32,
    burn_common: &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO>,
    burn_vo: &plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>,
    burn_proof: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    param_words: &[[KoalaBear; 12]; 5],
) -> Option<ReleaseOpOut> {
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let gross = net + specie_prover::state_machine::F_FEE;
    if reg_path.entry.balance < gross { return None; }
    let null_side = build_release_nullifier_side_from_splice(null_splice, chain_id, nf);
    let debit_side = build_release_debit_side_from_path(reg_path, gross);
    build_release_assemble_core(&c, null_side, debit_side, net, dest, nf, bd_in, tx_index, slot, burn_common, burn_vo, burn_proof, param_words)
}

/// Wraps a composed bridge-register component: the full op-type-5 transition.
pub fn wrap_composed_register(
    fold_a: &MembershipBundle, fold_b: &MembershipBundle, nonmem: &MembershipBundle,
    regleaf_low: &MembershipBundle, regleaf_low_spliced: &MembershipBundle,
    regleaf_new: &MembershipBundle, cidfold: &MembershipBundle, pair: &MembershipBundle, opfold: &MembershipBundle,
    prev: &crate::bundle::SlotOpening,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let (fa_d, fa_p) = wrap_real_registry24(fold_a);
    let (fb_d, fb_p) = wrap_real_registry24(fold_b);
    let (no_d, no_p) = wrap_real_nonmem24(nonmem);
    let (rlo_d, rlo_p) = wrap_real_regleaf24(regleaf_low);
    let (rls_d, rls_p) = wrap_real_regleaf24(regleaf_low_spliced);
    let (rl_d, rl_p) = wrap_real_regleaf24(regleaf_new);
    let (cf_d, cf_p) = wrap_real_cidfold24(cidfold);
    let (pr_d, pr_p) = wrap_real_pair24(pair);
    let (of_d, of_p) = wrap_real_bof24(opfold);
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let fa = verify_pinned_component(&mut b, "fa", &fa_d);
    let fb = verify_pinned_component(&mut b, "fb", &fb_d);
    let no = verify_pinned_component(&mut b, "no", &no_d);
    let rlo = verify_pinned_component(&mut b, "rlo", &rlo_d);
    let rls = verify_pinned_component(&mut b, "rls", &rls_d);
    let rl = verify_pinned_component(&mut b, "rl", &rl_d);
    let cf = verify_pinned_component(&mut b, "cf", &cf_d);
    let pr = verify_pinned_component(&mut b, "pr", &pr_d);
    let of = verify_pinned_component(&mut b, "of", &of_d);
    for i in 0..12 {
        b.connect(fa.public_inputs[36 + i], fb.public_inputs[24 + i]);
        b.connect(rlo.public_inputs[43 + i], fa.public_inputs[i]);
        b.connect(no.public_inputs[12 + i], rlo.public_inputs[i]);
        b.connect(no.public_inputs[36 + i], rlo.public_inputs[30 + i]);
    }
    b.connect(no.public_inputs[48], rlo.public_inputs[42]);
    for i in 0..12 {
        b.connect(rl.public_inputs[43 + i], fb.public_inputs[12 + i]);
        b.connect(rl.public_inputs[i], no.public_inputs[24 + i]);
        b.connect(rl.public_inputs[i], pr.public_inputs[i]);
        b.connect(rl.public_inputs[i], pr.public_inputs[12 + i]);
        b.connect(pr.public_inputs[24 + i], of.public_inputs[14 + i]);
    }
    let five = b.constant(KoalaBear::from_canonical_u32(5));
    b.connect(of.public_inputs[12], five);
    let zero_slot = b.zero();
    b.connect(of.public_inputs[38], zero_slot);
    b.connect(of.public_inputs[39], zero_slot);
    for i in 0..30 { b.connect(rls.public_inputs[i], rlo.public_inputs[i]); }
    for i in 0..12 {
        b.connect(rls.public_inputs[43 + i], fa.public_inputs[12 + i]);
        b.connect(rls.public_inputs[30 + i], rl.public_inputs[i]);
    }
    for i in 0..12 {
        b.connect(cf.public_inputs[specie_prover::air::chain_id_fold24::CHAIN_ID_OFF + i], rl.public_inputs[i]);
        b.connect(cf.public_inputs[specie_prover::air::chain_id_fold24::ANCHOR_GENESIS_OFF + i], rl.public_inputs[12 + i]);
    }
    let zero = b.zero();
    for i in 24..30 { b.connect(rl.public_inputs[i], zero); }
    for i in 0..12 { b.connect(fb.public_inputs[i], zero); }
    b.connect(fb.public_inputs[specie_prover::air::registry_transition24::PI_INDEX], rls.public_inputs[42]);
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let prev_leaf_t: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    let prev_sibs_t: Vec<[Target; 12]> = (0..prev.siblings.len()).map(|_| core::array::from_fn(|_| b.add_virtual_target())).collect();
    let prev_root = crate::gadgets::c_slot_opening_root(&mut b, &c24, fb.public_inputs[specie_prover::air::registry_transition24::PI_INDEX], &prev_leaf_t, &prev_sibs_t);
    for i in 0..12 { b.connect(prev_root[i], fb.public_inputs[24 + i]); } // opening(index − 1) ∈ the prior root (allocation, register)
    let prev_all_zero = crate::gadgets::c_all_zero12(&mut b, &prev_leaf_t);
    b.assert_zero(prev_all_zero.target);                                // slot index − 1 is OCCUPIED (allocation, register)
    for i in 30..43 { b.connect(rl.public_inputs[i], rlo.public_inputs[i]); }
    for i in 24..36 { b.register_public_input(fa.public_inputs[i]); }
    for i in 36..48 { b.register_public_input(fb.public_inputs[i]); }
    for i in 0..12 { b.register_public_input(of.public_inputs[i]); }
    for i in 26..38 { b.register_public_input(of.public_inputs[i]); }
    for i in 0..12 { b.register_public_input(rl.public_inputs[i]); }
    finish_composition("wrap_composed_register", &b);
    let tb = Instant::now();
    let data = b.build::<C>();
    let build_s = tb.elapsed().as_secs_f64();
    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&fa, &fa_p);
    pw.set_proof_with_pis_target(&fb, &fb_p);
    pw.set_proof_with_pis_target(&no, &no_p);
    pw.set_proof_with_pis_target(&rlo, &rlo_p);
    pw.set_proof_with_pis_target(&rls, &rls_p);
    pw.set_proof_with_pis_target(&rl, &rl_p);
    pw.set_proof_with_pis_target(&cf, &cf_p);
    pw.set_proof_with_pis_target(&pr, &pr_p);
    pw.set_proof_with_pis_target(&of, &of_p);
    for i in 0..12 { pw.set_target(prev_leaf_t[i], prev.leaf[i]); }
    for (l, s) in prev.siblings.iter().enumerate() { for i in 0..12 { pw.set_target(prev_sibs_t[l][i], s[i]); } }
    let tp = Instant::now();
    let proof = data.prove(pw).expect("composed-register component must prove");
    let prove_s = tp.elapsed().as_secs_f64();
    let tv = Instant::now();
    data.verify(proof.clone()).expect("composed-register component must verify");
    let verify_s = tv.elapsed().as_secs_f64();
    log_bridge_subprofile("wrap_composed_register", data.common.degree_bits(), build_s, prove_s, verify_s);
    (data, proof)
}

pub fn make_one_composed_register24() -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12],
) {
    compose_register_scenario24(0, false, false)
}

pub fn compose_register_scenario24(new_bal: u64, corrupt_repoint: bool, corrupt_anchor: bool) -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12],
) {
    use specie_prover::bridge_register::chain_id_12;
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::{Consts24 as C24, ZERO12};
    use specie_prover::registry_w24::{leaf_hash, word_of, Entry, Registry};
    let c = C24::frozen();
    let mut reg = Registry::seeded();
    reg.register(&word_of(0x1000), &word_of(0x9931)).unwrap();
    reg.register(&word_of(0x9000), &word_of(0x9932)).unwrap();
    let anchor_genesis = word_of(0xA17C);
    let param_words: [[KoalaBear; 12]; 5] = [
        word_of(0x3333), anchor_genesis, word_of(0x4444), word_of(0x6666), specie_prover::bridge_verify::conformant_cfg_word(100),
    ];
    let chain_id = chain_id_12(&c, &param_words);
    let anchor = if corrupt_anchor { word_of(0xBAD) } else { anchor_genesis };
    let bits_of = |idx: u64| -> Vec<bool> { (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect() };
    let old_root = reg.root(&c);
    let low_idx = reg.low_leaf(&chain_id);
    let low = reg.leaves[&low_idx].clone();
    let new_idx = reg.h;
    let path_low = reg.path(&c, low_idx);
    let mut low_spliced = low.clone();
    low_spliced.next_index = new_idx;
    low_spliced.next_value = if corrupt_repoint { word_of(0xDEAD) } else { chain_id };
    let fold_a = make_fold_proof24(&leaf_hash(&c, &low), &leaf_hash(&c, &low_spliced), &path_low, &bits_of(low_idx));
    let regleaf_low_spliced = make_real_regleaf_proof24(&low_spliced);
    reg.leaves.insert(low_idx, low_spliced);
    let path_h = reg.path(&c, new_idx);
    let prev = reg_slot_opening(&c, &reg, new_idx - 1);
    let new_entry = Entry { chain_id, anchor_state: anchor, mono: 0, balance: new_bal, next_index: low.next_index, next_value: low.next_value };
    let fold_b = make_fold_proof24(&ZERO12, &leaf_hash(&c, &new_entry), &path_h, &bits_of(new_idx));
    reg.leaves.insert(new_idx, new_entry.clone());
    reg.h += 1;
    let new_root = reg.root(&c);
    let nonmem = make_real_nonmem_proof24(&low.chain_id, &chain_id, &low.next_value, low.next_index as u32);
    let regleaf_low = make_real_regleaf_proof24(&low);
    let regleaf_new = make_real_regleaf_proof24(&new_entry);
    let cidfold = make_real_chain_id_fold_proof24(&param_words);
    let pair_bundle = make_real_bridge_pair_proof24(&chain_id, &chain_id);
    let pair_v: [KoalaBear; 12] = core::array::from_fn(|i| pair_bundle.pis[24 + i]);
    let opfold_bundle = make_real_bridge_op_fold_proof24(&ZERO12, 5, 0, &pair_v, 0);
    let wrap = wrap_composed_register(&fold_a, &fold_b, &nonmem, &regleaf_low, &regleaf_low_spliced, &regleaf_new, &cidfold, &pair_bundle, &opfold_bundle, &prev);
    let bd_out: [KoalaBear; 12] = core::array::from_fn(|i| wrap.1.public_inputs[36 + i]);
    (wrap, old_root.to_vec(), new_root.to_vec(), bd_out)
}

pub fn build_register_op_on(
    reg: &mut specie_prover::registry_w24::Registry,
    param_words: &[[KoalaBear; 12]; 5],
    bd_in: &[KoalaBear; 12],
    tx_index: u32,
) -> Option<(
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12],
)> {
    build_register_op_on_with_opfold_slot(reg, param_words, bd_in, tx_index, 0)
}
pub fn build_register_op_on_with_opfold_slot(
    reg: &mut specie_prover::registry_w24::Registry,
    param_words: &[[KoalaBear; 12]; 5],
    bd_in: &[KoalaBear; 12],
    tx_index: u32,
    opfold_slot: u32,
) -> Option<(
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12],
)> {
    use specie_prover::bridge_register::chain_id_12;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    use specie_prover::registry_w24::Entry;
    let c = C24::frozen();
    let chain_id = chain_id_12(&c, param_words);
    if reg.contains(&chain_id) {
        return None;
    }
    let low_idx = reg.low_leaf(&chain_id);
    let low = reg.leaves[&low_idx].clone();
    let new_idx = reg.h;
    let path_low = reg.path(&c, low_idx);
    let mut low_spliced = low.clone();
    low_spliced.next_index = new_idx;
    low_spliced.next_value = chain_id;
    reg.leaves.insert(low_idx, low_spliced);
    let path_h = reg.path(&c, new_idx);
    let prev = reg_slot_opening(&c, reg, new_idx - 1);
    let new_entry = Entry {
        chain_id, anchor_state: param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS], mono: 0, balance: 0, next_index: low.next_index, next_value: low.next_value,
    };
    reg.leaves.insert(new_idx, new_entry.clone());
    reg.h += 1;
    Some(build_register_wrap_core_slot(&c, &low, low_idx, &path_low, new_idx, &path_h, &prev, param_words, bd_in, tx_index, opfold_slot))
}

fn build_register_wrap_core(
    c: &specie_prover::poseidon2_w24::Consts24,
    low: &specie_prover::registry_w24::Entry,
    low_idx: u64,
    path_low: &[specie_prover::poseidon2_w24::Word12],
    new_idx: u64,
    path_h: &[specie_prover::poseidon2_w24::Word12],
    prev: &crate::bundle::SlotOpening,
    param_words: &[[KoalaBear; 12]; 5],
    bd_in: &[KoalaBear; 12],
    tx_index: u32,
) -> OpWrapOut {
    build_register_wrap_core_slot(c, low, low_idx, path_low, new_idx, path_h, prev, param_words, bd_in, tx_index, 0)
}
#[allow(clippy::too_many_arguments)]
fn build_register_wrap_core_slot(
    c: &specie_prover::poseidon2_w24::Consts24,
    low: &specie_prover::registry_w24::Entry,
    low_idx: u64,
    path_low: &[specie_prover::poseidon2_w24::Word12],
    new_idx: u64,
    path_h: &[specie_prover::poseidon2_w24::Word12],
    prev: &crate::bundle::SlotOpening,
    param_words: &[[KoalaBear; 12]; 5],
    bd_in: &[KoalaBear; 12],
    tx_index: u32,
    opfold_slot: u32,
) -> OpWrapOut {
    use specie_prover::bridge_register::chain_id_12;
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::ZERO12;
    use specie_prover::registry_w24::{leaf_hash, Entry};
    let chain_id = chain_id_12(c, param_words);
    let bits_of = |idx: u64| -> Vec<bool> { (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect() };
    let mut low_spliced = low.clone();
    low_spliced.next_index = new_idx;
    low_spliced.next_value = chain_id;
    let fold_a = make_fold_proof24(&leaf_hash(c, low), &leaf_hash(c, &low_spliced), path_low, &bits_of(low_idx));
    let regleaf_low_spliced = make_real_regleaf_proof24(&low_spliced);
    let new_entry = Entry {
        chain_id, anchor_state: param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS], mono: 0, balance: 0, next_index: low.next_index, next_value: low.next_value,
    };
    let fold_b = make_fold_proof24(&ZERO12, &leaf_hash(c, &new_entry), path_h, &bits_of(new_idx));
    let nonmem = make_real_nonmem_proof24(&low.chain_id, &chain_id, &low.next_value, low.next_index as u32);
    let regleaf_low = make_real_regleaf_proof24(low);
    let regleaf_new = make_real_regleaf_proof24(&new_entry);
    let cidfold = make_real_chain_id_fold_proof24(param_words);
    let pair_bundle = make_real_bridge_pair_proof24(&chain_id, &chain_id);
    let pair_v: [KoalaBear; 12] = core::array::from_fn(|i| pair_bundle.pis[24 + i]);
    let opfold_bundle = make_real_bridge_op_fold_proof24(bd_in, 5, tx_index, &pair_v, opfold_slot);
    let wrap = wrap_composed_register(&fold_a, &fold_b, &nonmem, &regleaf_low, &regleaf_low_spliced, &regleaf_new, &cidfold, &pair_bundle, &opfold_bundle, prev);
    let bd_out: [KoalaBear; 12] = core::array::from_fn(|i| wrap.1.public_inputs[36 + i]);
    let old_root: Vec<KoalaBear> = fold_a.pis[24..36].to_vec();
    let new_root: Vec<KoalaBear> = fold_b.pis[36..48].to_vec();
    (wrap, old_root, new_root, bd_out)
}

pub fn build_register_op_from_splice(
    splice: &crate::bundle::RegSplice,
    param_words: &[[KoalaBear; 12]; 5],
    bd_in: &[KoalaBear; 12],
    tx_index: u32,
) -> OpWrapOut {
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let low = bundle_reg_entry_to_domain(&splice.low.entry);
    build_register_wrap_core(&c, &low, splice.low.index, &splice.low.siblings, splice.new_index, &splice.new_siblings, &splice.prev, param_words, bd_in, tx_index)
}

type OpWrapOut = (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12],
);

pub(crate) fn bundle_reg_entry_to_domain(e: &crate::bundle::RegEntry) -> specie_prover::registry_w24::Entry {
    specie_prover::registry_w24::Entry {
        chain_id: e.chain_id,
        anchor_state: e.anchor_state,
        mono: e.mono,
        balance: e.balance,
        next_index: e.next_index,
        next_value: e.next_value,
    }
}

fn build_lock_wrap_core(
    c: &specie_prover::poseidon2_w24::Consts24,
    e_old: &specie_prover::registry_w24::Entry,
    e_new: &specie_prover::registry_w24::Entry,
    sibs: &[specie_prover::poseidon2_w24::Word12],
    bits: &[bool],
    mint_selector: u32, dest: &[KoalaBear; 12], nonce: &[KoalaBear; 12], a_lock: u64, bd_in: &[KoalaBear; 12], tx_index: u32,
) -> OpWrapOut {
    build_lock_wrap_core_slot(c, e_old, e_new, sibs, bits, mint_selector, dest, nonce, a_lock, bd_in, tx_index, 0)
}
#[allow(clippy::too_many_arguments)]
fn build_lock_wrap_core_slot(
    c: &specie_prover::poseidon2_w24::Consts24,
    e_old: &specie_prover::registry_w24::Entry,
    e_new: &specie_prover::registry_w24::Entry,
    sibs: &[specie_prover::poseidon2_w24::Word12],
    bits: &[bool],
    mint_selector: u32, dest: &[KoalaBear; 12], nonce: &[KoalaBear; 12], a_lock: u64, bd_in: &[KoalaBear; 12], tx_index: u32,
    opfold_slot: u32,
) -> OpWrapOut {
    use specie_prover::air::registry_transition24 as rt;
    use specie_prover::registry_w24::leaf_hash;
    let leaf_old = leaf_hash(c, e_old);
    let leaf_new = leaf_hash(c, e_new);
    let (old_root, new_root) = rt::roots(c, &leaf_old, &leaf_new, sibs, bits);
    let fold_pis = rt::public_inputs(&leaf_old, &leaf_new, &old_root, &new_root, &bits);
    let fold_trace = rt::build_trace(c, &leaf_old, &leaf_new, sibs, bits);
    let fold_depth = fold_trace.height();
    let mut ch = Challenger2::new(SpeciePerm16);
    let fold_proof = prove(&make_config2(), &registry24_air(), &mut ch, fold_trace, &fold_pis);
    let fold_bundle = MembershipBundle { proof: fold_proof, pis: fold_pis, depth: fold_depth };
    let wrap = wrap_composed_lock_with_opfold_slot(&fold_bundle, e_old, e_new, a_lock, mint_selector, dest, nonce, bd_in, tx_index, opfold_slot);
    let bd_out: [KoalaBear; 12] = core::array::from_fn(|i| wrap.1.public_inputs[36 + i]);
    (wrap, old_root.to_vec(), new_root.to_vec(), bd_out)
}

#[allow(clippy::too_many_arguments)]
pub fn build_lock_op_on_with_opfold_slot(reg: &mut specie_prover::registry_w24::Registry, cid: &[KoalaBear; 12], mint_selector: u32, dest: &[KoalaBear; 12], nonce: &[KoalaBear; 12], a_lock: u64, bd_in: &[KoalaBear; 12], tx_index: u32, opfold_slot: u32) -> OpWrapOut {
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let idx = reg.index_of(cid).expect("cid must be registered before lock");
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = reg.leaves[&idx].clone();
    let path = reg.path(&c, idx);
    reg.credit(cid, a_lock).unwrap();
    let e_new = reg.leaves[&idx].clone();
    build_lock_wrap_core_slot(&c, &e_old, &e_new, &path, &bits, mint_selector, dest, nonce, a_lock, bd_in, tx_index, opfold_slot)
}

pub fn build_lock_op_on(reg: &mut specie_prover::registry_w24::Registry, cid: &[KoalaBear; 12], mint_selector: u32, dest: &[KoalaBear; 12], nonce: &[KoalaBear; 12], a_lock: u64, bd_in: &[KoalaBear; 12], tx_index: u32) -> OpWrapOut {
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let idx = reg.index_of(cid).expect("cid must be registered before lock");
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = reg.leaves[&idx].clone();
    let path = reg.path(&c, idx);
    reg.credit(cid, a_lock).unwrap();
    let e_new = reg.leaves[&idx].clone();
    build_lock_wrap_core(&c, &e_old, &e_new, &path, &bits, mint_selector, dest, nonce, a_lock, bd_in, tx_index)
}

#[cfg(feature = "test-seams")]
pub fn build_lock_op_debited_for_test(reg: &specie_prover::registry_w24::Registry, cid: &[KoalaBear; 12], mint_selector: u32, dest: &[KoalaBear; 12], nonce: &[KoalaBear; 12], a_lock: u64, bd_in: &[KoalaBear; 12], tx_index: u32) -> OpWrapOut {
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let idx = reg.index_of(cid).expect("cid must be registered before lock");
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = reg.leaves[&idx].clone();
    let path = reg.path(&c, idx);
    let mut e_new = e_old.clone();
    e_new.balance = e_old.balance.checked_sub(a_lock).expect("forged debit underflows the entry");
    let _forge = BalanceDirectionForge::set(true);
    build_lock_wrap_core(&c, &e_old, &e_new, &path, &bits, mint_selector, dest, nonce, a_lock, bd_in, tx_index)
}

#[cfg(feature = "test-seams")]
pub fn build_lock_op_wrong_chain_for_test(reg: &specie_prover::registry_w24::Registry, cid: &[KoalaBear; 12], mint_selector: u32, dest: &[KoalaBear; 12], nonce: &[KoalaBear; 12], a_lock: u64, bd_in: &[KoalaBear; 12], tx_index: u32, other_cid: &[KoalaBear; 12]) -> OpWrapOut {
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let idx = reg.index_of(cid).expect("cid must be registered before lock");
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = reg.leaves[&idx].clone();
    let path = reg.path(&c, idx);
    let mut e_new = e_old.clone();
    e_new.balance = e_old.balance.checked_add(a_lock).expect("credit overflows the entry");
    let _forge = MintChainForge::set(*other_cid);
    build_lock_wrap_core(&c, &e_old, &e_new, &path, &bits, mint_selector, dest, nonce, a_lock, bd_in, tx_index)
}

#[cfg(feature = "test-seams")]
pub fn build_lock_op_wrong_mint_for_test(reg: &specie_prover::registry_w24::Registry, cid: &[KoalaBear; 12], mint_selector: u32, dest: &[KoalaBear; 12], nonce: &[KoalaBear; 12], a_lock: u64, bd_in: &[KoalaBear; 12], tx_index: u32, other_mint: &[KoalaBear; 12]) -> OpWrapOut {
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let idx = reg.index_of(cid).expect("cid must be registered before lock");
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = reg.leaves[&idx].clone();
    let path = reg.path(&c, idx);
    let mut e_new = e_old.clone();
    e_new.balance = e_old.balance.checked_add(a_lock).expect("credit overflows the entry");
    let _forge = MintWordForge::set(*other_mint);
    build_lock_wrap_core(&c, &e_old, &e_new, &path, &bits, mint_selector, dest, nonce, a_lock, bd_in, tx_index)
}

#[cfg(feature = "test-seams")]
pub fn build_lock_op_overcredited_for_test(reg: &specie_prover::registry_w24::Registry, cid: &[KoalaBear; 12], mint_selector: u32, dest: &[KoalaBear; 12], nonce: &[KoalaBear; 12], a_lock: u64, over: u64, bd_in: &[KoalaBear; 12], tx_index: u32) -> OpWrapOut {
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let idx = reg.index_of(cid).expect("cid must be registered before lock");
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = reg.leaves[&idx].clone();
    let path = reg.path(&c, idx);
    let mut e_new = e_old.clone();
    e_new.balance = e_old.balance.checked_add(a_lock).and_then(|b| b.checked_add(over)).expect("forged over-credit overflows the entry");
    build_lock_wrap_core(&c, &e_old, &e_new, &path, &bits, mint_selector, dest, nonce, a_lock, bd_in, tx_index)
}

#[cfg(feature = "test-seams")]
pub fn build_lock_op_amount_decoupled_for_test(reg: &specie_prover::registry_w24::Registry, cid: &[KoalaBear; 12], mint_selector: u32, dest: &[KoalaBear; 12], nonce: &[KoalaBear; 12], a_lock: u64, over: u64, bd_in: &[KoalaBear; 12], tx_index: u32) -> OpWrapOut {
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let idx = reg.index_of(cid).expect("cid must be registered before lock");
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = reg.leaves[&idx].clone();
    let path = reg.path(&c, idx);
    let mut e_new = e_old.clone();
    e_new.balance = e_old.balance.checked_add(a_lock).and_then(|b| b.checked_add(over)).expect("forged over-credit overflows the entry");
    let _forge = BalanceAmountForge::set(a_lock + over);
    build_lock_wrap_core(&c, &e_old, &e_new, &path, &bits, mint_selector, dest, nonce, a_lock, bd_in, tx_index)
}

pub fn build_lock_op_from_path(
    reg_path: &crate::bundle::RegPath,
    mint_selector: u32, dest: &[KoalaBear; 12], nonce: &[KoalaBear; 12], a_lock: u64, bd_in: &[KoalaBear; 12], tx_index: u32,
) -> Option<OpWrapOut> {
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    let c = C24::frozen();
    let idx = reg_path.index;
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let e_old = bundle_reg_entry_to_domain(&reg_path.entry);
    let mut e_new = e_old.clone();
    e_new.balance = e_old.balance.checked_add(a_lock)?;
    Some(build_lock_wrap_core(&c, &e_old, &e_new, &reg_path.siblings, &bits, mint_selector, dest, nonce, a_lock, bd_in, tx_index))
}

pub fn build_release_op_on(
    reg: &mut specie_prover::registry_w24::Registry, q: &mut specie_prover::nullifier_w24::Nullifier,
    chain_id: &[KoalaBear; 12], nf: &[KoalaBear; 12], net: u64, dest: &[KoalaBear; 12], bd_in: &[KoalaBear; 12],
    tx_index: u32,
    slot: u32,
) -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12],
) {
    let (null_wrap, null_old, null_new) = build_release_nullifier_side_on(q, chain_id, nf);
    let gross = net + specie_prover::state_machine::F_FEE;
    let (debit_wrap, reg_old, reg_new) = build_release_debit_side_on(reg, chain_id, gross);
    let coin_bundle = make_real_bridge_release_coin_proof24(net, dest, nf);
    let rc: [KoalaBear; 12] = core::array::from_fn(|i| coin_bundle.pis[36 + i]);
    let pair_bundle = make_real_bridge_pair_proof24(&rc, nf);
    let pair_v: [KoalaBear; 12] = core::array::from_fn(|i| pair_bundle.pis[24 + i]);
    let opfold_bundle = make_real_bridge_op_fold_proof24(bd_in, 4, tx_index, &pair_v, slot);
    let wrap = wrap_composed_release(&null_wrap, &debit_wrap, &coin_bundle, &pair_bundle, &opfold_bundle);
    let bd_out: [KoalaBear; 12] = core::array::from_fn(|i| wrap.1.public_inputs[60 + i]);
    (wrap, null_old, null_new, reg_old, reg_new, bd_out)
}

/// Wraps the per-block bridge aggregate chaining the block's per-op components.
pub fn wrap_composed_bridge_aggregate(
    lock_wrap: &(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    release_wrap: &(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let lk = verify_pinned_component(&mut b, "lk", &lock_wrap.0);
    let rl = verify_pinned_component(&mut b, "rl", &release_wrap.0);
    for i in 0..12 {
        b.connect(lk.public_inputs[12 + i], rl.public_inputs[24 + i]);
        b.connect(lk.public_inputs[36 + i], rl.public_inputs[48 + i]);
    }
    for i in 0..12 { b.register_public_input(lk.public_inputs[i]); }
    for i in 0..12 { b.register_public_input(rl.public_inputs[i]); }
    for i in 36..48 { b.register_public_input(rl.public_inputs[i]); }
    for i in 12..24 { b.register_public_input(rl.public_inputs[i]); }
    for i in 24..36 { b.register_public_input(lk.public_inputs[i]); }
    for i in 60..72 { b.register_public_input(rl.public_inputs[i]); }
    finish_composition("wrap_composed_bridge_aggregate", &b);
    let data = b.build::<C>();
    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&lk, &lock_wrap.1);
    pw.set_proof_with_pis_target(&rl, &release_wrap.1);
    let proof = data.prove(pw).expect("composed-bridge-aggregate must prove");
    data.verify(proof.clone()).expect("composed-bridge-aggregate must verify");
    (data, proof)
}

pub fn make_one_composed_bridge_aggregate24() -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12],
) {
    use specie_prover::nullifier_w24::Nullifier;
    use specie_prover::poseidon2_w24::{Consts24 as C24, ZERO12};
    use specie_prover::registry_w24::{word_of, Registry};
    let c = C24::frozen();
    let chain_a = word_of(0x2718);
    let (lock_token, lock_dest, lock_nonce) = (7u32, word_of(0xD00D), word_of(0x0ADD));
    let nf: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(2000 + i as u32));
    let dest: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(700 + i as u32));
    let mut reg = Registry::seeded();
    reg.register(&chain_a, &word_of(0x9931)).unwrap();
    reg.credit(&chain_a, 210_000).unwrap();
    let mut q = Nullifier::seeded();
    let s1: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(1000 + i as u32));
    let s2: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(5_000_000 + i as u32));
    q.insert(&c, &chain_a, &s1).unwrap();
    q.insert(&c, &chain_a, &s2).unwrap();
    let (lock_wrap, reg_old, _lreg_new, _bd1) = build_lock_op_on(&mut reg, &chain_a, lock_token, &lock_dest, &lock_nonce, 25_000, &ZERO12, 0);
    let bd1: [KoalaBear; 12] = core::array::from_fn(|i| lock_wrap.1.public_inputs[36 + i]);
    let (release_wrap, null_old, null_new, _rreg_old, reg_new, bd_out) =
        build_release_op_on(&mut reg, &mut q, &chain_a, &nf, 40_000, &dest, &bd1, 1, 0);
    let agg = wrap_composed_bridge_aggregate(&lock_wrap, &release_wrap);
    (agg, reg_old, null_old, reg_new, null_new, bd_out)
}
pub fn make_composed_insert_chain24(n: usize) -> (Vec<(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>)>, Vec<KoalaBear>, Vec<KoalaBear>) {
    use specie_prover::nullifier_w24::{leaf_hash, leaf_hash_12, nf_key, Leaf, Nullifier, DEPTH};
    use specie_prover::poseidon2_w24::{Consts24 as C24, ZERO12};
    let c = C24::frozen();
    let cid: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(0xC0DE + i as u32));
    let bits_of = |idx: u64| -> Vec<bool> { (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect() };
    let mut q = Nullifier::seeded();
    let base_a: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(200 + i as u32));
    let base_b: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(900_000 + i as u32));
    q.insert(&c, &cid, &base_a).unwrap();
    q.insert(&c, &cid, &base_b).unwrap();
    let genesis = q.root(&c).to_vec();
    let mut wraps = Vec::with_capacity(n);
    let mut tip = genesis.clone();
    for k in 0..n {
        let nf: [KoalaBear; 12] = core::array::from_fn(|i| KoalaBear::from_canonical_u32(1000 + 100 * k as u32 + i as u32));
        let v = nf_key(&c, &cid, &nf);
        let old_root = q.root(&c);
        let low_idx = q.low_leaf(&v);
        let low = q.leaves[&low_idx].clone();
        let new_idx = q.h;
        let path_low = q.path(&c, low_idx);
        let bits_low = bits_of(low_idx);
        let low_spliced = Leaf { v: low.v, next_index: new_idx, next_value: v };
        let leaf_old_a = leaf_hash(&c, &low);
        let leaf_new_a = leaf_hash(&c, &low_spliced);
        let fold_a = make_fold_proof24(&leaf_old_a, &leaf_new_a, &path_low, &bits_low);
        q.leaves.insert(low_idx, low_spliced);
        let path_h = q.path(&c, new_idx);
        let bits_h = bits_of(new_idx);
        let new_leaf_entry = Leaf { v, next_index: low.next_index, next_value: low.next_value };
        let leaf_new_b = leaf_hash(&c, &new_leaf_entry);
        let fold_b = make_fold_proof24(&ZERO12, &leaf_new_b, &path_h, &bits_h);
        q.leaves.insert(new_idx, new_leaf_entry);
        q.h += 1;
        let nonmem = make_real_nonmem_proof24(&low.v, &v, &low.next_value, low.next_index as u32);
        assert_eq!(leaf_hash_12(&c, &low.v, &low.next_value, low.next_index as u32), leaf_old_a);
        wraps.push(wrap_composed_insert(&fold_a, &fold_b, &nonmem));
        tip = q.root(&c).to_vec();
        let _ = old_root;
    }
    (wraps, genesis, tip)
}

pub fn make_real_registry_chain24(n: usize) -> (Vec<MembershipBundle>, Vec<KoalaBear>, Vec<KoalaBear>) {
    use specie_prover::air::registry_transition24 as rt;
    use specie_prover::nullifier_w24::DEPTH;
    use specie_prover::poseidon2_w24::Consts24 as C24;
    use specie_prover::registry_w24::{leaf_hash, word_of, Registry};
    let c = C24::frozen();
    let mut reg = Registry::seeded();
    let cid = word_of(0x2718);
    let idx = reg.register(&cid, &word_of(0x9931)).unwrap();
    let bits: Vec<bool> = (0..DEPTH).map(|l| (idx >> l) & 1 == 1).collect();
    let genesis = reg.root(&c).to_vec();
    let config = make_config2();
    let air = registry24_air();
    let mut bundles = Vec::with_capacity(n);
    let mut tip = genesis.clone();
    for _ in 0..n {
        let leaf_old = leaf_hash(&c, &reg.leaves[&idx]);
        let old_root = reg.root(&c);
        let path = reg.path(&c, idx);
        reg.credit(&cid, 1000).unwrap();
        let new_root = reg.root(&c);
        let leaf_new = leaf_hash(&c, &reg.leaves[&idx]);
        let (o, nn) = rt::roots(&c, &leaf_old, &leaf_new, &path, &bits);
        assert_eq!(o, old_root, "registry old fold == root_prev");
        assert_eq!(nn, new_root, "registry new fold == root_next");
        let pis = rt::public_inputs(&leaf_old, &leaf_new, &old_root, &new_root, &bits);
        let trace = rt::build_trace(&c, &leaf_old, &leaf_new, &path, &bits);
        let depth = trace.height();
        let mut ch = Challenger2::new(SpeciePerm16);
        let proof = prove(&config, &air, &mut ch, trace, &pis);
        let mut chv = Challenger2::new(SpeciePerm16);
        verify(&config, &air, &mut chv, &proof, &pis).expect("chained registry transition verifies natively");
        tip = new_root.to_vec();
        bundles.push(MembershipBundle { proof, pis, depth });
    }
    (bundles, genesis, tip)
}

/// Everything the node-side ABI needs for one valid aggregate known-answer test.
pub struct AggregateKatFixture {
    pub vk_bytes: Vec<u8>,
    pub agg: Vec<u8>,
    pub tip_header: [u8; specie_prover::header::HEADER_LEN],
    pub height: u64,
    pub cum_work_be: [u8; 32],
    pub genesis_root: [u8; 48],
    pub genesis_id: [u8; 32],
    pub headers: Vec<[u8; specie_prover::header::HEADER_LEN]>,
    pub step_aggs: Vec<Vec<u8>>,
}
pub fn fixture_net_row(gid: &[u8; 32]) -> (usize, u32) {
    let rows: Vec<(u32, [u8; 32])> = crate::network_pins::genesis_network_table()
        .into_iter()
        .filter_map(|(n, h)| Some((n.network_id(), crate::network_pins::dehex(h?).try_into().unwrap())))
        .collect();
    let i = rows.iter().position(|(_, id)| id == gid).expect("the fixture's genesis must be a pinned row");
    (i, rows[i].0)
}

#[track_caller]
pub fn build_block_or_explain(
    prover: &mut crate::prove::FoldProver,
    header: &[u8; specie_prover::header::HEADER_LEN],
    body: &[u8],
    class: usize,
    what: &str,
) -> (
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, crate::config::C, { crate::config::D }, { crate::config::NHO }>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, crate::config::C, { crate::config::D }, { crate::config::NHO }>,
) {
    match prover.build_block_from_body(header, body, class) {
        Some(x) => x,
        None => panic!("{what}: the block build was REFUSED -> {:?}", crate::prove::take_last_refusal()),
    }
}

#[must_use]
pub fn fixture_trace_domain() -> crate::TraceDomainGuard {
    let gid = crate::network_pins::fixture_genesis_id();
    let net = crate::network_pins::network_of_genesis(&gid)
        .expect("a fixture genesis must be a pinned row — the fold decides the network from it in-circuit");
    crate::TraceDomainGuard::set(net, 1)
}

pub fn assert_fixture_chain_network(prover: &crate::FoldProver, blocks: &[MembershipBundle]) {
    use p3_field::PrimeField32;
    use specie_prover::air::block_tx24::PI_NETWORK;
    let want = prover.network();
    let gid = crate::network_pins::fixture_genesis_id();
    let pinned = crate::network_pins::network_of_genesis(&gid)
        .expect("a fixture genesis must be a pinned row — the fold decides the network from it in-circuit");
    assert_eq!(pinned, want, "the fixture genesis designates {pinned} but the prover folds for {want}");
    for (k, b) in blocks.iter().enumerate() {
        let got = b.pis[PI_NETWORK].as_canonical_u32() | (b.pis[PI_NETWORK + 1].as_canonical_u32() << 16);
        assert_eq!(
            got,
            want.network_id(),
            "fixture block {k} declares network_id {got} but the prover folds for {want} (network_id {}); \
             build the chain while holding `fixture_trace_domain()`",
            want.network_id(),
        );
    }
}

/// Builds the deterministic aggregate KAT fixture from a seeded chain with mined headers.
pub fn build_aggregate_kat_fixture() -> AggregateKatFixture {
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;
    use specie_prover::header::target_from_nbits;
    use specie_prover::mmr::{add_work, work_from_target};
    const RW: usize = 12;
    const GW: usize = 16;
    const NBLOCKS: usize = 2;
    let _dom = fixture_trace_domain();
    let (blocks, genesis, _tip) = make_real_block_chain24(NBLOCKS);
    let genesis_hdr = mine_canonicity_header([0u8; 32], word_bytes12_kb(&genesis), [0u8; 48], 1_000);
    let mut prev_id = crate::network_pins::live_genesis_id(true);
    let mut headers = Vec::with_capacity(NBLOCKS);
    for (k, bnd) in blocks.iter().enumerate() {
        let h = mine_canonicity_header(prev_id, word_bytes12_kb(&bnd.pis[12..24]), word_bytes12_kb(&bnd.pis[42..54]), k as u32);
        prev_id = h.id();
        headers.push(h);
    }
    let block_wraps: Vec<_> = blocks.iter().map(wrap_real_block_tx24).collect();
    let work_bundle = make_work24_bundle(HP_NBITS);
    let work_wrap = wrap_real_work24(&work_bundle);
    let (cyc, tgts) = derive_fold_fixed_point(&block_wraps[0].0.common, &work_wrap.0.common);
    let CycCanonDirectTargets { net_sel, network: _, condition, inner, block, block_vd, work, work_vd, pow_words, verifier_data_target, common: rec_common } = tgts;

    let set_step = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
        let (bd, bp) = &block_wraps[idx];
        pw.set_proof_with_pis_target(&block, bp);
        pw.set_cap_target(&block_vd.constants_sigmas_cap, &bd.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_vd.circuit_digest, bd.verifier_only.circuit_digest);
        let (wd, wp) = &work_wrap;
        pw.set_proof_with_pis_target(&work, wp);
        pw.set_cap_target(&work_vd.constants_sigmas_cap, &wd.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(work_vd.circuit_digest, wd.verifier_only.circuit_digest);
        {
            let (row, _) = fixture_net_row(&crate::network_pins::live_genesis_id(true));
            for (i, sel) in net_sel.iter().enumerate() { pw.set_bool_target(*sel, i == row); }
        }
        let words = headers[idx].pow_words().unwrap();
        for (i, wd12) in words.iter().enumerate() {
            for (k, &limb) in wd12.iter().enumerate() {
                pw.set_target(pow_words[i * 12 + k], limb);
            }
        }
    };
    let fixture_gid = crate::network_pins::live_genesis_id(true);
    let gid_groups = id_groups_kb(&fixture_gid);
    let (_net_row, net_id) = fixture_net_row(&fixture_gid);
    let bf_off = 2 * RW + 3 * GW + 1;
    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(
        &rec_common, &cyc.verifier_only,
        (0..RW).map(|i| (i, genesis[i])).chain((0..GW).map(|g| (2 * RW + g, gid_groups[g])))
            .chain(std::iter::once((bf_off, KoalaBear::from_canonical_u64(specie_prover::state_machine::BASE_FEE_GENESIS))))
            .chain((0..crate::canonicity::NET_LIMBS).map(|l| {
                let v = if l == 0 { net_id & 0xffff } else { net_id >> 16 };
                (crate::canonicity::NET_OFF_DIRECT + l, KoalaBear::from_canonical_u32(v))
            }))
            .collect(),
    ));
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    set_step(&mut pw, 0);
    let mut proof = cyc.prove(pw).expect("KAT base fold must prove");
    check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
    let mut step_aggs = vec![encode_aggregate(&proof)];
    for idx in 1..NBLOCKS {
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target(&inner, &proof);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_step(&mut pw, idx);
        proof = cyc.prove(pw).expect("KAT fold step must prove");
        step_aggs.push(encode_aggregate(&proof));
    }
    cyc.verify(proof.clone()).expect("KAT aggregate must verify");

    let target = target_from_nbits(HP_NBITS).unwrap();
    let per_block_work = work_from_target(&target);
    let mut cum = [0u8; 32];
    for _ in 0..NBLOCKS { cum = add_work(&cum, &per_block_work); }

    AggregateKatFixture {
        vk_bytes: fold_verifier_bytes(&cyc),
        agg: encode_aggregate(&proof),
        tip_header: headers.last().unwrap().serialize(),
        height: NBLOCKS as u64,
        cum_work_be: cum,
        genesis_root: word_bytes12_kb(&genesis),
        genesis_id: crate::network_pins::live_genesis_id(true),
        headers: std::iter::once(genesis_hdr.serialize()).chain(headers.iter().map(|h| h.serialize())).collect(),
        step_aggs,
    }
}

pub fn build_aggregate_kat_fixture_classed() -> AggregateKatFixture {
    build_aggregate_kat_fixture_classed_depth(specie_prover::ring_w24::RING_DEPTH)
}

pub fn build_aggregate_kat_fixture_classed_depth(ring_depth: usize) -> AggregateKatFixture {
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;
    use specie_prover::header::target_from_nbits;
    use specie_prover::mmr::{add_work, work_from_target};
    const RW: usize = 12;
    const GW: usize = 16;
    const NBLOCKS: usize = 2;
    let _dom = fixture_trace_domain();

    let classes = SIG_CLASSES;
    let mut class_commons = Vec::with_capacity(classes.len());
    let mut block_wrap_vds = Vec::with_capacity(classes.len());
    let mut class_sample_proofs = Vec::with_capacity(classes.len());
    let mut canonical_preproc: Vec<[p3_koala_bear::KoalaBear; 8]> = Vec::with_capacity(classes.len());
    for &segs in &classes {
        let (blocks, _g, _t) = make_real_wots_chain24_ntx(1, class_ntx(segs));
        canonical_preproc.push(blocks[0].proof.commitments.preprocessed.into());
        let (d, p) = wrap_wots_class(segs, &blocks[0]);
        class_commons.push(d.common.clone());
        block_wrap_vds.push(d.verifier_only.clone());
        class_sample_proofs.push(p);
    }
    let work_bundle = make_work24_bundle(HP_NBITS);
    let (work_data, _work_proof) = wrap_real_work24(&work_bundle);
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let (ring_data, _rs, ring_canonical_preproc) = {
        let sample_leaf: specie_prover::poseidon2_w24::Word12 = core::array::from_fn(|i| specie_prover::poseidon2::F::new(i as u32 + 1));
        let (rb, _q) = crate::prove::ring_wrap_bundle(&c24, &specie_prover::ring_w24::CoinbaseRing::new_with_depth(c24.clone(), ring_depth), core::slice::from_ref(&sample_leaf), 0);
        let rcp: [p3_koala_bear::KoalaBear; 8] = rb.proof.commitments.preprocessed.into();
        let (rd, rs) = wrap_real_ring24(&rb);
        (rd, rs, rcp)
    };
    let class_set = ClassSet { block_wrap_vds, work_wrap_vd: work_data.verifier_only.clone(), ring_wrap_vd: ring_data.verifier_only.clone(), canonical_preproc, ring_canonical_preproc };

    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c24);
    let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
    let uniform_bridge = crate::pipeline::bridge_block_compressed_circuit();
    let dummy_bridge_agg = crate::pipeline::dummy_bridge_block_compressed_proof();
    let bridge = crate::canonicity::BridgeClassedInputs {
        agg_common: &uniform_bridge.data.common,
        agg_vd: &uniform_bridge.data.verifier_only,
        reg_genesis,
        null_genesis,
    };
    let native_br = specie_prover::hash::bridge_root_12(&c24, &reg_genesis, &null_genesis, &specie_prover::poseidon2_w24::ZERO12);
    let br_bytes = word_bytes12_kb(&native_br);

    let (cyc, tgts) = derive_fold_fixed_point_classed(&class_commons, &work_data.common, &ring_data.common, &class_set, ring_depth, Some(&bridge));
    let CycCanonClassedTargets { condition, inner, bridge_agg, ring, q_initial: _q_initial, class_sel, net_sel, network: _, class_blocks, work, pow_words, verifier_data_target, common: rec_common } = tgts;
    let agg_t = bridge_agg.expect("Some(bridge) ⇒ bridge_agg target");
    let bf_inner_off = (2 * RW + 3 * GW + 1) + 6 * RW;

    let n_txs = [class_ntx(128), class_ntx(128)];
    let (blocks, genesis, _tip) = make_real_wots_chain24_mixed(&n_txs);
    let genesis_hdr = mine_canonicity_header([0u8; 32], word_bytes12_kb(&genesis), [0u8; 48], 1_000);
    let block_wraps: Vec<_> = blocks.iter().map(|b| wrap_wots_class(128, b)).collect();
    let mut prev_id = crate::network_pins::live_genesis_id(true);
    let mut headers = Vec::with_capacity(NBLOCKS);
    let mut kat_ring = specie_prover::ring_w24::CoinbaseRing::new_with_depth(c24.clone(), ring_depth);
    let mut ring_wraps = Vec::with_capacity(NBLOCKS);
    let mut ring_paths = Vec::with_capacity(NBLOCKS);
    for (k, bnd) in blocks.iter().enumerate() {
        let ccb: specie_prover::poseidon2_w24::Word12 = core::array::from_fn(|i| bnd.pis[2 * RW + 2 + i]);
        let hh = (k + 1) as u64;
        let (rb, q_new) = crate::prove::ring_wrap_bundle(&c24, &kat_ring, core::slice::from_ref(&ccb), hh);
        ring_wraps.push(wrap_real_ring24(&rb).1);
        let kat_slot = kat_ring.slot_of(hh);
        ring_paths.push(kat_ring.path(kat_slot));
        kat_ring.push(kat_slot, core::slice::from_ref(&ccb));
        assert_eq!(kat_ring.root().to_vec(), q_new.to_vec(), "KAT ring threads");
        let h = crate::pipeline::mine_canonicity_header_ring_bridge(prev_id, word_bytes12_kb(&bnd.pis[12..24]), word_bytes12_kb(&q_new), word_bytes12_kb(&bnd.pis[42..54]), br_bytes, k as u32);
        prev_id = h.id();
        headers.push(h);
    }

    let set_step = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
        for (i, s) in class_sel.iter().enumerate() {
            pw.set_bool_target(*s, i == 0);
        }
        for (i, s) in net_sel.iter().enumerate() {
            let (row, _) = fixture_net_row(&crate::network_pins::live_genesis_id(true));
            pw.set_bool_target(*s, i == row);
        }
        pw.set_proof_with_pis_target(&class_blocks[0], &block_wraps[idx].1);
        let words = headers[idx].pow_words().unwrap();
        crate::fold_core::set_work_witness(pw, &work, crate::fold_core::nbits_from_pow_words(&words));
        crate::fold_core::set_ring_witness(pw, &ring, &ring_wraps[idx].public_inputs, &ring_paths[idx]);
        pw.set_proof_with_pis_target(&agg_t, dummy_bridge_agg);
        for (i, wd12) in words.iter().enumerate() {
            for (k, &limb) in wd12.iter().enumerate() {
                pw.set_target(pow_words[i * 12 + k], limb);
            }
        }
    };

    let fixture_gid = crate::network_pins::live_genesis_id(true);
    let gid_groups = id_groups_kb(&fixture_gid);
    let (_net_row, net_id) = fixture_net_row(&fixture_gid);
    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    let q_genesis = specie_prover::ring_w24::q_genesis_at(&c24, ring_depth);
    let qi_off = 2 * RW + 3 * GW + 1;
    pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(
        &rec_common, &cyc.verifier_only,
        (0..RW).map(|i| (i, genesis[i]))
            .chain((0..GW).map(|g| (2 * RW + g, gid_groups[g])))
            .chain((0..RW).map(|i| (qi_off + i, q_genesis[i])))
            .chain((0..RW).map(|i| (qi_off + 2 * RW + i, reg_genesis[i])))
            .chain((0..RW).map(|i| (qi_off + 4 * RW + i, null_genesis[i])))
            .chain(std::iter::once((bf_inner_off, KoalaBear::from_canonical_u64(specie_prover::state_machine::BASE_FEE_GENESIS))))
            .chain((0..crate::canonicity::NET_LIMBS).map(|l| {
                let v = if l == 0 { net_id & 0xffff } else { net_id >> 16 };
                (crate::canonicity::NET_OFF_CLASSED + l, KoalaBear::from_canonical_u32(v))
            }))
            .collect(),
    ));
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    set_step(&mut pw, 0);
    let mut proof = cyc.prove(pw).expect("classed KAT base fold must prove");
    check_cyclic_proof_verifier_data(&proof, &cyc.verifier_only, &cyc.common).unwrap();
    let mut step_aggs = vec![encode_aggregate(&proof)];
    for idx in 1..NBLOCKS {
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target(&inner, &proof);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_step(&mut pw, idx);
        proof = cyc.prove(pw).expect("classed KAT fold step must prove");
        step_aggs.push(encode_aggregate(&proof));
    }
    cyc.verify(proof.clone()).expect("classed KAT aggregate must verify");

    let target = target_from_nbits(HP_NBITS).unwrap();
    let per_block_work = work_from_target(&target);
    let mut cum = [0u8; 32];
    for _ in 0..NBLOCKS { cum = add_work(&cum, &per_block_work); }

    AggregateKatFixture {
        vk_bytes: fold_verifier_bytes(&cyc),
        agg: encode_aggregate(&proof),
        tip_header: headers.last().unwrap().serialize(),
        height: NBLOCKS as u64,
        cum_work_be: cum,
        genesis_root: word_bytes12_kb(&genesis),
        genesis_id: crate::network_pins::live_genesis_id(true),
        headers: std::iter::once(genesis_hdr.serialize()).chain(headers.iter().map(|h| h.serialize())).collect(),
        step_aggs,
    }
}

/// Owner root and signature material for building a signed XMSS spend in tests.
pub struct XmssFixture {
    pub owner: specie_prover::poseidon2_w24::Word12,
    pub auth: Vec<specie_prover::poseidon2_w24::Word12>,
    pub leaf_index: u32,
    pub kp_tree: specie_prover::xmss_w24::KpSeed,
}

pub fn xmss_fixture_owner(
    c: &specie_prover::poseidon2_w24::Consts24,
    wots_key: &specie_prover::wots_w24::Keypair,
    leaf_index: u32,
    mut next_word: impl FnMut() -> specie_prover::poseidon2_w24::Word12,
    kp_tree: specie_prover::xmss_w24::KpSeed,
) -> XmssFixture {
    use specie_prover::xmss_w24::H;
    let auth: Vec<specie_prover::poseidon2_w24::Word12> = (0..H).map(|_| next_word()).collect();
    let leaf_index = leaf_index & ((1u32 << H) - 1);
    let leaf = wots_key.owner;
    let owner =
        specie_prover::air::block_wots24::xmss_root_from_leaf(c, &leaf, leaf_index, &kp_tree, &auth);
    XmssFixture { owner, auth, leaf_index, kp_tree }
}

pub fn xmss_fixture_sig(
    c: &specie_prover::poseidon2_w24::Consts24,
    fx: &XmssFixture,
    wots_key: &specie_prover::wots_w24::Keypair,
    digits: &[u32; specie_prover::wots_w24::CHAINS],
) -> Vec<u8> {
    specie_prover::xmss_sig::serialize(&specie_prover::xmss_sig::XmssSignature {
        wots: specie_prover::wots_w24::sign(c, wots_key, digits),
        auth: fx.auth.clone(),
        leaf_index: fx.leaf_index,
        kp_tree: fx.kp_tree,
    })
}

/// Dependency-free deterministic splitmix64 random number generator.
pub struct Sm(pub u64);
impl Sm {
    pub fn u32(&mut self) -> u32 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        (z ^ (z >> 31)) as u32
    }
    pub fn word(&mut self) -> specie_prover::poseidon2_w24::Word12 {
        core::array::from_fn(|_| specie_prover::poseidon2::F::new(self.u32()))
    }
}

/// Builds a one-input, one-output signed spend together with its genesis coin.
pub fn signed_spend(
    c: &specie_prover::poseidon2_w24::Consts24,
    r: &mut Sm,
    a_in: u64,
    a_out: u64,
    mk: impl FnOnce(
        specie_prover::poseidon2_w24::Word12,
        specie_prover::tx_wire::WireInput,
        specie_prover::tx_wire::WireOutput,
    ) -> specie_prover::tx_wire::WireTx,
) -> (specie_prover::poseidon2_w24::Word12, specie_prover::tx_wire::WireTx) {
    use specie_prover::hash::commitment_of_12;
    use specie_prover::poseidon2::F;
    use specie_prover::poseidon2_w24::Word12;
    use specie_prover::tx_wire::{dig, WireInput, WireOutput};
    use specie_prover::wots_w24::{keygen, Keypair, CHAINS, KP};
    let sk: [Word12; CHAINS] = core::array::from_fn(|_| r.word());
    let kp: [F; KP] = core::array::from_fn(|_| F::new(r.u32()));
    let key: Keypair = keygen(c, sk, kp);
    let kp_tree: specie_prover::xmss_w24::KpSeed = core::array::from_fn(|_| F::new(r.u32()));
    let fx = xmss_fixture_owner(c, &key, r.u32(), || r.word(), kp_tree);
    let owner = fx.owner;
    let in_salt = r.word();
    let coin = commitment_of_12(c, a_in, &owner, &in_salt);
    let inp = WireInput { amount: a_in, owner, salt: in_salt, idx: 0, sig: vec![0u8; 0] };
    let out = WireOutput { amount: a_out, owner: r.word(), salt: r.word(), idx: 0 };
    let mut tx = mk(owner, inp, out);
    let d = dig(c, &tx, specie_prover::signing_domain::trace_signing_domain()).expect("dig(tx)");
    if std::env::var("FOLD_BUILD_WHY").is_ok() {
        eprintln!("FOLD_BUILD_WHY: signing            domain={:?} a_in={} a_out={} dig[0..3]={:?}",
            specie_prover::signing_domain::trace_signing_domain(), a_in, a_out, &d[..3]);
    }
    let digits = specie_prover::digest_w24::message_digits(c, &d);
    tx.inputs[0].sig = xmss_fixture_sig(c, &fx, &key, &digits);
    (coin, tx)
}

pub fn wrap_bridge_root_from_aggregate(
    agg: &(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let p = verify_pinned_component(&mut b, "p", &agg.0);
    let reg_new: [Target; 12] = core::array::from_fn(|i| p.public_inputs[24 + i]);
    let null_new: [Target; 12] = core::array::from_fn(|i| p.public_inputs[36 + i]);
    let bd_out: [Target; 12] = core::array::from_fn(|i| p.public_inputs[60 + i]);
    let br = crate::gadgets::c_bridge_root(&mut b, &c24, &reg_new, &null_new, &bd_out);
    for i in 0..12 { b.register_public_input(br[i]); }
    for i in 60..72 { b.register_public_input(p.public_inputs[i]); }
    finish_composition("wrap_bridge_root_from_aggregate", &b);
    let data = b.build::<C>();
    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&p, &agg.1);
    let proof = data.prove(pw).expect("bridge-root-from-aggregate must prove");
    data.verify(proof.clone()).expect("bridge-root-from-aggregate must verify");
    (data, proof)
}

/// A verified sample: verifier data plus its proof, without the proving key.
pub type VerifierSample = (plonky2::plonk::circuit_data::VerifierCircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>);

pub fn verifier_sample((data, proof): (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>)) -> VerifierSample {
    (plonky2::plonk::circuit_data::VerifierCircuitData { common: data.common, verifier_only: data.verifier_only }, proof)
}

/// Exposes a sample's verifier description and proof.
pub trait OpSample {
    fn verifier_and_proof(&self) -> (plonky2::plonk::circuit_data::VerifierCircuitData<KoalaBear, C, D, NHO>, &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>);
}
impl OpSample for (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>) {
    fn verifier_and_proof(&self) -> (plonky2::plonk::circuit_data::VerifierCircuitData<KoalaBear, C, D, NHO>, &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>) {
        (self.0.verifier_data(), &self.1)
    }
}
impl OpSample for VerifierSample {
    fn verifier_and_proof(&self) -> (plonky2::plonk::circuit_data::VerifierCircuitData<KoalaBear, C, D, NHO>, &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>) {
        (self.0.clone(), &self.1)
    }
}

/// Wraps the shape-agnostic uniform op slot: one fixed circuit that applies any bridge op.
pub fn wrap_uniform_op(
    lock: &impl OpSample,
    release: &impl OpSample,
    register: &impl OpSample,
    sel: usize,
    op_proof: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    reg_in: &[KoalaBear; 12], null_in: &[KoalaBear; 12], bd_in: &[KoalaBear; 12],
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let lock = lock.verifier_and_proof();
    let release = release.verifier_and_proof();
    let register = register.verifier_and_proof();
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut pw = PartialWitness::<KoalaBear>::new();
    let reg_in_t: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    let null_in_t: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    let bd_in_t: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    for i in 0..12 {
        pw.set_target(reg_in_t[i], reg_in[i]);
        pw.set_target(null_in_t[i], null_in[i]);
        pw.set_target(bd_in_t[i], bd_in[i]);
    }
    for i in 0..12 { b.register_public_input(reg_in_t[i]); }
    for i in 0..12 { b.register_public_input(null_in_t[i]); }
    for i in 0..12 { b.register_public_input(bd_in_t[i]); }
    let s: [BoolTarget; 4] = core::array::from_fn(|_| b.add_virtual_bool_target_safe());
    let mut ssum = b.zero();
    for k in 0..4 { ssum = b.add(ssum, s[k].target); }
    let one = b.one();
    b.connect(ssum, one);
    for k in 0..4 { pw.set_bool_target(s[k], k == sel); }
    let lk_span0 = b.num_copy_constraints();
    let lk_p = b.add_virtual_proof_with_pis(&lock.0.common);
    let lk_vd = b.constant_verifier_data::<C>(&lock.0.verifier_only);
    b.verify_proof::<C>(&lk_p, &lk_vd, &lock.0.common);
    track_component(&b, "lk_p", &lk_p.public_inputs, lk_span0);
    let rl_span0 = b.num_copy_constraints();
    let rl_p = b.add_virtual_proof_with_pis(&release.0.common);
    let rl_vd = b.constant_verifier_data::<C>(&release.0.verifier_only);
    b.verify_proof::<C>(&rl_p, &rl_vd, &release.0.common);
    track_component(&b, "rl_p", &rl_p.public_inputs, rl_span0);
    let rg_span0 = b.num_copy_constraints();
    let rg_p = b.add_virtual_proof_with_pis(&register.0.common);
    let rg_vd = b.constant_verifier_data::<C>(&register.0.verifier_only);
    b.verify_proof::<C>(&rg_p, &rg_vd, &register.0.common);
    track_component(&b, "rg_p", &rg_p.public_inputs, rg_span0);
    let weld = |b: &mut CircuitBuilder<KoalaBear, D, NHO>, sel: Target, a: Target, c: Target| {
        let d = b.sub(a, c);
        let sd = b.mul(sel, d);
        b.assert_zero(sd);
    };
    for i in 0..12 {
        weld(&mut b, s[0].target, lk_p.public_inputs[i], reg_in_t[i]);
        weld(&mut b, s[0].target, lk_p.public_inputs[24 + i], bd_in_t[i]);
        weld(&mut b, s[1].target, rl_p.public_inputs[24 + i], reg_in_t[i]);
        weld(&mut b, s[1].target, rl_p.public_inputs[i], null_in_t[i]);
        weld(&mut b, s[1].target, rl_p.public_inputs[48 + i], bd_in_t[i]);
        weld(&mut b, s[2].target, rg_p.public_inputs[i], reg_in_t[i]);
        weld(&mut b, s[2].target, rg_p.public_inputs[24 + i], bd_in_t[i]);
    }
    for i in 0..12 {
        let mut r = b.mul(s[0].target, lk_p.public_inputs[12 + i]);
        r = b.mul_add(s[1].target, rl_p.public_inputs[36 + i], r);
        r = b.mul_add(s[2].target, rg_p.public_inputs[12 + i], r);
        r = b.mul_add(s[3].target, reg_in_t[i], r);
        b.register_public_input(r);
    }
    for i in 0..12 {
        let keep = b.sub(one, s[1].target);
        let mut n = b.mul(s[1].target, rl_p.public_inputs[12 + i]);
        n = b.mul_add(keep, null_in_t[i], n);
        b.register_public_input(n);
    }
    for i in 0..12 {
        let mut d = b.mul(s[0].target, lk_p.public_inputs[36 + i]);
        d = b.mul_add(s[1].target, rl_p.public_inputs[60 + i], d);
        d = b.mul_add(s[2].target, rg_p.public_inputs[36 + i], d);
        d = b.mul_add(s[3].target, bd_in_t[i], d);
        b.register_public_input(d);
    }
    pw.set_proof_with_pis_target(&lk_p, if sel == 0 { op_proof } else { &lock.1 });
    pw.set_proof_with_pis_target(&rl_p, if sel == 1 { op_proof } else { &release.1 });
    pw.set_proof_with_pis_target(&rg_p, if sel == 2 { op_proof } else { &register.1 });
    finish_composition("wrap_uniform_op", &b);
    let tb = Instant::now();
    let data = b.build::<C>();
    let build_s = tb.elapsed().as_secs_f64();
    let tp = Instant::now();
    let proof = data.prove(pw).expect("uniform op-slot must prove");
    let prove_s = tp.elapsed().as_secs_f64();
    let tv = Instant::now();
    data.verify(proof.clone()).expect("uniform op-slot must verify");
    let verify_s = tv.elapsed().as_secs_f64();
    log_bridge_subprofile("wrap_uniform_op", data.common.degree_bits(), build_s, prove_s, verify_s);
    (data, proof)
}

/// Wraps the shape-agnostic per-block bridge aggregate over uniform op slots.
pub fn wrap_bridge_aggregate_uniform(
    slots: &[(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>)],
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    assert!(!slots.is_empty(), "aggregate needs >= 1 slot");
    let common = &slots[0].0.common;
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let vd = b.constant_verifier_data::<C>(&slots[0].0.verifier_only);
    let mut ps = Vec::with_capacity(slots.len());
    for _ in 0..slots.len() {
        let p_span0 = b.num_copy_constraints();
        let p = b.add_virtual_proof_with_pis(common);
        b.verify_proof::<C>(&p, &vd, common);
        track_component(&b, "slot", &p.public_inputs, p_span0);
        ps.push(p);
    }
    for k in 0..slots.len() - 1 {
        for i in 0..36 { b.connect(ps[k].public_inputs[36 + i], ps[k + 1].public_inputs[i]); }
    }
    for i in 0..36 { b.register_public_input(ps[0].public_inputs[i]); }
    let last = slots.len() - 1;
    for i in 36..72 { b.register_public_input(ps[last].public_inputs[i]); }
    finish_composition("wrap_bridge_aggregate_uniform", &b);
    let tb = Instant::now();
    let data = b.build::<C>();
    let build_s = tb.elapsed().as_secs_f64();
    let mut pw = PartialWitness::new();
    for (k, p) in ps.iter().enumerate() { pw.set_proof_with_pis_target(p, &slots[k].1); }
    let tp = Instant::now();
    let proof = data.prove(pw).expect("uniform bridge aggregate must prove");
    let prove_s = tp.elapsed().as_secs_f64();
    let tv = Instant::now();
    data.verify(proof.clone()).expect("uniform bridge aggregate must verify");
    let verify_s = tv.elapsed().as_secs_f64();
    log_bridge_subprofile("wrap_bridge_aggregate_uniform", data.common.degree_bits(), build_s, prove_s, verify_s);
    (data, proof)
}

pub fn make_one_bridge_aggregate_uniform24() -> (
    (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, Vec<KoalaBear>, [KoalaBear; 12],
) {
    use specie_prover::poseidon2_w24::ZERO12;
    let lock_s = make_one_composed_lock24().0;
    let reg_s = make_one_composed_register24().0;
    let (rel_w, null_old, null_new, reg_old, reg_new, bd_out) = make_one_composed_release24();
    let reg_in: [KoalaBear; 12] = core::array::from_fn(|i| reg_old[i]);
    let null_in: [KoalaBear; 12] = core::array::from_fn(|i| null_old[i]);
    let slot0 = wrap_uniform_op(&lock_s, &rel_w, &reg_s, 3, &rel_w.1, &reg_in, &null_in, &ZERO12);
    let slot1 = wrap_uniform_op(&lock_s, &rel_w, &reg_s, 1, &rel_w.1, &reg_in, &null_in, &ZERO12);
    let agg = wrap_bridge_aggregate_uniform(&[slot0, slot1]);
    (agg, reg_old, null_old, reg_new, null_new, bd_out)
}

#[cfg(feature = "test-seams")]
#[derive(Clone, Copy)]
pub enum BridgeForge { GenesisPin, Thread, BdOut }

#[cfg(feature = "test-seams")]
pub fn wrap_bridge_carried_weld(
    agg: &(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    condition: bool,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    wrap_bridge_carried_weld_forge(agg, condition, None)
}

#[cfg(feature = "test-seams")]
pub fn wrap_bridge_carried_weld_forge(
    agg: &(plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>),
    condition: bool,
    forge: Option<BridgeForge>,
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c24);
    let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut pw = PartialWitness::<KoalaBear>::new();
    let p = verify_pinned_component(&mut b, "p", &agg.0);
    let cond = b.add_virtual_bool_target_safe();
    pw.set_bool_target(cond, condition);
    let reg_initial: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    let null_initial: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    let inner_reg: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    let inner_null: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    let block_digest: [Target; 12] = core::array::from_fn(|_| b.add_virtual_target());
    let fg = |v: KoalaBear, i: usize, on: bool| if on && i == 0 { v + KoalaBear::one() } else { v };
    let (fg_gen, fg_thr, fg_bd) = (
        matches!(forge, Some(BridgeForge::GenesisPin)),
        matches!(forge, Some(BridgeForge::Thread)),
        matches!(forge, Some(BridgeForge::BdOut)),
    );
    for i in 0..12 {
        pw.set_target(reg_initial[i], fg(reg_genesis[i], i, fg_gen));
        pw.set_target(null_initial[i], null_genesis[i]);
        pw.set_target(inner_reg[i], fg(agg.1.public_inputs[i], i, fg_thr));
        pw.set_target(inner_null[i], agg.1.public_inputs[12 + i]);
        pw.set_target(block_digest[i], fg(agg.1.public_inputs[60 + i], i, fg_bd));
    }
    let (reg_latest, null_latest, br) = crate::gadgets::c_bridge_fold_weld(
        &mut b, &c24, &p.public_inputs, &reg_initial, &null_initial, &inner_reg, &inner_null,
        cond.target, &block_digest, &reg_genesis, &null_genesis,
    );
    for i in 0..12 { b.register_public_input(reg_latest[i]); }
    for i in 0..12 { b.register_public_input(null_latest[i]); }
    for i in 0..12 { b.register_public_input(br[i]); }
    pw.set_proof_with_pis_target(&p, &agg.1);
    let data = b.build::<C>();
    let proof = data.prove(pw).expect("bridge carried-weld must prove");
    data.verify(proof.clone()).expect("bridge carried-weld must verify");
    (data, proof)
}

pub fn make_identity_bridge_aggregate(
    lock_s: &impl OpSample,
    rel_s: &impl OpSample,
    reg_s: &impl OpSample,
    reg_root: &[KoalaBear; 12], null_root: &[KoalaBear; 12],
) -> (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
) {
    use specie_prover::poseidon2_w24::ZERO12;
    let slot = wrap_uniform_op(lock_s, rel_s, reg_s, 3, rel_s.verifier_and_proof().1, reg_root, null_root, &ZERO12);
    wrap_bridge_aggregate_uniform(&[slot])
}

pub fn fold_noop_coinbase_block(
    prover: &mut FoldProver,
    hdr_tmpl: &[u8; specie_prover::header::HEADER_LEN],
    class: usize,
    prev_p: &plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    prev_id: [u8; 32],
    emission: u64,
    cb_owner: &[KoalaBear; 12],
    seed: u32,
) -> (
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    specie_prover::header::Header,
) {
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let body = specie_prover::tx_wire::serialize_producer_body(&[(emission, *cb_owner)], &[]);
    let body = prover.place_body(&body, class).expect("reference placement");
    let (wrap, ring) = prover
        .build_block_from_body(hdr_tmpl, &body, class)
        .expect("no-op coinbase block reconstructs + proves");
    let (r_new, q_new) = (prover.tree_root(), prover.ring_root());
    let op_digest: [KoalaBear; 12] =
        core::array::from_fn(|i| wrap.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]);
    let br = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &op_digest);
    let hdr = mine_canonicity_header_ring_bridge(
        prev_id,
        word_bytes12_kb(&r_new),
        word_bytes12_kb(&q_new),
        word_bytes12_kb(&wrap.public_inputs[42..54]),
        word_bytes12_kb(&br),
        seed,
    );
    let p = prover
        .prove_step(Some(prev_p), &wrap, &ring, &hdr.pow_words().unwrap(), 0, None)
        .expect("prove_step fold (no-op coinbase block after a bridge op)");
    (p, hdr)
}

/// A chain starting from the empty state that the pinned live genesis accepts.
pub struct LiveGenesisFixture {
    pub vk_bytes: Vec<u8>,
    pub genesis_id: [u8; 32],
    pub genesis_root: [u8; 48],
    pub headers: Vec<[u8; specie_prover::header::HEADER_LEN]>,
    pub step_aggs: Vec<Vec<u8>>,
    pub cum_work_be: [u8; 32],
}

/// Builds the live-genesis fixture; FRI mode 0 is production (very slow), 1 is dev.
pub fn build_live_genesis_fixture(fri_mode: u32, ring_depth: usize, genesis_id: [u8; 32], nblocks: usize) -> LiveGenesisFixture {
    use specie_prover::hash::bridge_root_12;
    use specie_prover::header::{target_from_nbits, HEADER_LEN};
    use specie_prover::mmr::{add_work, work_from_target};
    use specie_prover::tx_wire;
    const CLASS: usize = 128;
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let emission = specie_prover::state_machine::EMISSION_INITIAL;
    let mut prover = crate::prove::FoldProver::new_with_ring_depth(fri_mode, ring_depth);
    let network = crate::network_pins::network_of_genesis(&genesis_id)
        .expect("a live aggregate fixture requires a pinned genesis identifier");
    prover.set_network(network);
    let genesis_root = word_bytes12_kb(&prover.seed_genesis(&[]));
    assert_eq!(genesis_root, crate::network_pins::r_genesis(), "the empty-state root must equal the wrapper's R_GENESIS pin");
    let mut tmpl = [0u8; HEADER_LEN];
    tmpl[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&specie_prover::state_machine::BASE_FEE_GENESIS.to_le_bytes());
    let mut r = Sm(0x11FE_0001 ^ (ring_depth as u64) << 8);
    let mut prev_id = genesis_id;
    let mut prev_agg: Option<plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>> = None;
    let (mut headers, mut step_aggs) = (Vec::new(), Vec::new());
    for h in 1..=nblocks as u64 {
        let body = tx_wire::serialize_producer_body(&[(emission, r.word())], &[]);
        let body = prover.place_body(&body, CLASS).expect("reference placement");
        let bundle = prover.derive_bundle_from_body(&body, h, CLASS).expect("derive bundle");
        let (wrap, _ring) = prover.build_block_from_body(&tmpl, &body, CLASS).expect("build block");
        let (r_new, q_new) = (prover.tree_root(), prover.ring_root());
        let op_digest: [_; 12] = core::array::from_fn(|i| wrap.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]);
        let br = bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &op_digest);
        let hdr = mine_canonicity_header_ring_bridge(
            prev_id, word_bytes12_kb(&r_new), word_bytes12_kb(&q_new),
            word_bytes12_kb(&wrap.public_inputs[42..54]), word_bytes12_kb(&br), (h - 1) as u32,
        );
        let agg = prover.fold_stateless(prev_agg.as_ref(), &hdr.serialize(), &body, &bundle, CLASS)
            .unwrap_or_else(|e| panic!("live fixture: fold of block {h} failed: {e:?}"));
        assert!(prover.verify(agg.clone()), "live fixture: agg({h}) must verify");
        prev_id = hdr.id();
        headers.push(hdr.serialize());
        step_aggs.push(encode_aggregate(&agg));
        prev_agg = Some(agg);
    }
    let per_block_work = work_from_target(&target_from_nbits(HP_NBITS).unwrap());
    let mut cum = [0u8; 32];
    for _ in 0..nblocks { cum = add_work(&cum, &per_block_work); }
    LiveGenesisFixture { vk_bytes: prover.vk_bytes(), genesis_id, genesis_root, headers, step_aggs, cum_work_be: cum }
}
impl LiveGenesisFixture {
    pub fn cum_work_be_at(&self, h: u64) -> [u8; 32] {
        use specie_prover::header::target_from_nbits;
        use specie_prover::mmr::{add_work, work_from_target};
        let w = work_from_target(&target_from_nbits(HP_NBITS).unwrap());
        let mut cum = [0u8; 32];
        for _ in 0..h { cum = add_work(&cum, &w); }
        cum
    }
}
