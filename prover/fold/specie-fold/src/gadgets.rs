//! In-circuit gadgets for the fold step: Poseidon2 width-24 layers, Blake3 on u32 bit vectors,
//! bridge-root and history-frontier welds.
//!
//! These build plonky2 circuit constraints over KoalaBear. Several carry consensus-critical welds:
//! `c_pow_hash_combiner` (the Blake3 proof-of-work combiner), `c_bridge_fold_weld` / `c_bridge_root`
//! (the bridge registry and nullifier root), and `c_vk_commit_field` (the bridge VK commitment).
//! Each in-circuit hash is the twin of a native function and must match it exactly; differential
//! tests check the equality.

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



pub const B3_IV: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];
pub const B3_PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

pub fn c_ext_layer24(b: &mut CircuitBuilder<KoalaBear, D, NHO>, st: &mut [Target; 24]) {
    let two = b.two();
    for c in 0..6 {
        let base = c * 4;
        let (x0, x1, x2, x3) = (st[base], st[base + 1], st[base + 2], st[base + 3]);
        let t01 = b.add(x0, x1);
        let t23 = b.add(x2, x3);
        let t0123 = b.add(t01, t23);
        let t01123 = b.add(t0123, x1);
        let t01233 = b.add(t0123, x3);
        st[base + 3] = b.mul_add(two, x0, t01233);
        st[base + 1] = b.mul_add(two, x2, t01123);
        st[base] = b.add(t01123, t01);
        st[base + 2] = b.add(t01233, t23);
    }
    let sums: [Target; 4] =
        core::array::from_fn(|k| b.add_many((0..24).step_by(4).map(|j| st[j + k])));
    for i in 0..24 {
        st[i] = b.add(st[i], sums[i % 4]);
    }
}
pub fn c_int_layer24(b: &mut CircuitBuilder<KoalaBear, D, NHO>, st: &mut [Target; 24]) {
    let full = b.add_many(st.iter().copied());
    let sum_coeff = KoalaBear::from_canonical_u32(
        specie_prover::poseidon2_w24::INTERNAL_SUM_COEFF24,
    );
    let scaled_full = b.mul_const(sum_coeff, full);
    let diag = specie_prover::poseidon2_w24::internal_diag_u32();
    for i in 0..24 {
        let d = KoalaBear::from_canonical_u32(diag[i]);
        st[i] = b.mul_const_add(d, st[i], scaled_full);
    }
}
pub fn c_cube(b: &mut CircuitBuilder<KoalaBear, D, NHO>, x: Target) -> Target {
    let x2 = b.mul(x, x);
    b.mul(x2, x)
}
/// One width-24 Poseidon2 permutation, returning the truncated 12-limb output.
pub fn c_perm24(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    c24: &specie_prover::poseidon2_w24::Consts24,
    input: [Target; 24],
) -> [Target; 12] {
    let mut st = input;
    c_ext_layer24(b, &mut st);
    for k in 0..4 {
        for i in 0..24 {
            let xc = b.add_const(st[i], c24.beg[k][i]);
            st[i] = c_cube(b, xc);
        }
        c_ext_layer24(b, &mut st);
    }
    for k in 0..23 {
        let xc = b.add_const(st[0], c24.part[k]);
        st[0] = c_cube(b, xc);
        c_int_layer24(b, &mut st);
    }
    for k in 0..4 {
        for i in 0..24 {
            let xc = b.add_const(st[i], c24.end[k][i]);
            st[i] = c_cube(b, xc);
        }
        c_ext_layer24(b, &mut st);
    }
    core::array::from_fn(|i| st[i])
}

/// In-circuit twin of the native VK commitment over a witnessed wrap verifier key.
pub fn c_vk_commit_field(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    c24: &specie_prover::poseidon2_w24::Consts24,
    vd: &plonky2::plonk::circuit_data::VerifierCircuitTarget<NHO>,
) -> [Target; 12] {
    let zero = b.zero();
    let mut flat: Vec<Target> = Vec::with_capacity((vd.constants_sigmas_cap.0.len() + 1) * NHO);
    for leaf in &vd.constants_sigmas_cap.0 {
        flat.extend_from_slice(&leaf.elements);
    }
    flat.extend_from_slice(&vd.circuit_digest.elements);
    let mut acc = [zero; 12];
    acc[0] = b.constant(KoalaBear::from_canonical_u32(crate::vk::DOM_VK_COMMIT));
    acc[1] = b.constant(KoalaBear::from_canonical_u32(vd.constants_sigmas_cap.0.len() as u32));
    for chunk in flat.chunks(12) {
        let mut input = [zero; 24];
        input[..12].copy_from_slice(&acc);
        input[12..12 + chunk.len()].copy_from_slice(chunk);
        acc = c_perm24(b, c24, input);
    }
    acc
}
/// In-circuit bridgeRoot from registry root, nullifier root and the block's bridge-op digest.
pub fn c_bridge_root(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    c24: &specie_prover::poseidon2_w24::Consts24,
    registry_root: &[Target; 12],
    nullifier_root: &[Target; 12],
    block_digest: &[Target; 12],
) -> [Target; 12] {
    let inner_in: [Target; 24] = core::array::from_fn(|i| if i < 12 { registry_root[i] } else { nullifier_root[i - 12] });
    let inner = c_perm24(b, c24, inner_in);
    let dom_tag = b.constant(KoalaBear::from_canonical_u32(specie_prover::hash::DOM_BRIDGE_ROOT));
    let zero = b.zero();
    let outer_in: [Target; 24] = core::array::from_fn(|i| {
        if i < 12 { inner[i] } else if i == 12 { dom_tag } else { zero }
    });
    let state = c_perm24(b, c24, outer_in);
    let final_in: [Target; 24] = core::array::from_fn(|i| if i < 12 { state[i] } else { block_digest[i - 12] });
    c_perm24(b, c24, final_in)
}

/// Welds the bridge aggregate when the block digest is nonzero; otherwise passes roots through.
#[allow(clippy::too_many_arguments)]
pub fn c_bridge_fold_weld(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    c24: &specie_prover::poseidon2_w24::Consts24,
    agg_pis: &[Target],
    reg_initial: &[Target; 12], null_initial: &[Target; 12],
    inner_reg_latest: &[Target; 12], inner_null_latest: &[Target; 12],
    condition: Target,
    block_digest: &[Target; 12],
    reg_genesis: &[KoalaBear; 12], null_genesis: &[KoalaBear; 12],
) -> ([Target; 12], [Target; 12], [Target; 12]) {
    let bd_all_zero = c_all_zero12(b, block_digest);
    let bridge_sel = b.not(bd_all_zero);
    let mut reg_latest = [b.zero(); 12];
    let mut null_latest = [b.zero(); 12];
    for (in_off, out_off, initial, inner, genesis, latest) in [
        (0usize, 36usize, reg_initial, inner_reg_latest, reg_genesis, &mut reg_latest),
        (12usize, 48usize, null_initial, inner_null_latest, null_genesis, &mut null_latest),
    ] {
        for i in 0..12 {
            let gc = b.constant(genesis[i]);
            let d0 = b.sub(initial[i], gc);
            b.assert_zero(d0);
            let diff = b.sub(inner[i], initial[i]);
            let x_entering = b.mul_add(condition, diff, initial[i]);
            let d_in = b.sub(x_entering, agg_pis[in_off + i]);
            let g_in = b.mul(bridge_sel.target, d_in);
            b.assert_zero(g_in);
            latest[i] = b.select(bridge_sel, agg_pis[out_off + i], x_entering);
        }
    }
    for i in 0..12 {
        let g_bd_in = b.mul(bridge_sel.target, agg_pis[24 + i]);
        b.assert_zero(g_bd_in);
        let d_bd_out = b.sub(agg_pis[60 + i], block_digest[i]);
        let g_bd_out = b.mul(bridge_sel.target, d_bd_out);
        b.assert_zero(g_bd_out);
    }
    let bridge_root = c_bridge_root(b, c24, &reg_latest, &null_latest, block_digest);
    (reg_latest, null_latest, bridge_root)
}

/// When the block has a nonzero bridge-op digest, the compressed bridge aggregate's extra
/// public inputs (network then height, after the 72 core roots) equal the block's pair.
/// The dummy identity aggregate is skipped: it is baked once and must not pin a network.
pub fn c_bind_bridge_domain(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    agg_pis: &[Target],
    block_network: &[Target],
    block_height_lo: Target,
    block_height_hi: Target,
    block_digest: &[Target; 12],
) {
    let extra = specie_prover::air::bridge_block24::PI_CORE_COUNT;
    debug_assert!(agg_pis.len() >= extra + 4, "compressed bridge wrap exposes core roots plus network and height");
    debug_assert_eq!(block_network.len(), 2);
    let bd_all_zero = c_all_zero12(b, block_digest);
    let bridge_sel = b.not(bd_all_zero);
    for i in 0..2 {
        let diff = b.sub(agg_pis[extra + i], block_network[i]);
        let g = b.mul(bridge_sel.target, diff);
        b.assert_zero(g);
    }
    let d_lo = b.sub(agg_pis[extra + 2], block_height_lo);
    let g_lo = b.mul(bridge_sel.target, d_lo);
    b.assert_zero(g_lo);
    let d_hi = b.sub(agg_pis[extra + 3], block_height_hi);
    let g_hi = b.mul(bridge_sel.target, d_hi);
    b.assert_zero(g_hi);
}

// spec: def:powdigest
/// Left fold of the pow_words into the 12-limb proof-of-work digest.
pub fn c_pow_fold(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    c24: &specie_prover::poseidon2_w24::Consts24,
    words: &[Target],
) -> [Target; 12] {
    assert_eq!(words.len(), specie_prover::header::POW_WORDS * 12);
    let mut acc: [Target; 12] = core::array::from_fn(|i| words[i]);
    for step in 0..(specie_prover::header::POW_WORDS - 1) {
        let input: [Target; 24] = core::array::from_fn(|i| {
            if i < 12 { acc[i] } else { words[(step + 1) * 12 + (i - 12)] }
        });
        acc = c_perm24(b, c24, input);
    }
    acc
}

pub type U32B = Vec<BoolTarget>;

pub fn c_u32_const(b: &mut CircuitBuilder<KoalaBear, D, NHO>, v: u32) -> U32B {
    (0..32).map(|j| b.constant_bool((v >> j) & 1 == 1)).collect()
}
/// Maximum operand count `c_u32_add` accepts.
pub const U32_ADD_MAX_TERMS: usize = 3;

// Every bit must be boolean; nothing here checks it. A non-boolean bit gives a wrong sum,
// not an unprovable circuit.
/// Sums u32 bit vectors modulo 2^32 in 16-bit halves; bits must already be boolean.
pub fn c_u32_add(b: &mut CircuitBuilder<KoalaBear, D, NHO>, terms: &[&U32B]) -> U32B {
    assert!(
        !terms.is_empty() && terms.len() <= U32_ADD_MAX_TERMS,
        "c_u32_add: {} terms, contract is 1..={} (see U32_ADD_MAX_TERMS for what each violation costs)",
        terms.len(),
        U32_ADD_MAX_TERMS
    );
    for (i, t) in terms.iter().enumerate() {
        assert_eq!(t.len(), 32, "c_u32_add: term {i} has {} bits, must be exactly 32 (LE)", t.len());
    }
    let lo: Vec<Target> = terms.iter().map(|t| b.le_sum(t[0..16].iter())).collect();
    let lo_sum = b.add_many(lo);
    let lo_bits = b.split_le(lo_sum, 18);
    let carry = b.le_sum(lo_bits[16..18].iter());
    let hi: Vec<Target> = terms.iter().map(|t| b.le_sum(t[16..32].iter())).collect();
    let mut hi_sum = b.add_many(hi);
    hi_sum = b.add(hi_sum, carry);
    let hi_bits = b.split_le(hi_sum, 18);
    let mut out: U32B = lo_bits[0..16].to_vec();
    out.extend_from_slice(&hi_bits[0..16]);
    out
}
/// Bitwise xor of two u32 values, then rotate right by `rot`.
pub fn c_u32_xor_rotr(b: &mut CircuitBuilder<KoalaBear, D, NHO>, x: &U32B, y: &U32B, rot: usize) -> U32B {
    let xored: Vec<BoolTarget> = (0..32)
        .map(|j| {
            let sum = b.add(x[j].target, y[j].target);
            let t = b.arithmetic(-KoalaBear::two(), KoalaBear::one(), x[j].target, y[j].target, sum);
            BoolTarget::new_unsafe(t)
        })
        .collect();
    (0..32).map(|j| xored[(j + rot) % 32]).collect()
}
/// One Blake3 G function on state indices (a, b, c, d) with message words mx, my.
pub fn c_blake3_g(
    bld: &mut CircuitBuilder<KoalaBear, D, NHO>,
    v: &mut [U32B; 16],
    a: usize, bb: usize, c: usize, d: usize,
    mx: &U32B, my: &U32B,
) {
    v[a] = c_u32_add(bld, &[&v[a].clone(), &v[bb].clone(), mx]);
    v[d] = c_u32_xor_rotr(bld, &v[d].clone(), &v[a], 16);
    v[c] = c_u32_add(bld, &[&v[c].clone(), &v[d]]);
    v[bb] = c_u32_xor_rotr(bld, &v[bb].clone(), &v[c], 12);
    v[a] = c_u32_add(bld, &[&v[a].clone(), &v[bb].clone(), my]);
    v[d] = c_u32_xor_rotr(bld, &v[d].clone(), &v[a], 8);
    v[c] = c_u32_add(bld, &[&v[c].clone(), &v[d]]);
    v[bb] = c_u32_xor_rotr(bld, &v[bb].clone(), &v[c], 7);
}
/// One Blake3 compression, returning the 8-word output chaining value.
pub fn c_blake3_compress(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    cv: &[U32B; 8],
    block: &[U32B; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [U32B; 8] {
    let mut v: [U32B; 16] = core::array::from_fn(|i| match i {
        0..=7 => cv[i].clone(),
        8..=11 => c_u32_const(b, B3_IV[i - 8]),
        12 => c_u32_const(b, counter as u32),
        13 => c_u32_const(b, (counter >> 32) as u32),
        14 => c_u32_const(b, block_len),
        _ => c_u32_const(b, flags),
    });
    let mut m: Vec<U32B> = block.to_vec();
    for round in 0..7 {
        let mm = m.clone();
        c_blake3_g(b, &mut v, 0, 4, 8, 12, &mm[0], &mm[1]);
        c_blake3_g(b, &mut v, 1, 5, 9, 13, &mm[2], &mm[3]);
        c_blake3_g(b, &mut v, 2, 6, 10, 14, &mm[4], &mm[5]);
        c_blake3_g(b, &mut v, 3, 7, 11, 15, &mm[6], &mm[7]);
        c_blake3_g(b, &mut v, 0, 5, 10, 15, &mm[8], &mm[9]);
        c_blake3_g(b, &mut v, 1, 6, 11, 12, &mm[10], &mm[11]);
        c_blake3_g(b, &mut v, 2, 7, 8, 13, &mm[12], &mm[13]);
        c_blake3_g(b, &mut v, 3, 4, 9, 14, &mm[14], &mm[15]);
        if round < 6 {
            m = B3_PERM.iter().map(|&i| m[i].clone()).collect();
        }
    }
    core::array::from_fn(|i| {
        (0..32)
            .map(|j| {
                let sum = b.add(v[i][j].target, v[i + 8][j].target);
                let t = b.arithmetic(-KoalaBear::two(), KoalaBear::one(), v[i][j].target, v[i + 8][j].target, sum);
                BoolTarget::new_unsafe(t)
            })
            .collect()
    })
}

/// Single-compression proof-of-work hash; unused in production.
pub fn c_blake3_pow(b: &mut CircuitBuilder<KoalaBear, D, NHO>, msg12: [U32B; 12]) -> [U32B; 8] {
    let zero_w = c_u32_const(b, 0);
    let cv: [U32B; 8] = core::array::from_fn(|i| c_u32_const(b, B3_IV[i]));
    let block: [U32B; 16] = core::array::from_fn(|i| if i < 12 { msg12[i].clone() } else { zero_w.clone() });
    c_blake3_compress(b, &cv, &block, 0, 48, 0x0B)
}

/// Blake3 hash of a single chunk of 1 to 16 blocks.
pub fn c_blake3_hash(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    blocks: &[[U32B; 16]],
    block_lens: &[u32],
) -> [U32B; 8] {
    assert!(!blocks.is_empty() && blocks.len() <= 16, "single chunk ⇒ 1..=16 blocks");
    assert_eq!(blocks.len(), block_lens.len());
    let n = blocks.len();
    let mut cv: [U32B; 8] = core::array::from_fn(|i| c_u32_const(b, B3_IV[i]));
    for (i, block) in blocks.iter().enumerate() {
        let mut flags = 0u32;
        if i == 0 {
            flags |= 0x01;
        }
        if i == n - 1 {
            flags |= 0x02 | 0x08;
        }
        cv = c_blake3_compress(b, &cv, block, 0, block_lens[i], flags);
    }
    cv
}
/// Canonical 32-bit little-endian bits of a digest limb below p.
pub fn c_canonical_msg_word(b: &mut CircuitBuilder<KoalaBear, D, NHO>, limb: Target) -> U32B {
    let bits = b.split_le(limb, 31);
    c_assert_lt_p_band(b, &bits);
    let mut w: U32B = bits;
    w.push(b.constant_bool(false));
    w
}
/// Asserts a 31-bit decomposition is below the KoalaBear modulus.
pub fn c_assert_lt_p_band(b: &mut CircuitBuilder<KoalaBear, D, NHO>, bits: &[BoolTarget]) {
    assert_eq!(bits.len(), 31, "the band check is over exactly 31 bits");
    let mut is_max = bits[24].target;
    for j in 25..31 {
        is_max = b.mul(is_max, bits[j].target);
    }
    let low = b.add_many(bits[0..24].iter().map(|bt| bt.target));
    let band = b.mul(is_max, low);
    b.assert_zero(band);
}

/// Gates the height bits as canonical and below 2^24, returning the 24 bits.
pub fn c_hist_height_gate_bits(b: &mut CircuitBuilder<KoalaBear, D, NHO>, bits: &[BoolTarget]) -> [BoolTarget; HIST_PEAKS] {
    assert_eq!(bits.len(), 31);
    c_assert_lt_p_band(b, bits);
    for j in HIST_PEAKS..31 { b.assert_zero(bits[j].target); }
    core::array::from_fn(|i| bits[i])
}
/// Test-only variant without the high-bit checks; never used in production.
pub fn c_hist_height_gate_bits_high_bits_unchecked_for_test(b: &mut CircuitBuilder<KoalaBear, D, NHO>, bits: &[BoolTarget]) -> [BoolTarget; HIST_PEAKS] {
    assert_eq!(bits.len(), 31);
    c_assert_lt_p_band(b, bits);
    core::array::from_fn(|i| bits[i])
}
/// Canonical bit decomposition of the height, passed through the height gate.
pub fn c_hist_height_bits(b: &mut CircuitBuilder<KoalaBear, D, NHO>, height: Target) -> [BoolTarget; HIST_PEAKS] {
    let bits = b.split_le(height, 31);
    c_hist_height_gate_bits(b, &bits)
}

/// Binds a block proof's two height limbs to the canonical bits of the fold height.
pub fn c_bind_height_limbs(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    hcanon_bits: &[BoolTarget],
    h_lo: Target,
    h_hi: Target,
) {
    assert!(hcanon_bits.len() >= 32, "need the 32-slot canonical word");
    let lo_expected = b.le_sum(hcanon_bits[0..16].iter());
    let hi_expected = b.le_sum(hcanon_bits[16..32].iter());
    b.connect(h_lo, lo_expected);
    b.connect(h_hi, hi_expected);
}

/// Test-only field-reconstruction binding; never used in production.
pub fn c_bind_height_limbs_field_only_for_test(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    height: Target,
    h_lo: Target,
    h_hi: Target,
) {
    let two16 = b.constant(KoalaBear::from_canonical_u32(1 << 16));
    let recon = b.mul_add(h_hi, two16, h_lo);
    b.connect(recon, height);
}

// spec: def:pow
/// In-circuit Blake3 proof-of-work combiner hash over the header prefix and the pow digest.
pub fn c_pow_hash_combiner(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    c24: &specie_prover::poseidon2_w24::Consts24,
    pow_words: &[Target],
) -> [U32B; 8] {
    use specie_prover::header::{
        DOM_POW_OUTER, POW_LIMBS, POW_WORDS, PREFIX_LEN, PW_OFF_BRIDGEROOT, PW_OFF_RINGROOT,
        PW_OFF_STATEROOT,
    };
    assert_eq!(pow_words.len(), POW_WORDS * 12);
    let digest = c_pow_fold(b, c24, pow_words);

    let mut bytes: Vec<Vec<BoolTarget>> = Vec::new();
    for v in DOM_POW_OUTER.to_be_bytes() {
        bytes.push((0..8).map(|k| b.constant_bool((v >> k) & 1 == 1)).collect());
    }
    for k in 0..4 {
        let v = ((PREFIX_LEN as u32) >> (8 * k)) as u8;
        bytes.push((0..8).map(|kk| b.constant_bool((v >> kk) & 1 == 1)).collect());
    }
    for i in 1..POW_LIMBS {
        let is_root = (PW_OFF_STATEROOT..PW_OFF_STATEROOT + 12).contains(&i)
            || (PW_OFF_RINGROOT..PW_OFF_BRIDGEROOT + 12).contains(&i);
        if is_root {
            let w = c_canonical_msg_word(b, pow_words[i]);
            for byte in 0..4 {
                bytes.push(w[8 * byte..8 * byte + 8].to_vec());
            }
        } else {
            let bits = b.split_le(pow_words[i], 16);
            bytes.push(bits[0..8].to_vec());
            bytes.push(bits[8..16].to_vec());
        }
    }
    for i in 0..12 {
        let w = c_canonical_msg_word(b, digest[i]);
        for byte in 0..4 {
            bytes.push(w[8 * byte..8 * byte + 8].to_vec());
        }
    }

    let total = bytes.len();
    while bytes.len() % 64 != 0 {
        bytes.push((0..8).map(|_| b.constant_bool(false)).collect());
    }
    let nblocks = bytes.len() / 64;
    let mut blocks: Vec<[U32B; 16]> = Vec::with_capacity(nblocks);
    let mut lens: Vec<u32> = Vec::with_capacity(nblocks);
    for blk in 0..nblocks {
        let words: [U32B; 16] = core::array::from_fn(|wi| {
            let mut wbits: Vec<BoolTarget> = Vec::with_capacity(32);
            for byte in 0..4 {
                wbits.extend_from_slice(&bytes[blk * 64 + wi * 4 + byte]);
            }
            wbits
        });
        blocks.push(words);
        lens.push(if blk == nblocks - 1 { (total - blk * 64) as u32 } else { 64 });
    }
    c_blake3_hash(b, &blocks, &lens)
}

/// Smallest compact-target exponent the in-circuit nBits decode admits.
pub const NBITS_EXP_MIN: usize = 1;
/// Largest compact-target exponent the in-circuit nBits decode admits.
pub const NBITS_EXP_MAX: usize = 32;

/// Decodes the header's compact nBits into the 256-bit target bits, enforcing the exponent band.
pub fn c_nbits_to_target(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    nbits_lo: Target,
    nbits_hi: Target,
) -> Vec<Target> {
    let zero = b.zero();
    let one = b.one();
    let lo = b.split_le(nbits_lo, 16);
    let hi = b.split_le(nbits_hi, 16);

    b.assert_zero(hi[7].target);

    let byte0: Vec<Target> = lo[0..8].iter().map(|t| t.target).collect();
    let byte1: Vec<Target> = lo[8..16].iter().map(|t| t.target).collect();
    let mut byte2: Vec<Target> = hi[0..7].iter().map(|t| t.target).collect();
    byte2.push(zero);
    let mant_bytes = [byte0, byte1, byte2];

    let exp_bits: Vec<Target> = hi[8..16].iter().map(|t| t.target).collect();
    let mut is_exp: Vec<(usize, Target)> = Vec::new();
    for e in NBITS_EXP_MIN..=NBITS_EXP_MAX {
        let mut ind = one;
        for (k, &eb) in exp_bits.iter().enumerate() {
            let f = if (e >> k) & 1 == 1 { eb } else { b.sub(one, eb) };
            ind = b.mul(ind, f);
        }
        is_exp.push((e, ind));
    }
    let sum = b.add_many(is_exp.iter().map(|(_, i)| *i));
    b.connect(sum, one);

    let mut out_byte: Vec<[Target; 8]> = vec![[zero; 8]; 32];
    for (e, ind) in &is_exp {
        for (m, mb) in mant_bytes.iter().enumerate() {
            let j = 34 - e - m;
            if j > 31 {
                continue;
            }
            for bit in 0..8 {
                let contrib = b.mul(*ind, mb[bit]);
                out_byte[j][bit] = b.add(out_byte[j][bit], contrib);
            }
        }
    }

    let mut pi = vec![zero; 256];
    for (j, ob) in out_byte.iter().enumerate() {
        for bit in 0..8 {
            pi[8 * j + 7 - bit] = ob[bit];
        }
    }
    pi
}


pub type W12T = [Target; 12];
pub const HIST_PEAKS: usize = specie_prover::history_w24::HIST_PEAKS;

pub fn c_zero12(b: &mut CircuitBuilder<KoalaBear, D, NHO>) -> W12T { let z = b.zero(); [z; 12] }
fn c_dom12(b: &mut CircuitBuilder<KoalaBear, D, NHO>, tag: u32) -> W12T {
    let mut w = c_zero12(b);
    w[0] = b.constant(KoalaBear::from_canonical_u32(tag));
    w
}
fn c_cat24(a: &W12T, c: &W12T) -> [Target; 24] { core::array::from_fn(|i| if i < 12 { a[i] } else { c[i - 12] }) }
/// Per-limb select: `cond ? x : y`.
pub fn c_select12(b: &mut CircuitBuilder<KoalaBear, D, NHO>, cond: BoolTarget, x: &W12T, y: &W12T) -> W12T {
    core::array::from_fn(|i| b.select(cond, x[i], y[i]))
}
/// True iff every limb of the word is zero.
pub fn c_all_zero12(b: &mut CircuitBuilder<KoalaBear, D, NHO>, w: &W12T) -> BoolTarget {
    let zero = b.zero();
    let mut acc = b.is_equal(w[0], zero);
    for i in 1..12 {
        let e = b.is_equal(w[i], zero);
        acc = b.and(acc, e);
    }
    acc
}
/// Depth ceiling of the slot-opening gadget's zero-index argument.
pub const SLOT_OPENING_MAX_DEPTH: usize = 30;

/// Root implied by opening the slot before `index` with a leaf and bottom-up siblings.
pub fn c_slot_opening_root(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    c24: &specie_prover::poseidon2_w24::Consts24,
    index: Target,
    leaf: &W12T,
    siblings: &[W12T],
) -> W12T {
    assert!(
        !siblings.is_empty() && siblings.len() <= SLOT_OPENING_MAX_DEPTH,
        "c_slot_opening_root: depth {} outside 1..={} — at depth 31 `index == 0` becomes provable and \
         small slots gain a second path (see SLOT_OPENING_MAX_DEPTH)",
        siblings.len(),
        SLOT_OPENING_MAX_DEPTH
    );
    let one = b.one();
    let prev = b.sub(index, one);
    let bits = b.split_le(prev, siblings.len());
    let mut node = *leaf;
    for (l, sib) in siblings.iter().enumerate() {
        let left = c_select12(b, bits[l], sib, &node);
        let right = c_select12(b, bits[l], &node, sib);
        node = c_perm24(b, c24, c_cat24(&left, &right));
    }
    node
}
/// History leaf hash over the 16 sixteen-bit id groups.
pub fn c_hist_leaf(b: &mut CircuitBuilder<KoalaBear, D, NHO>, c24: &specie_prover::poseidon2_w24::Consts24, groups: &[Target; 16]) -> W12T {
    let zero = b.zero();
    let tag = b.constant(KoalaBear::from_canonical_u32(specie_prover::hash::DOM_HIST_LEAF));
    let input: [Target; 24] = core::array::from_fn(|i| if i == 0 { tag } else if i < 17 { groups[i - 1] } else { zero });
    c_perm24(b, c24, input)
}
/// History node hash with a domain tag in a second permutation.
pub fn c_hist_node(b: &mut CircuitBuilder<KoalaBear, D, NHO>, c24: &specie_prover::poseidon2_w24::Consts24, l: &W12T, r: &W12T) -> W12T {
    let inner = c_perm24(b, c24, c_cat24(l, r));
    let dom = c_dom12(b, specie_prover::hash::DOM_HIST_NODE);
    c_perm24(b, c24, c_cat24(&inner, &dom))
}
/// One bagging step of the history root, using the bag tag rather than the node tag.
pub fn c_hist_bag_step(b: &mut CircuitBuilder<KoalaBear, D, NHO>, c24: &specie_prover::poseidon2_w24::Consts24, peak: &W12T, acc: &W12T) -> W12T {
    let inner = c_perm24(b, c24, c_cat24(peak, acc));
    let dom = c_dom12(b, specie_prover::hash::DOM_HIST_BAG);
    c_perm24(b, c24, c_cat24(&inner, &dom))
}
/// Appends a leaf to the history frontier by the carry recurrence over the entering count's bits.
pub fn c_hist_append(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>, c24: &specie_prover::poseidon2_w24::Consts24,
    peaks_in: &[W12T; HIST_PEAKS], hbits: &[BoolTarget; HIST_PEAKS], leaf: &W12T,
) -> [W12T; HIST_PEAKS] {
    let zero12 = c_zero12(b);
    let mut carry = b._true();
    let mut carry_val = *leaf;
    let mut out = [zero12; HIST_PEAKS];
    for i in 0..HIST_PEAKS {
        let merged = c_hist_node(b, c24, &peaks_in[i], &carry_val);
        let do_merge = b.and(carry, hbits[i]);
        let nbit = b.not(hbits[i]);
        let do_land = b.and(carry, nbit);
        let landed = c_select12(b, do_land, &carry_val, &peaks_in[i]);
        out[i] = c_select12(b, do_merge, &zero12, &landed);
        carry_val = c_select12(b, do_merge, &merged, &carry_val);
        carry = do_merge;
    }
    b.assert_zero(carry.target);
    out
}
/// Bagged history root from the peaks and the count.
pub fn c_hist_root(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>, c24: &specie_prover::poseidon2_w24::Consts24,
    peaks: &[W12T; HIST_PEAKS], count_bits: &[BoolTarget; HIST_PEAKS], count: Target,
) -> W12T {
    let mut acc = c_dom12(b, specie_prover::hash::DOM_HIST_BAG);
    acc[1] = count;
    for i in (0..HIST_PEAKS).rev() {
        let step = c_hist_bag_step(b, c24, &peaks[i], &acc);
        acc = c_select12(b, count_bits[i], &step, &acc);
    }
    acc
}
