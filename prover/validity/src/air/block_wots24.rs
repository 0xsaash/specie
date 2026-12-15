//! Combined block AIR for width-24 hashes: block transition plus batched WOTS verify plus XMSS auth.
//!
//! Composes `block_tx24::BlockAir` (state transition, economics, owner and message digests) with the
//! embedded `multi_wots_batch24` (batched WOTS verification) and an inline XMSS auth-path region in
//! one trace. Columns 0..WIDTH are the block, then the batch, then the region at `XMSS_BASE`.
//! The coin owner is the XMSS root, bound by chained in-circuit welds:
//!   signature -> the batch chains each sigma to its endpoint and compresses to a WOTS pk
//!   seam 1    -> `PA_SEAM` binds that pk to the auth path's starting leaf
//!   fold      -> H levels, each binding sibling, ordered pair, height and position
//!   seam 2    -> `PA_RSDBIND` binds the root-set digest to the block's `owner_digest` input
//! `msg_digest` binds the batch's message set, tying every spend to its exact signed tx.

use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir, PairBuilder};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;

use crate::air::block_tx24::{BlockAir, Seg, PRE, WIDTH};
use crate::xmss_w24::{H, KP as XKP};
use crate::air::multi_wots_batch24 as mb;
use crate::poseidon2::F;
use p3_matrix::Matrix;
use crate::poseidon2_w24::{W2, PB2, Consts24, Word12, N2};
use crate::wots_w24::{KpSeed, CHAINS};

const A_NODE: usize = 0;
const A_SIB: usize = A_NODE + N2;
const A_BIT: usize = A_SIB + N2;
const A_GIDX: usize = A_BIT + 1;
const A_PIDX: usize = A_GIDX + 1;
const A_KPX: usize = A_PIDX + 1;
const A_IN: usize = A_KPX + XKP;
const A_IPERM: usize = A_IN + W2;
const A_OPERM: usize = A_IPERM + PB2;
const A_RSDL: usize = A_OPERM + PB2;
const A_RSDP: usize = A_RSDL + N2;
/// Width in columns of the inline XMSS auth-path region.
pub const XMSS_REGION: usize = A_RSDP + PB2;

/// Every named column of the XMSS region, as (name, offset within the region).
pub const XMSS_COLUMNS: &[(&str, usize)] = &[
    ("XM_NODE", A_NODE),
    ("XM_SIB", A_SIB),
    ("XM_BIT", A_BIT),
    ("XM_GIDX", A_GIDX),
    ("XM_PIDX", A_PIDX),
    ("XM_KPX", A_KPX),
    ("XM_IN", A_IN),
    ("XM_IPERM", A_IPERM),
    ("XM_OPERM", A_OPERM),
    ("XM_RSDL", A_RSDL),
    ("XM_RSDP", A_RSDP),
    ("XM_REGION", XMSS_REGION),
];

/// Columns reserved for the inline auth path; 0 would disable it.
pub const XMSS_INLINE_PAD: usize = XMSS_REGION;
/// Total trace width: block, batch and XMSS region.
pub const WOTS_WIDTH: usize = WIDTH + mb::WIDTH + XMSS_INLINE_PAD;
/// Column offset of the XMSS region within a combined row.
pub const XMSS_BASE: usize = WIDTH + mb::WIDTH;
/// Absolute column of the root-set digest accumulator.
pub const A_RSDL_ABS: usize = XMSS_BASE + A_RSDL;
/// Absolute columns of the XMSS region's compression blocks, for permutation checks.
pub const XMSS_PERM_BASES: &[usize] =
    &[XMSS_BASE + A_IPERM, XMSS_BASE + A_OPERM, XMSS_BASE + A_RSDP];
pub const MSDL_ABS: usize = WIDTH + mb::MSDL_COL;
pub const W_D0_ABS: usize = WIDTH + mb::D0_COL;
pub const W_D1_ABS: usize = WIDTH + mb::D1_COL;
pub const W_E_ABS: usize = WIDTH + mb::E_COL;
pub const W_LEFT_ABS: usize = WIDTH + mb::LEFT_COL;
pub const W_KPW_ABS: usize = WIDTH + mb::KPW_COL;
pub const W_WACC_ABS: usize = WIDTH + mb::WACC_COL;
pub const W_WORD_ABS: usize = WIDTH + mb::WORD_COL;
pub const W_TACC_ABS: usize = WIDTH + mb::TACC_COL;
pub const W_MACC_ABS: usize = WIDTH + mb::MACC_COL;
pub const W_BPERM_ABS: usize = WIDTH + mb::BPERM_COL;
pub const W_MSP_ABS: usize = WIDTH + mb::MSP_COL;
pub const W_CPK_ABS: usize = WIDTH + mb::CPK;
/// Start of the batch's preprocessed columns in the composed trace.
pub const W_PRE_BASE: usize = PRE;
pub const IS_REAL_ABS: usize = WIDTH + mb::IS_REAL;
pub const A_NODE_ABS: usize = XMSS_BASE + A_NODE;
pub const A_BIT_ABS: usize = XMSS_BASE + A_BIT;
pub const A_GIDX_ABS: usize = XMSS_BASE + A_GIDX;
pub const A_PIDX_ABS: usize = XMSS_BASE + A_PIDX;
pub const A_KPX_ABS: usize = XMSS_BASE + A_KPX;
pub const A_IN_ABS: usize = XMSS_BASE + A_IN;

/// Per-spend XMSS witness: auth path, leaf index and tree key-pair seed.
pub struct XmssWitness<'a> {
    pub auths: &'a [Vec<Word12>],
    pub leaf_indices: &'a [u32],
    pub kps: &'a [crate::xmss_w24::KpSeed],
}

/// Fills the auth-path region for one spend group and returns the folded root.
#[allow(clippy::too_many_arguments)]
pub fn fill_xmss_region(
    v: &mut [F],
    row_stride: usize,
    group_base_row: usize,
    c: &Consts24,
    leaf_pk: &Word12,
    leaf_index: u32,
    kpx: &crate::xmss_w24::KpSeed,
    auth: &[Word12],
) -> Word12 {
    use crate::poseidon2_w24::perm_block;
    let mut node = *leaf_pk;
    let mut idx = leaf_index as usize;
    for ht in 0..H {
        let sib = auth[ht];
        let bit = idx & 1 == 1;
        let pidx = (idx >> 1) as u32;
        let (l, r) = if bit { (sib, node) } else { (node, sib) };
        let mut inner_in = [F::zero(); W2];
        inner_in[..N2].copy_from_slice(&l);
        inner_in[N2..].copy_from_slice(&r);
        let (ip, inner_out) = perm_block(c, &inner_in);
        let tw = crate::xmss_w24::tree_tweak(kpx, ht as u32, pidx);
        let mut outer_in = [F::zero(); W2];
        outer_in[..N2].copy_from_slice(&inner_out);
        outer_in[N2..].copy_from_slice(&tw);
        let (op, outer_out) = perm_block(c, &outer_in);

        let b = (group_base_row + CHAINS + ht) * row_stride + XMSS_BASE;
        v[b + A_NODE..b + A_NODE + N2].copy_from_slice(&node);
        v[b + A_SIB..b + A_SIB + N2].copy_from_slice(&sib);
        v[b + A_BIT] = F::from_bool(bit);
        v[b + A_GIDX] = F::new(idx as u32);
        v[b + A_PIDX] = F::new(pidx);
        v[b + A_KPX..b + A_KPX + XKP].copy_from_slice(kpx);
        v[b + A_IN..b + A_IN + W2].copy_from_slice(&inner_in);
        v[b + A_IPERM..b + A_IPERM + PB2].copy_from_slice(&ip);
        v[b + A_OPERM..b + A_OPERM + PB2].copy_from_slice(&op);

        node = outer_out;
        idx >>= 1;
    }
    node
}

/// Returns the on-chain owner of a spend: the XMSS root folded from its WOTS public key.
pub fn spend_owner_root(
    c: &Consts24,
    sigma: &[Word12; CHAINS],
    digits: &[u32; CHAINS],
    kp: &KpSeed,
    leaf_index: u32,
    kpx: &crate::xmss_w24::KpSeed,
    auth: &[Word12],
) -> Word12 {
    let ends: [Word12; CHAINS] = core::array::from_fn(|i| {
        crate::wots_w24::chain(c, &sigma[i], kp, i as u32, digits[i], crate::wots_w24::L as u32)
    });
    let leaf_pk = crate::wots_w24::compress_pk(c, &ends, kp);
    xmss_root_from_leaf(c, &leaf_pk, leaf_index, kpx, auth)
}

/// Folds an auth path from a known leaf public key to the XMSS root.
pub fn xmss_root_from_leaf(
    c: &Consts24,
    leaf_pk: &Word12,
    leaf_index: u32,
    kpx: &crate::xmss_w24::KpSeed,
    auth: &[Word12],
) -> Word12 {
    let mut node = *leaf_pk;
    let mut idx = leaf_index as usize;
    for ht in 0..H {
        let (l, r) = if idx & 1 == 1 { (auth[ht], node) } else { (node, auth[ht]) };
        node = crate::xmss_w24::tree_node(c, &l, &r, kpx, ht as u32, (idx >> 1) as u32);
        idx >>= 1;
    }
    node
}

/// Root of the all-zero-sibling tree at leaf 0 for the given leaf public key.
pub fn xmss_root_from_leaf_degenerate(c: &Consts24, leaf_pk: &Word12) -> Word12 {
    let zero_auth = vec![[F::zero(); N2]; H];
    xmss_root_from_leaf(c, leaf_pk, 0, &[F::zero(); XKP], &zero_auth)
}

/// Owner for spends with no XmssWitness: the all-zero-sibling root at leaf 0.
pub fn spend_owner_root_degenerate(
    c: &Consts24,
    sigma: &[Word12; CHAINS],
    digits: &[u32; CHAINS],
    kp: &KpSeed,
) -> Word12 {
    let zero_auth = vec![[F::zero(); N2]; H];
    spend_owner_root(c, sigma, digits, kp, 0, &[F::zero(); XKP], &zero_auth)
}

/// Fills the whole XMSS region and returns the root-set digest as of the bind row.
#[allow(clippy::too_many_arguments)]
pub fn fill_xmss_all(
    v: &mut [F],
    forced: usize,
    c: &Consts24,
    sigmas: &[[Word12; CHAINS]],
    digits: &[[u32; CHAINS]],
    kps: &[KpSeed],
    xmss: Option<&XmssWitness>,
    n_real: usize,
) -> Word12 {
    use crate::poseidon2_w24::{pend_out, perm_block};
    if XMSS_INLINE_PAD == 0 {
        return [F::zero(); N2];
    }
    if let Some(x) = xmss {
        assert!(
            x.auths.len() >= n_real && x.leaf_indices.len() >= n_real && x.kps.len() >= n_real,
            "XMSS witness must cover every REAL spend group"
        );
    }
    let iin = [F::zero(); W2];
    let (ip, iout) = perm_block(c, &iin);
    let mut oin = [F::zero(); W2];
    oin[..N2].copy_from_slice(&iout);
    oin[N2] = F::new(crate::xmss_w24::DOM_TREE);
    let (op, _) = perm_block(c, &oin);
    for row in 0..forced {
        let b = row * WOTS_WIDTH + XMSS_BASE;
        v[b + A_IN..b + A_IN + W2].copy_from_slice(&iin);
        v[b + A_IPERM..b + A_IPERM + PB2].copy_from_slice(&ip);
        v[b + A_OPERM..b + A_OPERM + PB2].copy_from_slice(&op);
    }
    let zero_auth: Vec<Word12> = vec![[F::zero(); N2]; H];
    let zero_kpx: crate::xmss_w24::KpSeed = [F::zero(); XKP];
    for g in 0..sigmas.len() {
        let ends: [Word12; CHAINS] = core::array::from_fn(|i| {
            crate::wots_w24::chain(c, &sigmas[g][i], &kps[g], i as u32, digits[g][i],
                                   crate::wots_w24::L as u32)
        });
        let leaf_pk = crate::wots_w24::compress_pk(c, &ends, &kps[g]);
        let (idx, kpx, auth) = match xmss {
            Some(x) if g < n_real => (x.leaf_indices[g], &x.kps[g], &x.auths[g]),
            _ => (0u32, &zero_kpx, &zero_auth),
        };
        fill_xmss_region(v, WOTS_WIDTH, g * mb::GROUP, c, &leaf_pk, idx, kpx, auth);
    }
    let mut acc: Word12 = [F::zero(); N2];
    let mut at_bind: Word12 = acc;
    let bind_row = match sigmas.len() {
        0 => usize::MAX,
        n => (n - 1) * mb::GROUP + CHAINS + H - 1,
    };
    for row in 0..forced {
        let b = row * WOTS_WIDTH + XMSS_BASE;
        v[b + A_RSDL..b + A_RSDL + N2].copy_from_slice(&acc);
        let outer_out: Word12 = core::array::from_fn(|i| v[b + A_OPERM + pend_out(i)]);
        let mut rin = [F::zero(); W2];
        rin[..N2].copy_from_slice(&acc);
        rin[N2..].copy_from_slice(&outer_out);
        let (rp_cols, rp_out) = perm_block(c, &rin);
        v[b + A_RSDP..b + A_RSDP + PB2].copy_from_slice(&rp_cols);
        let g = row / mb::GROUP;
        let is_last_auth = row % mb::GROUP == CHAINS + H - 1 && g < sigmas.len();
        let cond = if is_last_auth && g < n_real { rp_out } else { acc };
        if row == bind_row {
            at_bind = cond;
        }
        if is_last_auth {
            acc = cond;
        }
    }
    at_bind
}
const PA_ROW: usize = 0;
const PA_FIRST: usize = 1;
const PA_LAST: usize = 2;
const PA_LINK: usize = 3;
const PA_HT: usize = 4;
const PA_SEAM: usize = 5;
const PA_RSDBIND: usize = 6;
pub const XMSS_PRE: usize = 7;

pub const WOTS_PRE: usize = PRE + mb::PRE + XMSS_PRE_ON;
pub const XMSS_PRE_ON: usize = if XMSS_INLINE_PAD == 0 { 0 } else { XMSS_PRE };
pub const XMSS_PRE_BASE: usize = PRE + mb::PRE;

/// Enables the inline auth-path constraints; false leaves owner_digest unbound (unsound).
pub const XMSS_CONSTRAIN: bool = true;

pub struct BlockWotsAir {
    pub inner: BlockAir,
    pub n_tx: usize,
}

impl BlockWotsAir {
    fn forced_rows(&self) -> usize {
        let real = self.inner.segs * (self.inner.depth + 2);
        core::cmp::max(real, self.n_tx * mb::GROUP).next_power_of_two()
    }
}

impl BaseAir<F> for BlockWotsAir {
    fn width(&self) -> usize {
        WOTS_WIDTH
    }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let forced = self.forced_rows();
        let block_pre = self.inner.preprocessed_trace().expect("block has a preprocessed trace");
        let mb_air = mb::MultiWotsBatchAir { c: self.inner.c.clone(), n: self.n_tx };
        let mb_pre = mb_air.preprocessed_trace().expect("multi_wots has a preprocessed trace");
        let mut v = vec![F::zero(); forced * WOTS_PRE];
        let bp_rows = block_pre.values.len() / PRE;
        for r in 0..bp_rows.min(forced) {
            for cc in 0..PRE {
                v[r * WOTS_PRE + cc] = block_pre.values[r * PRE + cc];
            }
        }
        let mp_rows = mb_pre.values.len() / mb::PRE;
        for r in 0..mp_rows.min(forced) {
            for cc in 0..mb::PRE {
                v[r * WOTS_PRE + PRE + cc] = mb_pre.values[r * mb::PRE + cc];
            }
        }
        if XMSS_PRE_ON != 0 {
            for g in 0..self.n_tx {
                let base = g * mb::GROUP;
                let seam = base + CHAINS - 1;
                if seam < forced {
                    v[seam * WOTS_PRE + XMSS_PRE_BASE + PA_SEAM] = F::one();
                }
                for ht in 0..H {
                    let row = base + CHAINS + ht;
                    if row >= forced {
                        break;
                    }
                    let b = row * WOTS_PRE + XMSS_PRE_BASE;
                    v[b + PA_ROW] = F::one();
                    v[b + PA_HT] = F::new(ht as u32);
                    if ht == 0 {
                        v[b + PA_FIRST] = F::one();
                    }
                    if ht + 1 == H {
                        v[b + PA_LAST] = F::one();
                    } else {
                        v[b + PA_LINK] = F::one();
                    }
                }
            }
            if self.n_tx > 0 {
                let bind = (self.n_tx - 1) * mb::GROUP + CHAINS + H - 1;
                if bind < forced {
                    v[bind * WOTS_PRE + XMSS_PRE_BASE + PA_RSDBIND] = F::one();
                }
            }
        }
        Some(RowMajorMatrix::new(v, WOTS_PRE))
    }
}

pub struct CompactBlockWotsAir<'a>(pub &'a BlockWotsAir);
impl BaseAir<F> for CompactBlockWotsAir<'_> {
    fn width(&self) -> usize { WOTS_WIDTH - WIDTH + super::block_tx24::compact::WIDTH_COMPACT }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> { self.0.preprocessed_trace() }
}
impl<AB: AirBuilderWithPublicValues<F = F> + PairBuilder> Air<AB> for CompactBlockWotsAir<'_> {
    fn eval(&self, builder: &mut AB) { self.0.eval_layout::<true, AB>(builder) }
}
impl<AB: AirBuilderWithPublicValues<F = F> + PairBuilder> Air<AB> for BlockWotsAir {
    fn eval(&self, builder: &mut AB) {
        self.eval_layout::<false, AB>(builder)
    }
}
impl BlockWotsAir {
    fn eval_layout<const COMPACT: bool, AB: AirBuilderWithPublicValues<F = F> + PairBuilder>(&self, builder: &mut AB) {
        let block_width = if COMPACT { super::block_tx24::compact::WIDTH_COMPACT } else { WIDTH };
        self.inner.eval_layout::<COMPACT, AB>(builder);
        let owner_pi: Vec<AB::Expr> = (0..N2).map(|i| builder.public_values()[4 * N2 + 6 + i].into()).collect();
        let msd: Vec<AB::Expr> = (0..N2).map(|i| builder.public_values()[6 * N2 + 6 + i].into()).collect();
        // With the auth path constrained, owner_digest binds the root set, so the batch's ends-set
        // digest is left unbound; welding both to the same input would be unsatisfiable.
        let esd_target: Option<&[AB::Expr]> = if XMSS_CONSTRAIN { None } else { Some(&owner_pi) };
        mb::eval_embedded(builder, &self.inner.c, self.n_tx, block_width, PRE, esd_target, &msd);
        if XMSS_CONSTRAIN {
            eval_xmss_inline(builder, &self.inner.c, &owner_pi, block_width);
        }
    }
}

/// Builds the combined trace; returns it with the initial and final state roots.
pub fn build_trace_wots(
    c: &Consts24,
    depth: usize,
    emission: u64,
    segs: &[Seg],
    sigmas: &[[Word12; CHAINS]],
    digits: &[[u32; CHAINS]],
    kps: &[KpSeed],
) -> (RowMajorMatrix<F>, Word12, Word12) {
    build_trace_wots_nreal(c, depth, emission, segs, sigmas, digits, kps, sigmas.len(), None)
}

#[allow(clippy::too_many_arguments)]
pub fn build_trace_wots_nreal(
    c: &Consts24,
    depth: usize,
    emission: u64,
    segs: &[Seg],
    sigmas: &[[Word12; CHAINS]],
    digits: &[[u32; CHAINS]],
    kps: &[KpSeed],
    n_real: usize,
    xmss: Option<&XmssWitness>,
) -> (RowMajorMatrix<F>, Word12, Word12) {
    let n_tx = sigmas.len();
    let real = segs.len() * (depth + 2);
    let forced = core::cmp::max(real, n_tx * mb::GROUP).next_power_of_two();
    let msgs: Vec<Word12> = digits.iter().take(n_real).map(|d| mb::sig_message(c, d)).collect();
    let active: Vec<bool> = segs.iter().enumerate().map(|(si, _)| si == 0 || (si - 1) / 2 < n_real).collect();
    build_trace_wots_layout(c, depth, emission, segs, sigmas, digits, kps, n_real, xmss, &active, &[])
}

#[allow(clippy::too_many_arguments)]
pub fn build_trace_wots_layout(
    c: &Consts24,
    depth: usize,
    emission: u64,
    segs: &[Seg],
    sigmas: &[[Word12; CHAINS]],
    digits: &[[u32; CHAINS]],
    kps: &[KpSeed],
    n_real: usize,
    xmss: Option<&XmssWitness>,
    active: &[bool],
    txfe: &[(u64, u64)],
) -> (RowMajorMatrix<F>, Word12, Word12) {
    let n_tx = sigmas.len();
    let real = segs.len() * (depth + 2);
    let forced = core::cmp::max(real, n_tx * mb::GROUP).next_power_of_two();
    let msgs: Vec<Word12> = digits.iter().take(n_real).map(|d| mb::sig_message(c, d)).collect();
    let (bt, r, rp) = crate::air::block_tx24::build_trace_expiry(c, depth, emission, segs, &msgs, n_tx * mb::GROUP, active, txfe, 0);
    assert_eq!(bt.values.len() / WIDTH, forced, "block trace height matches forced height");
    let (mt, _esd, _msd) = mb::build_trace_nreal(c, sigmas, digits, kps, n_real);
    assert_eq!(mt.values.len() / mb::WIDTH, forced, "mb trace height matches forced height");
    let mut v = vec![F::zero(); forced * WOTS_WIDTH];
    for row in 0..forced {
        for cc in 0..WIDTH {
            v[row * WOTS_WIDTH + cc] = bt.values[row * WIDTH + cc];
        }
        for cc in 0..mb::WIDTH {
            v[row * WOTS_WIDTH + WIDTH + cc] = mt.values[row * mb::WIDTH + cc];
        }
    }
    let _rsd = fill_xmss_all(&mut v, forced, c, sigmas, digits, kps, xmss, n_real);
    (RowMajorMatrix::new(v, WOTS_WIDTH), r, rp)
}

#[allow(clippy::too_many_arguments)]
pub fn build_trace_wots_on(
    c: &Consts24,
    depth: usize,
    emission: u64,
    segs: &[Seg],
    sigmas: &[[Word12; CHAINS]],
    digits: &[[u32; CHAINS]],
    kps: &[KpSeed],
    start: &crate::indexed_tree_w24::BlockStateTree,
) -> (RowMajorMatrix<F>, Word12, Word12) {
    build_trace_wots_on_nreal(c, depth, emission, segs, sigmas, digits, kps, sigmas.len(), start)
}

#[allow(clippy::too_many_arguments)]
pub fn build_trace_wots_on_nreal(
    c: &Consts24,
    depth: usize,
    emission: u64,
    segs: &[Seg],
    sigmas: &[[Word12; CHAINS]],
    digits: &[[u32; CHAINS]],
    kps: &[KpSeed],
    n_real: usize,
    start: &crate::indexed_tree_w24::BlockStateTree,
) -> (RowMajorMatrix<F>, Word12, Word12) {
    let active: Vec<bool> = segs.iter().enumerate().map(|(si, _)| si == 0 || (si - 1) / 2 < n_real).collect();
    build_trace_wots_on_active(c, depth, emission, segs, sigmas, digits, kps, n_real, &active, start, None, &[], 0)
}

#[allow(clippy::too_many_arguments)]
pub fn build_trace_wots_on_active(
    c: &Consts24,
    depth: usize,
    emission: u64,
    segs: &[Seg],
    sigmas: &[[Word12; CHAINS]],
    digits: &[[u32; CHAINS]],
    kps: &[KpSeed],
    n_real: usize,
    active: &[bool],
    start: &crate::indexed_tree_w24::BlockStateTree,
    xmss: Option<&XmssWitness>,
    txfe: &[(u64, u64)],
    block_height: u64,
) -> (RowMajorMatrix<F>, Word12, Word12) {
    let (witnesses, r_old, r_new) = crate::air::block_tx24::roots_and_witnesses(c, segs, start, active);
    build_trace_wots_from_witnesses(c, depth, emission, segs, sigmas, digits, kps, n_real, active, xmss, txfe, block_height, &witnesses, r_old, r_new)
}

#[allow(clippy::too_many_arguments)]
pub fn build_trace_wots_from_witnesses(
    c: &Consts24,
    depth: usize,
    emission: u64,
    segs: &[Seg],
    sigmas: &[[Word12; CHAINS]],
    digits: &[[u32; CHAINS]],
    kps: &[KpSeed],
    n_real: usize,
    active: &[bool],
    xmss: Option<&XmssWitness>,
    txfe: &[(u64, u64)],
    block_height: u64,
    witnesses: &[crate::air::block_tx24::SegWitness],
    r_old: Word12,
    r_new: Word12,
) -> (RowMajorMatrix<F>, Word12, Word12) {
    let n_tx = sigmas.len();
    let real = segs.len() * (depth + 2);
    let forced = core::cmp::max(real, n_tx * mb::GROUP).next_power_of_two();
    let msgs: Vec<Word12> = digits.iter().take(n_real).map(|d| mb::sig_message(c, d)).collect();
    let (bt, r, rp) =
        crate::air::block_tx24::build_from_witnesses(c, depth, emission, segs, &msgs, n_tx * mb::GROUP, active, txfe, block_height, witnesses, r_old, r_new);
    assert_eq!(bt.values.len() / WIDTH, forced, "block trace height matches forced height");
    let (mt, _esd, _msd) = mb::build_trace_nreal(c, sigmas, digits, kps, n_real);
    assert_eq!(mt.values.len() / mb::WIDTH, forced, "mb trace height matches forced height");
    let mut v = vec![F::zero(); forced * WOTS_WIDTH];
    for row in 0..forced {
        for cc in 0..WIDTH {
            v[row * WOTS_WIDTH + cc] = bt.values[row * WIDTH + cc];
        }
        for cc in 0..mb::WIDTH {
            v[row * WOTS_WIDTH + WIDTH + cc] = mt.values[row * mb::WIDTH + cc];
        }
    }
    let _rsd = fill_xmss_all(&mut v, forced, c, sigmas, digits, kps, xmss, n_real);
    (RowMajorMatrix::new(v, WOTS_WIDTH), r, rp)
}

fn eval_xmss_inline<AB: p3_air::AirBuilderWithPublicValues<F = F> + p3_air::PairBuilder>(
    builder: &mut AB,
    c: &Consts24,
    owner_pi: &[AB::Expr],
    block_width: usize,
) {
    use crate::poseidon2_w24::{emit_perm, pend_out};
    let xmss_base = block_width + mb::WIDTH;
    let main = builder.main();
    let pre = builder.preprocessed();
    let (local, next) = (main.row_slice(0), main.row_slice(1));
    let prow = pre.row_slice(0);
    let l = |i: usize| -> AB::Expr { local[xmss_base + i].into() };
    let n = |i: usize| -> AB::Expr { next[xmss_base + i].into() };
    let p = |i: usize| -> AB::Expr { prow[XMSS_PRE_BASE + i].into() };

    let one = AB::Expr::one();
    let sel = p(PA_ROW);
    let bit = l(A_BIT);

    builder.assert_zero(sel.clone() * bit.clone() * (bit.clone() - one.clone()));

    for i in 0..N2 {
        let node = l(A_NODE + i);
        let sib = l(A_SIB + i);
        let left = bit.clone() * sib.clone() + (one.clone() - bit.clone()) * node.clone();
        let right = bit.clone() * node + (one.clone() - bit.clone()) * sib;
        builder.assert_zero(sel.clone() * (l(A_IN + i) - left));
        builder.assert_zero(sel.clone() * (l(A_IN + N2 + i) - right));
    }

    let inner_in: [AB::Expr; W2] = core::array::from_fn(|i| l(A_IN + i));
    let lx = |i: usize| -> AB::Expr { local[i].into() };
    let inner_out = emit_perm(builder, c, inner_in, xmss_base + A_IPERM, &lx);

    let dom = AB::Expr::from(F::new(crate::xmss_w24::DOM_TREE));
    let outer_in: [AB::Expr; W2] = core::array::from_fn(|i| {
        if i < N2 {
            inner_out[i].clone()
        } else if i == N2 {
            dom.clone()
        } else if i == N2 + 1 {
            p(PA_HT)
        } else if i == N2 + 2 {
            l(A_PIDX)
        } else if i < N2 + 3 + XKP {
            l(A_KPX + (i - (N2 + 3)))
        } else {
            AB::Expr::zero()
        }
    });
    let outer_out = emit_perm(builder, c, outer_in, xmss_base + A_OPERM, &lx);
    let _ = pend_out;

    let seam = p(PA_SEAM);
    for i in 0..N2 {
        let cpk_out: AB::Expr = local[block_width + mb::CPK + pend_out(i)].into();
        builder.assert_zero(seam.clone() * (n(A_NODE + i) - cpk_out));
    }

    builder.assert_zero(sel.clone() * (l(A_GIDX) - (l(A_PIDX) * AB::Expr::two() + bit)));
    let link = p(PA_LINK);
    builder.assert_zero(link.clone() * (n(A_GIDX) - l(A_PIDX)));
    for i in 0..N2 {
        builder.assert_zero(link.clone() * (n(A_NODE + i) - outer_out[i].clone()));
    }

    for i in 0..XKP {
        builder.assert_zero(link.clone() * (n(A_KPX + i) - l(A_KPX + i)));
    }

    let rsd_in: [AB::Expr; W2] =
        core::array::from_fn(|i| if i < N2 { l(A_RSDL + i) } else { outer_out[i - N2].clone() });
    let rsd_out = emit_perm(builder, c, rsd_in, xmss_base + A_RSDP, &lx);

    let is_real: AB::Expr = local[block_width + mb::IS_REAL].into();
    let last = p(PA_LAST);
    builder.assert_zero(last.clone() * l(A_PIDX));
    let bind = p(PA_RSDBIND);
    for i in 0..N2 {
        let cond = is_real.clone() * rsd_out[i].clone()
            + (one.clone() - is_real.clone()) * l(A_RSDL + i);
        builder.when_first_row().assert_zero(l(A_RSDL + i));
        builder.when_transition().assert_zero(last.clone() * (n(A_RSDL + i) - cond.clone()));
        builder
            .when_transition()
            .assert_zero((one.clone() - last.clone()) * (n(A_RSDL + i) - l(A_RSDL + i)));
        builder.assert_zero(bind.clone() * (cond - owner_pi[i].clone()));
    }
}
