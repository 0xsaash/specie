//! Merged batched spend-owner AIR: the full per-spend derivation ends -> owner (WOTS pk, which is the
//! tree leaf) -> XMSS root for n spends in one trace, so batched authorization is one component
//! proof instead of two (multi_wots_batch24 plus multi_xmss_authpath24).
//! Each spend takes a GROUP=256-row group. Rows 0..131 fold the 133 chain ends
//! (acc_0 = ends[0], acc_{r+1} = h2(acc_r, ends[r+1])). Row 132 compresses against
//! [DOM_PK, kp_wots(5), 0^6] to give the owner. Rows 133..133+h-1 fold the auth path
//! (inner = h2(order(node, sib; bit)), outer = h2(inner, tree_tweak(kp_xmss, ht, pidx))) from the
//! owner up to the root. Three internal digests (h2-fold from ZERO12) keep the public inputs
//! constant in n: owner-set (welds to the signature proof), root-set (welds to block.owner_digest)
//! and ends-set.

use p3_matrix::Matrix;
use p3_field::AbstractField;
use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, AirBuilder, BaseAir};
use p3_matrix::dense::RowMajorMatrix;

use crate::poseidon2_w24::{emit_perm, hash_two_n12, pend_out, perm_block, Consts24, Word12, F, N2, PB2, W2, ZERO12};
use crate::wots_w24::{pk_tag, KpSeed as WKp, CHAINS, DOM_PK, KP as WKP};
use crate::xmss_w24::{tree_tweak, KpSeed as XKp, DOM_TREE, KP as XKP};

const BIT: usize = 0;
const GIDX: usize = 1;
const PIDX: usize = 2;
const NODE: usize = 3;
const SIB: usize = NODE + N2;
const KPX: usize = SIB + N2;
const IINPUT: usize = KPX + XKP;
const IPERM: usize = IINPUT + W2;
const OPERM: usize = IPERM + PB2;
const OSDL: usize = OPERM + PB2;
const OSDP: usize = OSDL + N2;
const RSDL: usize = OSDP + PB2;
const RSDP: usize = RSDL + N2;
const ESDL: usize = RSDP + PB2;
const ESDP: usize = ESDL + N2;
pub const WIDTH: usize = ESDP + PB2;
#[inline] fn iout(i: usize) -> usize { IPERM + pend_out(i) }
#[inline] fn oout(i: usize) -> usize { OPERM + pend_out(i) }
#[inline] fn osd_out(i: usize) -> usize { OSDP + pend_out(i) }
#[inline] fn rsd_out(i: usize) -> usize { RSDP + pend_out(i) }
#[inline] fn esd_out(i: usize) -> usize { ESDP + pend_out(i) }

/// Rows per spend: 133 pk rows plus the auth path, padded to a power of two.
pub const GROUP: usize = 256;
const PK_FOLD: usize = CHAINS - 1;
const PK_TAG: usize = PK_FOLD;
const TREE0: usize = PK_TAG + 1;

const P_PKFOLD: usize = 0;
const P_PKTAG: usize = 1;
const P_TREE: usize = 2;
const P_TLINK: usize = 3;
const P_TLAST: usize = 4;
const P_HEIGHT: usize = 5;
const P_LEAF: usize = 6;
const P_OSDBIND: usize = 7;
const P_RSDBIND: usize = 8;
const PRE: usize = 9;

fn order(node: &Word12, sib: &Word12, bit: bool) -> [F; W2] {
    let mut s = [F::zero(); W2];
    let (l, r) = if bit { (sib, node) } else { (node, sib) };
    s[..N2].copy_from_slice(l); s[N2..].copy_from_slice(r);
    s
}

/// Native owner-set, root-set and ends-set digests plus roots, folded with h2 from ZERO12.
pub fn set_digests(c: &Consts24, h: usize, ends_per_sig: &[[Word12; CHAINS]], kw: &[WKp], leaf_indices: &[u32], kx: &[XKp], auths: &[Vec<Word12>]) -> (Word12, Word12, Word12, Vec<Word12>) {
    let mut osd = ZERO12; let mut rsd = ZERO12; let mut esd = ZERO12;
    let mut roots = Vec::with_capacity(ends_per_sig.len());
    for g in 0..ends_per_sig.len() {
        esd = hash_two_n12(c, &esd, &crate::air::wots_pk24::ends_digest(c, &ends_per_sig[g]));
        let owner = crate::wots_w24::compress_pk(c, &ends_per_sig[g], &kw[g]);
        osd = hash_two_n12(c, &osd, &owner);
        let mut node = owner;
        let mut idx = leaf_indices[g] as usize;
        for ht in 0..h {
            let bit = (idx & 1) == 1;
            let inner = perm_block(c, &order(&node, &auths[g][ht], bit)).1;
            let mut oin = [F::zero(); W2];
            oin[..N2].copy_from_slice(&inner);
            oin[N2..].copy_from_slice(&tree_tweak(&kx[g], ht as u32, (idx >> 1) as u32));
            node = perm_block(c, &oin).1;
            idx >>= 1;
        }
        roots.push(node);
        rsd = hash_two_n12(c, &rsd, &node);
    }
    (osd, rsd, esd, roots)
}

/// Builds the batched spend-owner trace; returns it with the three set digests and roots.
#[allow(clippy::too_many_arguments)]
pub fn build_trace(c: &Consts24, h: usize, ends_per_sig: &[[Word12; CHAINS]], kw: &[WKp], leaf_indices: &[u32], kx: &[XKp], auths: &[Vec<Word12>]) -> (RowMajorMatrix<F>, Word12, Word12, Word12, Vec<Word12>) {
    let n = ends_per_sig.len();
    let rows = (n * GROUP).next_power_of_two();
    let mut v = vec![F::zero(); rows * WIDTH];

    let fill = |v: &mut [F], r: usize, node: &Word12, sib: &Word12, kpx: &XKp, bit: bool, gidx: u32, pidx: u32, height: u32, tree: bool| -> (Word12, Word12) {
        let b = r * WIDTH;
        v[b + BIT] = F::from_bool(bit);
        v[b + GIDX] = F::new(gidx);
        v[b + PIDX] = F::new(pidx);
        v[b + NODE..b + NODE + N2].copy_from_slice(node);
        v[b + SIB..b + SIB + N2].copy_from_slice(sib);
        v[b + KPX..b + KPX + XKP].copy_from_slice(kpx);
        let inner_in = if tree { order(node, sib, bit) } else { let mut s = [F::zero(); W2]; s[..N2].copy_from_slice(node); s[N2..].copy_from_slice(sib); s };
        v[b + IINPUT..b + IINPUT + W2].copy_from_slice(&inner_in);
        let (iblk, inner_out) = perm_block(c, &inner_in);
        v[b + IPERM..b + IPERM + PB2].copy_from_slice(&iblk);
        let mut oin = [F::zero(); W2];
        oin[..N2].copy_from_slice(&inner_out);
        oin[N2] = F::new(DOM_TREE); oin[N2 + 1] = F::new(height); oin[N2 + 2] = F::new(pidx);
        oin[N2 + 3..N2 + 3 + XKP].copy_from_slice(kpx);
        let (oblk, outer_out) = perm_block(c, &oin);
        v[b + OPERM..b + OPERM + PB2].copy_from_slice(&oblk);
        (inner_out, outer_out)
    };

    let zx: XKp = [F::zero(); XKP];
    let mut owners = Vec::with_capacity(n);
    let mut roots = Vec::with_capacity(n);
    let mut ends_dg = Vec::with_capacity(n);
    for g in 0..n {
        let base = g * GROUP;
        let mut acc = ends_per_sig[g][0];
        for r in 0..PK_FOLD {
            let (io, _) = fill(&mut v, base + r, &acc, &ends_per_sig[g][r + 1], &kx[g], false, 0, 0, 0, false);
            acc = io;
        }
        ends_dg.push(acc);
        let tag = pk_tag(&kw[g]);
        let (owner, _) = fill(&mut v, base + PK_TAG, &acc, &tag, &kx[g], false, 0, 0, 0, false);
        owners.push(owner);
        let mut node = owner;
        let mut idx = leaf_indices[g] as usize;
        for ht in 0..h {
            let bit = (idx & 1) == 1;
            let (_, oo) = fill(&mut v, base + TREE0 + ht, &node, &auths[g][ht], &kx[g], bit, idx as u32, (idx >> 1) as u32, ht as u32, true);
            node = oo;
            idx >>= 1;
        }
        roots.push(node);
        for r in (TREE0 + h)..GROUP { fill(&mut v, base + r, &ZERO12, &ZERO12, &zx, false, 0, 0, 0, false); }
    }
    for r in (n * GROUP)..rows { fill(&mut v, r, &ZERO12, &ZERO12, &zx, false, 0, 0, 0, false); }

    let mut osd = ZERO12; let mut rsd = ZERO12; let mut esd = ZERO12;
    for r in 0..rows {
        let b = r * WIDTH;
        let local = r % GROUP; let g = r / GROUP; let real = g < n;
        v[b + OSDL..b + OSDL + N2].copy_from_slice(&osd);
        v[b + RSDL..b + RSDL + N2].copy_from_slice(&rsd);
        v[b + ESDL..b + ESDL + N2].copy_from_slice(&esd);
        let owner_row: Word12 = core::array::from_fn(|i| v[b + iout(i)]);
        let root_row: Word12 = core::array::from_fn(|i| v[b + oout(i)]);
        let node_row: Word12 = core::array::from_fn(|i| v[b + NODE + i]);
        let mut oi = [F::zero(); W2]; oi[..N2].copy_from_slice(&osd); oi[N2..].copy_from_slice(&owner_row);
        v[b + OSDP..b + OSDP + PB2].copy_from_slice(&perm_block(c, &oi).0);
        let mut ri = [F::zero(); W2]; ri[..N2].copy_from_slice(&rsd); ri[N2..].copy_from_slice(&root_row);
        v[b + RSDP..b + RSDP + PB2].copy_from_slice(&perm_block(c, &ri).0);
        let mut ei = [F::zero(); W2]; ei[..N2].copy_from_slice(&esd); ei[N2..].copy_from_slice(&node_row);
        v[b + ESDP..b + ESDP + PB2].copy_from_slice(&perm_block(c, &ei).0);
        if local == PK_TAG && real { osd = hash_two_n12(c, &osd, &owners[g]); esd = hash_two_n12(c, &esd, &ends_dg[g]); }
        if local == TREE0 + h - 1 && real { rsd = hash_two_n12(c, &rsd, &roots[g]); }
    }
    (RowMajorMatrix::new(v, WIDTH), osd, rsd, esd, roots)
}

/// Public inputs: owner_set_digest(12) || root_set_digest(12) || ends_set_digest(12).
pub fn public_inputs(osd: &Word12, rsd: &Word12, esd: &Word12) -> Vec<F> {
    let mut v = osd.to_vec(); v.extend_from_slice(rsd); v.extend_from_slice(esd); v
}

pub struct MultiSpendOwnerAir { pub c: Consts24, pub h: usize, pub n: usize }

impl BaseAir<F> for MultiSpendOwnerAir {
    fn width(&self) -> usize { WIDTH }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let rows = (self.n * GROUP).next_power_of_two();
        let mut v = vec![F::zero(); rows * PRE];
        for g in 0..self.n {
            let base = g * GROUP;
            for r in 0..PK_FOLD { v[(base + r) * PRE + P_PKFOLD] = F::one(); }
            v[(base + PK_TAG) * PRE + P_PKTAG] = F::one();
            v[(base + TREE0) * PRE + P_LEAF] = F::one();
            for ht in 0..self.h {
                v[(base + TREE0 + ht) * PRE + P_TREE] = F::one();
                v[(base + TREE0 + ht) * PRE + P_HEIGHT] = F::new(ht as u32);
                if ht + 1 < self.h { v[(base + TREE0 + ht) * PRE + P_TLINK] = F::one(); }
            }
            v[(base + TREE0 + self.h - 1) * PRE + P_TLAST] = F::one();
        }
        let lb = (self.n - 1) * GROUP;
        v[(lb + PK_TAG) * PRE + P_OSDBIND] = F::one();
        v[(lb + TREE0 + self.h - 1) * PRE + P_RSDBIND] = F::one();
        Some(RowMajorMatrix::new(v, PRE))
    }
}

impl<AB: AirBuilderWithPublicValues<F = F> + p3_air::PairBuilder> Air<AB> for MultiSpendOwnerAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let next = main.row_slice(1);
        let (pkfold, pktag, tree, tlink, tlast, height, leaf, osdbind, rsdbind) = {
            let p = builder.preprocessed();
            let s = p.row_slice(0);
            let e = |i: usize| -> AB::Expr { s[i].into() };
            (e(P_PKFOLD), e(P_PKTAG), e(P_TREE), e(P_TLINK), e(P_TLAST), e(P_HEIGHT), e(P_LEAF), e(P_OSDBIND), e(P_RSDBIND))
        };
        let pis: Vec<AB::Expr> = (0..3 * N2).map(|i| builder.public_values()[i].into()).collect();
        let osd_pi = |i: usize| pis[i].clone();
        let rsd_pi = |i: usize| pis[N2 + i].clone();
        let esd_pi = |i: usize| pis[2 * N2 + i].clone();
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let one = AB::Expr::one();
        let pk = pkfold.clone() + pktag.clone();

        let bit = l(BIT);
        builder.assert_zero(tree.clone() * bit.clone() * (bit.clone() - one.clone()));
        builder.assert_zero(tree.clone() * (l(PIDX) * AB::Expr::two() + bit.clone() - l(GIDX)));

        for i in 0..N2 {
            let node = l(NODE + i); let sib = l(SIB + i);
            let tree_left = (one.clone() - bit.clone()) * node.clone() + bit.clone() * sib.clone();
            let tree_right = (one.clone() - bit.clone()) * sib.clone() + bit.clone() * node.clone();
            builder.assert_eq(l(IINPUT + i), pk.clone() * node.clone() + tree.clone() * tree_left);
            builder.assert_eq(l(IINPUT + N2 + i), pk.clone() * sib.clone() + tree.clone() * tree_right);
        }
        let inner_in: [AB::Expr; W2] = core::array::from_fn(|i| l(IINPUT + i));
        let _ = emit_perm(builder, &self.c, inner_in, IPERM, &l);

        let dom = AB::Expr::from(F::new(DOM_TREE));
        let outer_in: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i < N2 { l(iout(i)) }
            else if i == N2 { dom.clone() }
            else if i == N2 + 1 { height.clone() }
            else if i == N2 + 2 { l(PIDX) }
            else if i < N2 + 3 + XKP { l(KPX + (i - (N2 + 3))) }
            else { AB::Expr::zero() }
        });
        let _ = emit_perm(builder, &self.c, outer_in, OPERM, &l);

        let dom_pk = AB::Expr::from(F::new(DOM_PK));
        builder.assert_zero(pktag.clone() * (l(SIB) - dom_pk));
        for i in (1 + WKP)..N2 { builder.assert_zero(pktag.clone() * l(SIB + i)); }

        for i in 0..N2 {
            builder.when_transition().assert_zero(pkfold.clone() * (next[NODE + i].into() - l(iout(i))));
        }
        for i in 0..N2 {
            builder.when_transition().assert_zero(pktag.clone() * (next[NODE + i].into() - l(iout(i))));
        }
        let _ = leaf;
        for i in 0..N2 {
            builder.when_transition().assert_zero(tlink.clone() * (next[NODE + i].into() - l(oout(i))));
        }
        builder.when_transition().assert_zero(tlink.clone() * (next[GIDX].into() - l(PIDX)));
        builder.assert_zero(tlast.clone() * l(PIDX));

        let oin: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { l(OSDL + i) } else { l(iout(i - N2)) });
        let _ = emit_perm(builder, &self.c, oin, OSDP, &l);
        let rin: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { l(RSDL + i) } else { l(oout(i - N2)) });
        let _ = emit_perm(builder, &self.c, rin, RSDP, &l);
        let ein: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { l(ESDL + i) } else { l(NODE + (i - N2)) });
        let _ = emit_perm(builder, &self.c, ein, ESDP, &l);
        for i in 0..N2 {
            builder.when_first_row().assert_zero(l(OSDL + i));
            builder.when_first_row().assert_zero(l(RSDL + i));
            builder.when_first_row().assert_zero(l(ESDL + i));
            builder.when_transition().assert_zero(pktag.clone() * (next[OSDL + i].into() - l(osd_out(i))));
            builder.when_transition().assert_zero((one.clone() - pktag.clone()) * (next[OSDL + i].into() - l(OSDL + i)));
            builder.when_transition().assert_zero(tlast.clone() * (next[RSDL + i].into() - l(rsd_out(i))));
            builder.when_transition().assert_zero((one.clone() - tlast.clone()) * (next[RSDL + i].into() - l(RSDL + i)));
            builder.when_transition().assert_zero(pktag.clone() * (next[ESDL + i].into() - l(esd_out(i))));
            builder.when_transition().assert_zero((one.clone() - pktag.clone()) * (next[ESDL + i].into() - l(ESDL + i)));
            builder.assert_zero(osdbind.clone() * (l(osd_out(i)) - osd_pi(i)));
            builder.assert_zero(rsdbind.clone() * (l(rsd_out(i)) - rsd_pi(i)));
            builder.assert_zero(osdbind.clone() * (l(esd_out(i)) - esd_pi(i)));
        }
    }
}
