//! Batched XMSS auth-path AIR: folds n WOTS-pk leaves up h tree levels to n XMSS roots in one trace
//! (n groups of GROUP = h.next_power_of_two() rows, the per-group logic of air::xmss_authpath24).
//! Two internal digests keep the public inputs constant in n:
//!   - leaf-set digest: h2-fold from ZERO12 over the n leaves; welds to the owner-set digest of
//!     air::multi_wots_batch24, binding every root's leaf to a verified WOTS pk.
//!   - root-set digest: h2-fold from ZERO12 over the n roots; welds to the block's owner_digest,
//!     since the XMSS roots are the on-chain coin owners.
//! Each path's kp_seed is a witnessed per-row column (distinct keys per spend). Both folds use the
//! same h2-from-ZERO12 convention as owner_acc and block.owner_digest.

use p3_matrix::Matrix;
use p3_field::AbstractField;
use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, AirBuilder, BaseAir};
use p3_matrix::dense::RowMajorMatrix;

use crate::poseidon2_w24::{emit_perm, hash_two_n12, pend_out, perm_block, Consts24, Word12, F, N2, PB2, W2, ZERO12};
use crate::xmss_w24::{tree_tweak, KpSeed, DOM_TREE, KP};

const BIT: usize = 0;
const GIDX: usize = 1;
const PIDX: usize = 2;
const NODE: usize = 3;
const SIB: usize = NODE + N2;
const KPC: usize = SIB + N2;
const IINPUT: usize = KPC + KP;
const IPERM: usize = IINPUT + W2;
const OPERM: usize = IPERM + PB2;
const LSDL: usize = OPERM + PB2;
const LSDP: usize = LSDL + N2;
const RSDL: usize = LSDP + PB2;
const RSDP: usize = RSDL + N2;
pub const WIDTH: usize = RSDP + PB2;
#[inline] fn iout(i: usize) -> usize { IPERM + pend_out(i) }
#[inline] fn oout(i: usize) -> usize { OPERM + pend_out(i) }
#[inline] fn lsd_out(i: usize) -> usize { LSDP + pend_out(i) }
#[inline] fn rsd_out(i: usize) -> usize { RSDP + pend_out(i) }

const P_ACTIVE: usize = 0;
const P_LINK: usize = 1;
const P_LAST: usize = 2;
const P_HEIGHT: usize = 3;
const P_GFIRST: usize = 4;
const P_LSDBIND: usize = 5;
const P_RSDBIND: usize = 6;
const PRE: usize = 7;

fn order(node: &Word12, sib: &Word12, bit: bool) -> [F; W2] {
    let mut s = [F::zero(); W2];
    let (l, r) = if bit { (sib, node) } else { (node, sib) };
    s[..N2].copy_from_slice(l); s[N2..].copy_from_slice(r);
    s
}

/// Native leaf-set and root-set digests plus roots; auths[g] holds path g's h siblings.
pub fn set_digests(c: &Consts24, h: usize, leaves: &[Word12], leaf_indices: &[u32], kps: &[KpSeed], auths: &[Vec<Word12>]) -> (Word12, Word12, Vec<Word12>) {
    let mut lsd = ZERO12; let mut rsd = ZERO12;
    let mut roots = Vec::with_capacity(leaves.len());
    for g in 0..leaves.len() {
        lsd = hash_two_n12(c, &lsd, &leaves[g]);
        let mut node = leaves[g];
        let mut idx = leaf_indices[g] as usize;
        for ht in 0..h {
            let bit = (idx & 1) == 1;
            let inner = perm_block(c, &order(&node, &auths[g][ht], bit)).1;
            let mut oin = [F::zero(); W2];
            oin[..N2].copy_from_slice(&inner);
            oin[N2..].copy_from_slice(&tree_tweak(&kps[g], ht as u32, (idx >> 1) as u32));
            node = perm_block(c, &oin).1;
            idx >>= 1;
        }
        roots.push(node);
        rsd = hash_two_n12(c, &rsd, &node);
    }
    (lsd, rsd, roots)
}

/// Builds the batched auth-path trace; returns it with both digests and the roots.
pub fn build_trace(c: &Consts24, h: usize, leaves: &[Word12], leaf_indices: &[u32], kps: &[KpSeed], auths: &[Vec<Word12>]) -> (RowMajorMatrix<F>, Word12, Word12, Vec<Word12>) {
    let n = leaves.len();
    let group = h.next_power_of_two();
    let rows = (n * group).next_power_of_two();
    let mut v = vec![F::zero(); rows * WIDTH];

    let set = |v: &mut [F], r: usize, node: &Word12, sib: &Word12, bit: bool, gidx: u32, pidx: u32, height: u32, kp: &KpSeed| -> Word12 {
        let b = r * WIDTH;
        v[b + BIT] = F::from_bool(bit);
        v[b + GIDX] = F::new(gidx);
        v[b + PIDX] = F::new(pidx);
        v[b + NODE..b + NODE + N2].copy_from_slice(node);
        v[b + SIB..b + SIB + N2].copy_from_slice(sib);
        v[b + KPC..b + KPC + KP].copy_from_slice(kp);
        let inner_in = order(node, sib, bit);
        v[b + IINPUT..b + IINPUT + W2].copy_from_slice(&inner_in);
        let (iblk, inner_out) = perm_block(c, &inner_in);
        v[b + IPERM..b + IPERM + PB2].copy_from_slice(&iblk);
        let tw = tree_tweak(kp, height, pidx);
        let mut outer_in = [F::zero(); W2];
        outer_in[..N2].copy_from_slice(&inner_out); outer_in[N2..].copy_from_slice(&tw);
        let (oblk, outer_out) = perm_block(c, &outer_in);
        v[b + OPERM..b + OPERM + PB2].copy_from_slice(&oblk);
        outer_out
    };

    let zkp: KpSeed = [F::zero(); KP];
    let mut roots = Vec::with_capacity(n);
    for g in 0..n {
        let base = g * group;
        let mut node = leaves[g];
        let mut idx = leaf_indices[g] as usize;
        for ht in 0..h {
            let bit = (idx & 1) == 1;
            node = set(&mut v, base + ht, &node, &auths[g][ht], bit, idx as u32, (idx >> 1) as u32, ht as u32, &kps[g]);
            idx >>= 1;
        }
        roots.push(node);
        for r in h..group { set(&mut v, base + r, &ZERO12, &ZERO12, false, 0, 0, 0, &zkp); }
    }
    for r in (n * group)..rows { set(&mut v, r, &ZERO12, &ZERO12, false, 0, 0, 0, &zkp); }

    let mut lsd = ZERO12; let mut rsd = ZERO12;
    for r in 0..rows {
        let b = r * WIDTH;
        let local = r % group;
        let g = r / group;
        v[b + LSDL..b + LSDL + N2].copy_from_slice(&lsd);
        v[b + RSDL..b + RSDL + N2].copy_from_slice(&rsd);
        let leaf_row: Word12 = core::array::from_fn(|i| v[b + NODE + i]);
        let root_row: Word12 = core::array::from_fn(|i| v[b + oout(i)]);
        let mut li = [F::zero(); W2]; li[..N2].copy_from_slice(&lsd); li[N2..].copy_from_slice(&leaf_row);
        v[b + LSDP..b + LSDP + PB2].copy_from_slice(&perm_block(c, &li).0);
        let mut ri = [F::zero(); W2]; ri[..N2].copy_from_slice(&rsd); ri[N2..].copy_from_slice(&root_row);
        v[b + RSDP..b + RSDP + PB2].copy_from_slice(&perm_block(c, &ri).0);
        let real = g < n;
        if local == 0 && real { lsd = hash_two_n12(c, &lsd, &leaves[g]); }
        if local == h - 1 && real { rsd = hash_two_n12(c, &rsd, &roots[g]); }
    }
    (RowMajorMatrix::new(v, WIDTH), lsd, rsd, roots)
}

/// Public inputs: leaf_set_digest(12) || root_set_digest(12).
pub fn public_inputs(leaf_set_digest: &Word12, root_set_digest: &Word12) -> Vec<F> {
    let mut v = leaf_set_digest.to_vec();
    v.extend_from_slice(root_set_digest);
    v
}

pub struct MultiXmssAuthPathAir { pub c: Consts24, pub h: usize, pub n: usize }

impl BaseAir<F> for MultiXmssAuthPathAir {
    fn width(&self) -> usize { WIDTH }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let group = self.h.next_power_of_two();
        let rows = (self.n * group).next_power_of_two();
        let mut v = vec![F::zero(); rows * PRE];
        for g in 0..self.n {
            let base = g * group;
            v[base * PRE + P_GFIRST] = F::one();
            for ht in 0..self.h {
                v[(base + ht) * PRE + P_ACTIVE] = F::one();
                v[(base + ht) * PRE + P_HEIGHT] = F::new(ht as u32);
                if ht + 1 < self.h { v[(base + ht) * PRE + P_LINK] = F::one(); }
            }
            v[(base + self.h - 1) * PRE + P_LAST] = F::one();
        }
        let lastbase = (self.n - 1) * group;
        v[lastbase * PRE + P_LSDBIND] = F::one();
        v[(lastbase + self.h - 1) * PRE + P_RSDBIND] = F::one();
        Some(RowMajorMatrix::new(v, PRE))
    }
}

impl<AB: AirBuilderWithPublicValues<F = F> + p3_air::PairBuilder> Air<AB> for MultiXmssAuthPathAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let next = main.row_slice(1);
        let (active, link, last, height, gfirst, lsdbind, rsdbind) = {
            let p = builder.preprocessed();
            let s = p.row_slice(0);
            let e = |i: usize| -> AB::Expr { s[i].into() };
            (e(P_ACTIVE), e(P_LINK), e(P_LAST), e(P_HEIGHT), e(P_GFIRST), e(P_LSDBIND), e(P_RSDBIND))
        };
        let pis: Vec<AB::Expr> = (0..2 * N2).map(|i| builder.public_values()[i].into()).collect();
        let lsd_pi = |i: usize| pis[i].clone();
        let rsd_pi = |i: usize| pis[N2 + i].clone();
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let one = AB::Expr::one();

        let bit = l(BIT);
        let gidx = l(GIDX);
        let pidx = l(PIDX);
        builder.assert_zero(active.clone() * bit.clone() * (bit.clone() - one.clone()));
        builder.assert_zero(active.clone() * (pidx.clone() * AB::Expr::two() + bit.clone() - gidx.clone()));

        for i in 0..N2 {
            let node = l(NODE + i);
            let sib = l(SIB + i);
            builder.assert_eq(l(IINPUT + i), (one.clone() - bit.clone()) * node.clone() + bit.clone() * sib.clone());
            builder.assert_eq(l(IINPUT + N2 + i), (one.clone() - bit.clone()) * sib + bit.clone() * node);
        }
        let inner_in: [AB::Expr; W2] = core::array::from_fn(|i| l(IINPUT + i));
        let _ = emit_perm(builder, &self.c, inner_in, IPERM, &l);

        let dom = AB::Expr::from(F::new(DOM_TREE));
        let outer_in: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i < N2 { l(iout(i)) }
            else if i == N2 { dom.clone() }
            else if i == N2 + 1 { height.clone() }
            else if i == N2 + 2 { pidx.clone() }
            else if i < N2 + 3 + KP { l(KPC + (i - (N2 + 3))) }
            else { AB::Expr::zero() }
        });
        let _ = emit_perm(builder, &self.c, outer_in, OPERM, &l);

        for i in 0..N2 {
            builder.when_transition().assert_zero(link.clone() * (next[NODE + i].into() - l(oout(i))));
        }
        builder.when_transition().assert_zero(link.clone() * (next[GIDX].into() - pidx.clone()));
        builder.assert_zero(last.clone() * pidx.clone());

        let lin: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { l(LSDL + i) } else { l(NODE + (i - N2)) });
        let _ = emit_perm(builder, &self.c, lin, LSDP, &l);
        let rin: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { l(RSDL + i) } else { l(oout(i - N2)) });
        let _ = emit_perm(builder, &self.c, rin, RSDP, &l);
        for i in 0..N2 {
            builder.when_first_row().assert_zero(l(LSDL + i));
            builder.when_first_row().assert_zero(l(RSDL + i));
            builder.when_transition().assert_zero(gfirst.clone() * (next[LSDL + i].into() - l(lsd_out(i))));
            builder.when_transition().assert_zero((one.clone() - gfirst.clone()) * (next[LSDL + i].into() - l(LSDL + i)));
            builder.when_transition().assert_zero(last.clone() * (next[RSDL + i].into() - l(rsd_out(i))));
            builder.when_transition().assert_zero((one.clone() - last.clone()) * (next[RSDL + i].into() - l(RSDL + i)));
            builder.assert_zero(lsdbind.clone() * (l(lsd_out(i)) - lsd_pi(i)));
            builder.assert_zero(rsdbind.clone() * (l(rsd_out(i)) - rsd_pi(i)));
        }
    }
}
