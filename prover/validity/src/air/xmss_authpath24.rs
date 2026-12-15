//! XMSS auth-path AIR (width-24 Poseidon2): the in-circuit tree part of an XMSS signature check.
//! Proves the tweaked Merkle fold from a WOTS leaf public key up `h` levels to the XMSS root (the
//! coin owner), binding `leaf_index` and `kp_seed` into every node. The WOTS leaf side is proven by
//! `air::wots_endpoint24` and `air::wots_pk24`.
//! Each active row folds one level: `inner = h2(order(node, sib; bit))`, then the tweaked
//! `out = h2(inner, [DOM_TREE, height, parent_index, kp_seed(4), 0])`. `gidx` is the node index in
//! its level, `bit = gidx mod 2` picks the order, `pidx = gidx div 2` is the parent index, and
//! `next.gidx == pidx`. Row 0 pins `gidx == leaf_index`; the last active row pins `pidx == 0`
//! (so the index is a valid h-bit value) and `out == root`.
//! `h` need not be a power of two; padding rows are inert. The consensus height is 16.

use p3_matrix::Matrix;
use p3_field::AbstractField;
use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, AirBuilder, BaseAir};
use p3_matrix::dense::RowMajorMatrix;

use crate::poseidon2_w24::{emit_perm, pend_out, perm_block, Consts24, Word12, F, N2, PB2, W2};
use crate::xmss_w24::{tree_tweak, KpSeed, DOM_TREE, KP};

const BIT: usize = 0;
const GIDX: usize = 1;
const PIDX: usize = 2;
const NODE: usize = 3;
const SIB: usize = NODE + N2;
const IINPUT: usize = SIB + N2;
const IPERM: usize = IINPUT + W2;
const OPERM: usize = IPERM + PB2;
pub const WIDTH: usize = OPERM + PB2;
#[inline] fn iout(i: usize) -> usize { IPERM + pend_out(i) }
#[inline] fn oout(i: usize) -> usize { OPERM + pend_out(i) }

const P_ACTIVE: usize = 0;
const P_LINK: usize = 1;
const P_LAST: usize = 2;
const P_HEIGHT: usize = 3;
const PRE: usize = 4;

fn order(node: &Word12, sib: &Word12, bit: bool) -> [F; W2] {
    let mut s = [F::zero(); W2];
    let (l, r) = if bit { (sib, node) } else { (node, sib) };
    s[..N2].copy_from_slice(l);
    s[N2..].copy_from_slice(r);
    s
}

/// Builds the auth-path trace from `h` siblings (leaf level up); returns it with the root.
pub fn build_trace(
    c: &Consts24,
    h: usize,
    leaf_pk: &Word12,
    leaf_index: u32,
    kp: &KpSeed,
    auth: &[Word12],
) -> (RowMajorMatrix<F>, Word12) {
    assert_eq!(auth.len(), h, "auth path must have one sibling per level");
    let rows = h.next_power_of_two();
    let mut v = vec![F::zero(); rows * WIDTH];

    let set = |v: &mut [F], r: usize, node: &Word12, sib: &Word12, bit: bool, gidx: u32, pidx: u32, height: u32| {
        let b = r * WIDTH;
        v[b + BIT] = F::from_bool(bit);
        v[b + GIDX] = F::new(gidx);
        v[b + PIDX] = F::new(pidx);
        v[b + NODE..b + NODE + N2].copy_from_slice(node);
        v[b + SIB..b + SIB + N2].copy_from_slice(sib);
        let inner_in = order(node, sib, bit);
        v[b + IINPUT..b + IINPUT + W2].copy_from_slice(&inner_in);
        let (iblk, inner_out) = perm_block(c, &inner_in);
        v[b + IPERM..b + IPERM + PB2].copy_from_slice(&iblk);
        let tw = tree_tweak(kp, height, pidx);
        let mut outer_in = [F::zero(); W2];
        outer_in[..N2].copy_from_slice(&inner_out);
        outer_in[N2..].copy_from_slice(&tw);
        let (oblk, outer_out) = perm_block(c, &outer_in);
        v[b + OPERM..b + OPERM + PB2].copy_from_slice(&oblk);
        outer_out
    };

    let mut node = *leaf_pk;
    let mut idx = leaf_index as usize;
    for ht in 0..h {
        let bit = (idx & 1) == 1;
        let pidx = (idx >> 1) as u32;
        node = set(&mut v, ht, &node, &auth[ht], bit, idx as u32, pidx, ht as u32);
        idx >>= 1;
    }
    let root = node;
    let z = Word12::default();
    for r in h..rows {
        let _ = set(&mut v, r, &z, &z, false, 0, 0, 0);
    }
    (RowMajorMatrix::new(v, WIDTH), root)
}

pub struct XmssAuthPathAir { pub c: Consts24, pub h: usize }

impl BaseAir<F> for XmssAuthPathAir {
    fn width(&self) -> usize { WIDTH }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let rows = self.h.next_power_of_two();
        let mut v = vec![F::zero(); rows * PRE];
        for ht in 0..self.h {
            v[ht * PRE + P_ACTIVE] = F::one();
            v[ht * PRE + P_HEIGHT] = F::new(ht as u32);
            if ht + 1 < self.h { v[ht * PRE + P_LINK] = F::one(); }
        }
        v[(self.h - 1) * PRE + P_LAST] = F::one();
        Some(RowMajorMatrix::new(v, PRE))
    }
}

impl<AB: AirBuilderWithPublicValues<F = F> + p3_air::PairBuilder> Air<AB> for XmssAuthPathAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let next = main.row_slice(1);
        let (active, link, last, height) = {
            let p = builder.preprocessed();
            let s = p.row_slice(0);
            (s[P_ACTIVE].into(), s[P_LINK].into(), s[P_LAST].into(), s[P_HEIGHT].into())
        };
        let pis: Vec<AB::Expr> = (0..N2 + 1 + KP + N2).map(|i| builder.public_values()[i].into()).collect();
        let leaf_pk = |i: usize| pis[i].clone();
        let leaf_index: AB::Expr = pis[N2].clone();
        let kp = |i: usize| pis[N2 + 1 + i].clone();
        let root = |i: usize| pis[N2 + 1 + KP + i].clone();
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let one = AB::Expr::one();

        let bit = l(BIT);
        let gidx = l(GIDX);
        let pidx = l(PIDX);

        let active: AB::Expr = active;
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
            else if i < N2 + 3 + KP { kp(i - (N2 + 3)) }
            else { AB::Expr::zero() }
        });
        let _ = emit_perm(builder, &self.c, outer_in, OPERM, &l);

        for i in 0..N2 { builder.when_first_row().assert_eq(l(NODE + i), leaf_pk(i)); }
        builder.when_first_row().assert_eq(gidx.clone(), leaf_index);

        for i in 0..N2 {
            builder.when_transition().assert_zero(link.clone() * (next[NODE + i].into() - l(oout(i))));
        }
        builder.when_transition().assert_zero(link.clone() * (next[GIDX].into() - pidx.clone()));

        builder.assert_zero(last.clone() * pidx.clone());
        for i in 0..N2 { builder.assert_zero(last.clone() * (l(oout(i)) - root(i))); }
    }
}
