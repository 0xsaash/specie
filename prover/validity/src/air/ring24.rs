//! Width-24 coinbase-ring slot-update AIR (spec section 6); the only ring AIR.
//! A two-leaf Merkle fold over a depth-7 ring (mainnet) proves `leaf_old -> Q` and `leaf_new -> Q'`
//! up the same slot path, and a SLOT accumulator exposes the slot index (`height mod 128`).
//! Preprocessed FOLD/LAST/POW selectors drive the fold, so the constraints do not depend on the
//! depth and one recursive verifier serves every network; mainnet uses an 8-row trace (7 real,
//! 1 pad), smaller test networks use shallower rings.
//! Public inputs: leaf_old(12) | leaf_new(12) | Q(12) | Q'(12) | slot(1).

use p3_air::AirBuilderWithPublicValues;
use p3_air::PairBuilder;
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, pend_out, perm_block, Consts24, Word12, N2, PB2, W2};
use crate::ring_w24::RING_DEPTH;

const BIT: usize = 0;
const ONODE: usize = 1;
const NNODE: usize = ONODE + N2;
const SIB: usize = NNODE + N2;
const OIN: usize = SIB + N2;
const NIN: usize = OIN + W2;
const OPERM: usize = NIN + W2;
const NPERM: usize = OPERM + PB2;
const SLOT: usize = NPERM + PB2;
pub const WIDTH: usize = SLOT + 1;
/// Column of the slot accumulator, exposed so tests can corrupt it in isolation.
pub const SLOT_COL: usize = SLOT;
/// Column of the old-fold running node, which starts at leaf_old.
pub const ONODE_COL: usize = ONODE;
#[inline]
fn o_out(i: usize) -> usize {
    OPERM + pend_out(i)
}
#[inline]
fn n_out(i: usize) -> usize {
    NPERM + pend_out(i)
}

const FOLD: usize = 0;
const LAST: usize = 1;
const POW: usize = 2;
/// Width of the preprocessed trace (FOLD, LAST, POW), public so the wrap can size its verifier.
pub const PRE: usize = 3;
/// Trace rows for a ring of the given depth: padded to a power of two, at least 2.
pub fn trace_rows(depth: usize) -> usize { core::cmp::max(2, depth.next_power_of_two()) }
/// Trace rows at the mainnet ring depth of 7.
pub const ROWS: usize = 8;

fn order(node: &Word12, sib: &Word12, bit: bool) -> [F; W2] {
    let mut s = [F::zero(); W2];
    let (l, r) = if bit { (sib, node) } else { (node, sib) };
    s[..N2].copy_from_slice(l);
    s[N2..].copy_from_slice(r);
    s
}

/// Native two-leaf fold over one slot path, returning (Q, Q').
pub fn roots(c: &Consts24, leaf_old: &Word12, leaf_new: &Word12, sibs: &[Word12], bits: &[bool]) -> (Word12, Word12) {
    let mut o = *leaf_old;
    let mut n = *leaf_new;
    for r in 0..sibs.len() {
        o = perm_block(c, &order(&o, &sibs[r], bits[r])).1;
        n = perm_block(c, &order(&n, &sibs[r], bits[r])).1;
    }
    (o, n)
}

pub fn build_trace(c: &Consts24, leaf_old: &Word12, leaf_new: &Word12, sibs: &[Word12], bits: &[bool]) -> RowMajorMatrix<F> {
    let depth = sibs.len();
    let trace = trace_rows(depth);
    let mut v = vec![F::zero(); trace * WIDTH];
    let (mut onode, mut nnode) = (*leaf_old, *leaf_new);
    let mut slot_acc = 0u32;
    for r in 0..depth {
        let b = r * WIDTH;
        v[b + BIT] = F::from_bool(bits[r]);
        v[b + SLOT] = F::new(slot_acc);
        if bits[r] {
            slot_acc += 1 << r;
        }
        v[b + ONODE..b + ONODE + N2].copy_from_slice(&onode);
        v[b + NNODE..b + NNODE + N2].copy_from_slice(&nnode);
        v[b + SIB..b + SIB + N2].copy_from_slice(&sibs[r]);
        let oin = order(&onode, &sibs[r], bits[r]);
        let nin = order(&nnode, &sibs[r], bits[r]);
        v[b + OIN..b + OIN + W2].copy_from_slice(&oin);
        v[b + NIN..b + NIN + W2].copy_from_slice(&nin);
        v[b + OPERM..b + OPERM + PB2].copy_from_slice(&perm_block(c, &oin).0);
        v[b + NPERM..b + NPERM + PB2].copy_from_slice(&perm_block(c, &nin).0);
        onode = perm_block(c, &oin).1;
        nnode = perm_block(c, &nin).1;
    }
    let zb = perm_block(c, &[F::zero(); W2]).0;
    for r in depth..trace {
        let b = r * WIDTH;
        v[b + SLOT] = F::new(slot_acc);
        v[b + OPERM..b + OPERM + PB2].copy_from_slice(&zb);
        v[b + NPERM..b + NPERM + PB2].copy_from_slice(&zb);
    }
    RowMajorMatrix::new(v, WIDTH)
}

/// Public inputs in order: leaf_old, leaf_new, Q, Q', slot.
pub fn public_inputs(leaf_old: &Word12, leaf_new: &Word12, q: &Word12, q_new: &Word12, slot: u64) -> Vec<F> {
    let mut v = leaf_old.to_vec();
    v.extend_from_slice(leaf_new);
    v.extend_from_slice(q);
    v.extend_from_slice(q_new);
    v.push(F::new(slot as u32));
    v
}

pub struct Ring24Air {
    pub c: Consts24,
    pub depth: usize,
}

impl Ring24Air {
    /// Ring AIR at the mainnet depth.
    pub fn new(c: Consts24) -> Self { Self { c, depth: RING_DEPTH } }
    /// Ring AIR at an explicit per-network depth.
    pub fn new_with_depth(c: Consts24, depth: usize) -> Self { Self { c, depth } }
}

impl BaseAir<F> for Ring24Air {
    fn width(&self) -> usize {
        WIDTH
    }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let trace = trace_rows(self.depth);
        let mut v = vec![F::zero(); trace * PRE];
        for r in 0..self.depth {
            v[r * PRE + FOLD] = F::one();
            v[r * PRE + POW] = F::new(1u32 << r);
        }
        v[(self.depth - 1) * PRE + LAST] = F::one();
        Some(RowMajorMatrix::new(v, PRE))
    }
}

impl<AB: AirBuilderWithPublicValues<F = F> + PairBuilder> Air<AB> for Ring24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let next = main.row_slice(1);
        let (fold, last, pow) = {
            let p = builder.preprocessed();
            let s = p.row_slice(0);
            let (f, la, po): (AB::Expr, AB::Expr, AB::Expr) = (s[FOLD].into(), s[LAST].into(), s[POW].into());
            (f, la, po)
        };
        let pis = builder.public_values();
        let leaf_old: Vec<AB::Expr> = (0..N2).map(|i| pis[i].into()).collect();
        let leaf_new: Vec<AB::Expr> = (0..N2).map(|i| pis[N2 + i].into()).collect();
        let q: Vec<AB::Expr> = (0..N2).map(|i| pis[2 * N2 + i].into()).collect();
        let q_new: Vec<AB::Expr> = (0..N2).map(|i| pis[3 * N2 + i].into()).collect();
        let slot_pi: AB::Expr = pis[4 * N2].into();
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let one = AB::Expr::one();
        let fold: AB::Expr = fold;
        let last: AB::Expr = last;

        let oin: [AB::Expr; W2] = core::array::from_fn(|i| l(OIN + i));
        let nin: [AB::Expr; W2] = core::array::from_fn(|i| l(NIN + i));
        let _ = emit_perm(builder, &self.c, oin, OPERM, &l);
        let _ = emit_perm(builder, &self.c, nin, NPERM, &l);

        let bit = l(BIT);
        builder.assert_zero(fold.clone() * bit.clone() * (bit.clone() - one.clone()));
        for i in 0..N2 {
            let sib = l(SIB + i);
            let onode = l(ONODE + i);
            let nnode = l(NNODE + i);
            builder.assert_zero(fold.clone() * (l(OIN + i) - ((one.clone() - bit.clone()) * onode.clone() + bit.clone() * sib.clone())));
            builder.assert_zero(fold.clone() * (l(OIN + N2 + i) - ((one.clone() - bit.clone()) * sib.clone() + bit.clone() * onode)));
            builder.assert_zero(fold.clone() * (l(NIN + i) - ((one.clone() - bit.clone()) * nnode.clone() + bit.clone() * sib.clone())));
            builder.assert_zero(fold.clone() * (l(NIN + N2 + i) - ((one.clone() - bit.clone()) * sib + bit.clone() * nnode)));
        }

        for i in 0..N2 {
            builder.when_first_row().assert_eq(l(ONODE + i), leaf_old[i].clone());
            builder.when_first_row().assert_eq(l(NNODE + i), leaf_new[i].clone());
            let cont = fold.clone() * (one.clone() - last.clone());
            builder.when_transition().assert_zero(cont.clone() * (next[ONODE + i].into() - l(o_out(i))));
            builder.when_transition().assert_zero(cont * (next[NNODE + i].into() - l(n_out(i))));
            builder.assert_zero(last.clone() * (l(o_out(i)) - q[i].clone()));
            builder.assert_zero(last.clone() * (l(n_out(i)) - q_new[i].clone()));
        }

        builder.when_first_row().assert_zero(l(SLOT));
        builder.when_transition().assert_zero(fold.clone() * (next[SLOT].into() - l(SLOT) - bit.clone() * pow.clone()));
        builder.assert_zero(last * (slot_pi - l(SLOT) - bit * pow));
    }
}
