//! Width-24 two-leaf Merkle transition AIR for the registry (and nullifier) tree, depth 30 over the
//! 372-bit digest (spec v0.18 def:registry).
//! Folds two leaves up the same path, proving `leaf_old -> old_root` and `leaf_new -> new_root`
//! for an in-place update of one slot.
//! Public inputs: leaf_old(12) | leaf_new(12) | old_root(12) | new_root(12) | index(1).
//! DEPTH = 30 is not a power of two, so the trace pads 30 to 32 rows and an `active` selector gates
//! the fold: `active` folds a real level, `!active` holds the running node. `active` is pinned to
//! exactly `1^DEPTH 0^pad` by boolean, monotone non-increasing, and a running count `cnt` that
//! equals DEPTH on the last row. One `active` column gates both folds, so both leaves traverse a
//! path of the same length. The path index is accumulated and exposed so a composition can weld it.

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, pend_out, perm_block, Consts24, Word12, N2, PB2, W2};
use crate::registry_w24::DEPTH;

const ACTIVE: usize = 0;
const CNT: usize = 1;
pub const CNT_COL: usize = CNT;
const BIT: usize = 2;
const ONODE: usize = 3;
const NNODE: usize = ONODE + N2;
const SIB: usize = NNODE + N2;
const OIN: usize = SIB + N2;
const NIN: usize = OIN + W2;
const OPERM: usize = NIN + W2;
const NPERM: usize = OPERM + PB2;
const IDX: usize = NPERM + PB2;
const POW: usize = IDX + 1;
const ABP: usize = POW + 1;
pub const IDX_COL: usize = IDX;
pub const POW_COL: usize = POW;
pub const WIDTH: usize = ABP + 1;

/// Trace row count: DEPTH padded up to a power of two (30 to 32).
pub fn rows() -> usize {
    DEPTH.next_power_of_two()
}

#[inline]
fn o_out(i: usize) -> usize {
    OPERM + pend_out(i)
}
#[inline]
fn n_out(i: usize) -> usize {
    NPERM + pend_out(i)
}

fn order(node: &Word12, sib: &Word12, bit: bool) -> [F; W2] {
    let mut s = [F::zero(); W2];
    let (l, r) = if bit { (sib, node) } else { (node, sib) };
    s[..N2].copy_from_slice(l);
    s[N2..].copy_from_slice(r);
    s
}

/// Native two-leaf fold over one DEPTH-level path, returning (old_root, new_root).
pub fn roots(c: &Consts24, leaf_old: &Word12, leaf_new: &Word12, sibs: &[Word12], bits: &[bool]) -> (Word12, Word12) {
    assert_eq!(sibs.len(), DEPTH);
    let mut o = *leaf_old;
    let mut n = *leaf_new;
    for r in 0..DEPTH {
        o = perm_block(c, &order(&o, &sibs[r], bits[r])).1;
        n = perm_block(c, &order(&n, &sibs[r], bits[r])).1;
    }
    (o, n)
}

pub fn build_trace(c: &Consts24, leaf_old: &Word12, leaf_new: &Word12, sibs: &[Word12], bits: &[bool]) -> RowMajorMatrix<F> {
    assert_eq!(sibs.len(), DEPTH);
    let h = rows();
    let mut values = Vec::with_capacity(h * WIDTH);
    let mut onode = *leaf_old;
    let mut nnode = *leaf_new;
    let mut cnt = 0u32;
    let (mut idx, mut pow) = (0u64, 1u64);
    for r in 0..h {
        let active = r < DEPTH;
        let (sib, bit) = if active { (sibs[r], bits[r]) } else { ([F::zero(); N2], false) };
        cnt += active as u32;
        let mut row = [F::zero(); WIDTH];
        row[ACTIVE] = F::from_bool(active);
        row[CNT] = F::from_canonical_u32(cnt);
        row[BIT] = F::from_bool(bit);
        row[IDX] = F::from_canonical_u64(idx);
        row[POW] = F::from_canonical_u64(pow);
        row[ABP] = F::from_bool(active && bit);
        if active {
            idx += (bit as u64) * pow;
            pow *= 2;
        }
        row[ONODE..ONODE + N2].copy_from_slice(&onode);
        row[NNODE..NNODE + N2].copy_from_slice(&nnode);
        row[SIB..SIB + N2].copy_from_slice(&sib);
        let oin = order(&onode, &sib, bit);
        let nin = order(&nnode, &sib, bit);
        row[OIN..OIN + W2].copy_from_slice(&oin);
        row[NIN..NIN + W2].copy_from_slice(&nin);
        let (ob, oo) = perm_block(c, &oin);
        let (nb, no) = perm_block(c, &nin);
        row[OPERM..OPERM + PB2].copy_from_slice(&ob);
        row[NPERM..NPERM + PB2].copy_from_slice(&nb);
        values.extend_from_slice(&row);
        if active {
            onode = oo;
            nnode = no;
        }
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub struct RegistryTransition24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for RegistryTransition24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for RegistryTransition24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let next = main.row_slice(1);
        let pis = builder.public_values();
        let leaf_old: Vec<AB::Expr> = (0..N2).map(|i| pis[i].into()).collect();
        let leaf_new: Vec<AB::Expr> = (0..N2).map(|i| pis[N2 + i].into()).collect();
        let old_root: Vec<AB::Expr> = (0..N2).map(|i| pis[2 * N2 + i].into()).collect();
        let new_root: Vec<AB::Expr> = (0..N2).map(|i| pis[3 * N2 + i].into()).collect();
        let index: AB::Expr = pis[4 * N2].into();
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let one = AB::Expr::one();
        let bit = l(BIT);
        let active = l(ACTIVE);

        builder.assert_eq(l(ABP), active.clone() * bit.clone());
        builder.when_first_row().assert_zero(l(IDX));
        builder.when_first_row().assert_eq(l(POW), one.clone());
        builder.when_transition().assert_eq(next[IDX].into(), l(IDX) + l(ABP) * l(POW));
        builder.when_transition().assert_eq(next[POW].into(), l(POW) + active.clone() * l(POW));
        builder.when_last_row().assert_eq(l(IDX) + l(ABP) * l(POW), index);

        builder.assert_zero(active.clone() * (active.clone() - one.clone()));
        builder.assert_zero(bit.clone() * (bit.clone() - one.clone()));

        // Monotone: a padding row can never re-activate, so with the count check `active`
        // is exactly 1^DEPTH 0^pad.
        builder.when_transition().assert_zero(next[ACTIVE].into() * (one.clone() - active.clone()));
        builder.when_first_row().assert_eq(l(CNT), active.clone());
        builder.when_transition().assert_eq(next[CNT].into(), l(CNT) + next[ACTIVE].into());
        builder.when_last_row().assert_eq(l(CNT), AB::Expr::from(F::from_canonical_usize(DEPTH)));

        for i in 0..N2 {
            let sib = l(SIB + i);
            let onode = l(ONODE + i);
            let nnode = l(NNODE + i);
            builder.assert_eq(l(OIN + i), (one.clone() - bit.clone()) * onode.clone() + bit.clone() * sib.clone());
            builder.assert_eq(l(OIN + N2 + i), (one.clone() - bit.clone()) * sib.clone() + bit.clone() * onode);
            builder.assert_eq(l(NIN + i), (one.clone() - bit.clone()) * nnode.clone() + bit.clone() * sib.clone());
            builder.assert_eq(l(NIN + N2 + i), (one.clone() - bit.clone()) * sib + bit.clone() * nnode);
        }
        let oin: [AB::Expr; W2] = core::array::from_fn(|i| l(OIN + i));
        let nin: [AB::Expr; W2] = core::array::from_fn(|i| l(NIN + i));
        let _ = emit_perm(builder, &self.c, oin, OPERM, &l);
        let _ = emit_perm(builder, &self.c, nin, NPERM, &l);

        for i in 0..N2 {
            builder.when_first_row().assert_eq(l(ONODE + i), leaf_old[i].clone());
            builder.when_first_row().assert_eq(l(NNODE + i), leaf_new[i].clone());
            let o_next = active.clone() * l(o_out(i)) + (one.clone() - active.clone()) * l(ONODE + i);
            let n_next = active.clone() * l(n_out(i)) + (one.clone() - active.clone()) * l(NNODE + i);
            builder.when_transition().assert_eq(next[ONODE + i].into(), o_next);
            builder.when_transition().assert_eq(next[NNODE + i].into(), n_next);
            let o_exit = active.clone() * l(o_out(i)) + (one.clone() - active.clone()) * l(ONODE + i);
            let n_exit = active.clone() * l(n_out(i)) + (one.clone() - active.clone()) * l(NNODE + i);
            builder.when_last_row().assert_eq(o_exit, old_root[i].clone());
            builder.when_last_row().assert_eq(n_exit, new_root[i].clone());
        }
    }
}

/// Public-input offset of the path index, the sum of bits[l]*2^l of the written slot.
pub const PI_INDEX: usize = 4 * N2;
pub const NUM_PIS: usize = 4 * N2 + 1;
pub fn index_of_bits(bits: &[bool]) -> u64 {
    bits.iter().enumerate().map(|(l, &b)| (b as u64) << l).sum()
}
pub fn public_inputs(leaf_old: &Word12, leaf_new: &Word12, old_root: &Word12, new_root: &Word12, bits: &[bool]) -> Vec<F> {
    assert_eq!(bits.len(), DEPTH);
    let mut v = Vec::with_capacity(NUM_PIS);
    v.extend_from_slice(leaf_old);
    v.extend_from_slice(leaf_new);
    v.extend_from_slice(old_root);
    v.extend_from_slice(new_root);
    v.push(F::from_canonical_u64(index_of_bits(bits)));
    v
}
