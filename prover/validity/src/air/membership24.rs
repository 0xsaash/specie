//! Merkle membership AIR over the width-24 hash.
//! Each row proves one tree level's 2-to-1 compression `out = hash_two_n12(order(node, sibling; bit))`,
//! and rows chain so the running node goes from leaf to root. This is the tree-binding surface for
//! the widened hash.
//! Public inputs: leaf(12) ‖ root(12).

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, pend_out, perm_block, Consts24, Word12, N2, PB2, W2};

const BIT: usize = 0;
const NODE: usize = 1;
pub const NODE_COL: usize = NODE;
const SIB: usize = NODE + N2;
const INPUT: usize = SIB + N2;
const PERM: usize = INPUT + W2;
pub const WIDTH: usize = PERM + PB2;

/// Every named main-trace column in declaration order, as `(name, offset)`.
pub const COLUMNS: &[(&str, usize)] = &[
    ("BIT", BIT),
    ("NODE", NODE),
    ("SIB", SIB),
    ("INPUT", INPUT),
    ("PERM", PERM),
    ("WIDTH", WIDTH),
];

#[inline]
fn out(i: usize) -> usize {
    PERM + pend_out(i)
}

fn order(node: &Word12, sib: &Word12, bit: bool) -> [F; W2] {
    let mut s = [F::zero(); W2];
    let (l, r) = if bit { (sib, node) } else { (node, sib) };
    s[..N2].copy_from_slice(l);
    s[N2..].copy_from_slice(r);
    s
}

fn fill_row(c: &Consts24, node: &Word12, sib: &Word12, bit: bool) -> ([F; WIDTH], Word12) {
    let mut row = [F::zero(); WIDTH];
    row[BIT] = F::from_bool(bit);
    row[NODE..NODE + N2].copy_from_slice(node);
    row[SIB..SIB + N2].copy_from_slice(sib);
    let input = order(node, sib, bit);
    row[INPUT..INPUT + W2].copy_from_slice(&input);
    let (blk, o) = perm_block(c, &input);
    row[PERM..PERM + PB2].copy_from_slice(&blk);
    (row, o)
}

/// Natively folds a leaf with its siblings and direction bits up to the root.
pub fn compute_root(c: &Consts24, leaf: &Word12, sibs: &[Word12], bits: &[bool]) -> Word12 {
    let mut node = *leaf;
    for r in 0..sibs.len() {
        node = fill_row(c, &node, &sibs[r], bits[r]).1;
    }
    node
}

pub fn build_trace(c: &Consts24, leaf: &Word12, sibs: &[Word12], bits: &[bool]) -> RowMajorMatrix<F> {
    let d = sibs.len();
    assert!(d.is_power_of_two());
    let mut values = Vec::with_capacity(d * WIDTH);
    let mut node = *leaf;
    for r in 0..d {
        let (row, o) = fill_row(c, &node, &sibs[r], bits[r]);
        values.extend_from_slice(&row);
        node = o;
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub struct Membership24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for Membership24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for Membership24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let next = main.row_slice(1);
        let pis = builder.public_values();
        let leaf: Vec<AB::Expr> = (0..N2).map(|i| pis[i].into()).collect();
        let root: Vec<AB::Expr> = (0..N2).map(|i| pis[N2 + i].into()).collect();
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let bit = l(BIT);
        let one = AB::Expr::one();

        builder.assert_zero(bit.clone() * (bit.clone() - one.clone()));
        for i in 0..N2 {
            let node = l(NODE + i);
            let sib = l(SIB + i);
            builder.assert_eq(
                l(INPUT + i),
                (one.clone() - bit.clone()) * node.clone() + bit.clone() * sib.clone(),
            );
            builder.assert_eq(
                l(INPUT + N2 + i),
                (one.clone() - bit.clone()) * sib + bit.clone() * node,
            );
        }
        let input: [AB::Expr; W2] = core::array::from_fn(|i| l(INPUT + i));
        let _ = emit_perm(builder, &self.c, input, PERM, &l);

        for i in 0..N2 {
            builder.when_first_row().assert_eq(l(NODE + i), leaf[i].clone());
            builder.when_transition().assert_eq(next[NODE + i].into(), l(out(i)));
            builder.when_last_row().assert_eq(l(out(i)), root[i].clone());
        }
    }
}
