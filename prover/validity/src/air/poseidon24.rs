//! Width-24 Poseidon2 consistency AIR: proves digest = perm24(input)[0..12] in-circuit.
//! It gates poseidon2_w24::emit_perm (the in-circuit constraints) to enforce exactly what the native
//! poseidon2_w24::perm_block computes, anchoring soundness of the widened in-circuit hash.
//! It is the width-24 analogue of the check on the width-16 permutation.
//!
//! Public inputs: input(24) | digest(12). One width-24 permutation block per row.

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, perm_block, Consts24, N2, PB2, W2};

const IN: usize = 0;
const P: usize = W2;
pub const WIDTH: usize = P + PB2;

pub fn build_trace(c: &Consts24, input: &[F; W2], rows: usize) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    let (p, _) = perm_block(c, input);
    let mut row = [F::zero(); WIDTH];
    row[IN..IN + W2].copy_from_slice(input);
    row[P..P + PB2].copy_from_slice(&p);
    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub struct Poseidon24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for Poseidon24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for Poseidon24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pis = builder.public_values();
        let input: Vec<AB::Expr> = (0..W2).map(|i| pis[i].into()).collect();
        let digest: Vec<AB::Expr> = (0..N2).map(|i| pis[W2 + i].into()).collect();
        let l = |i: usize| -> AB::Expr { local[i].into() };

        for i in 0..W2 {
            builder.assert_eq(l(IN + i), input[i].clone());
        }
        let state: [AB::Expr; W2] = core::array::from_fn(|i| l(IN + i));
        let s = emit_perm(builder, &self.c, state, P, &l);
        for i in 0..N2 {
            builder.assert_eq(s[i].clone(), digest[i].clone());
        }
    }
}
