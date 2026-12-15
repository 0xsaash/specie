//! Generic AIR deriving pair = h2_12(a, b), the right-hand value of the remaining bridge ops.
//!
//!   * REGISTER (op-5): pair = h2_12(chain_id, chain_id)
//!   * RELEASE  (op-4): pair = h2_12(RC, nf), with RC from bridge_release_coin24
//! Each op welds `pair` to `bridge_op_fold24`'s `pair`, and `a`/`b` to the op's raw values (chain_id
//! from the registry-insert leaf, RC from the released-coin AIR, nf from the nullifier leaf).
//! Bit-identical to block_tx24's op-4/op-5 `right` and to `bridge_op_digest_of`.
//! Public inputs: a(12) || b(12) || pair(12).

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, hash_two_n12, perm_block, Consts24, Word12, N2, PB2, W2};

const PPAIR: usize = 0;
pub const WIDTH: usize = PPAIR + PB2;

const A: usize = 0;
const B: usize = A + N2;
const PAIR: usize = B + N2;
pub const NUM_PIS: usize = PAIR + N2;
pub const PAIR_OFF: usize = PAIR;

pub fn build_trace(c: &Consts24, a: &Word12, b: &Word12, rows: usize) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    let mut row = vec![F::zero(); WIDTH];
    let mut inp = [F::zero(); W2];
    inp[..N2].copy_from_slice(a);
    inp[N2..].copy_from_slice(b);
    let (blk, _pair) = perm_block(c, &inp);
    row[PPAIR..PPAIR + PB2].copy_from_slice(&blk);
    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub fn public_inputs(c: &Consts24, a: &Word12, b: &Word12) -> Vec<F> {
    let mut out = Vec::with_capacity(NUM_PIS);
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out.extend_from_slice(&hash_two_n12(c, a, b));
    out
}

pub struct BridgePair24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for BridgePair24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for BridgePair24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pi: Vec<AB::Expr> = {
            let pis = builder.public_values();
            (0..NUM_PIS).map(|i| pis[i].into()).collect()
        };
        let l = |i: usize| -> AB::Expr { local[i].into() };

        let pair_in: [AB::Expr; W2] =
            core::array::from_fn(|i| if i < N2 { pi[A + i].clone() } else { pi[B + (i - N2)].clone() });
        let pair = emit_perm(builder, &self.c, pair_in, PPAIR, &l);
        for i in 0..N2 {
            builder.assert_eq(pair[i].clone(), pi[PAIR + i].clone());
        }
    }
}
