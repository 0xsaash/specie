//! Transaction-boundary kernel AIR: makes a transaction with no outputs unprovable.
//!
//! Each row is one op (InputDelete or OutputInsert) with a witnessed tx-begin flag `TXB`. A
//! transaction is a run of deletes followed by at least one insert, so its last op must be an insert.
//! A tx whose last op is a delete cannot satisfy the constraints.
//! Columns: `ACT | OP | TXB | TXCNT`; public input `n_tx`, the transaction count.
//!
//! Scope: this closes only the zero-output case. It does not enforce deletes-before-inserts inside
//! a tx, so two txs presented as one still prove here. Full closure also needs the boundary-aware
//! executionRoot op digest and the node's recompute-versus-wire check. The C++ node is authoritative.

use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;

pub const ACT: usize = 0;
pub const OP: usize = 1;
pub const TXB: usize = 2;
pub const TXCNT: usize = 3;
pub const WIDTH: usize = 4;
pub const NUM_PIS: usize = 1;

/// One op as (is_insert, is_tx_begin); is_insert false means InputDelete.
pub type OpRow = (bool, bool);

/// Builds the padded trace for a block's ops and returns it with the tx count.
pub fn build_trace(ops: &[OpRow]) -> (RowMajorMatrix<F>, u32) {
    let n = ops.len().max(1).next_power_of_two().max(2);
    let mut v = vec![F::zero(); n * WIDTH];
    let mut txcnt = 0u32;
    for (i, &(is_insert, is_begin)) in ops.iter().enumerate() {
        let b = i * WIDTH;
        v[b + ACT] = F::one();
        v[b + OP] = F::from_bool(is_insert);
        v[b + TXB] = F::from_bool(is_begin);
        if is_begin {
            txcnt += 1;
        }
        v[b + TXCNT] = F::new(txcnt);
    }
    for i in ops.len()..n {
        v[i * WIDTH + TXCNT] = F::new(txcnt);
    }
    (RowMajorMatrix::new(v, WIDTH), txcnt)
}

pub fn public_inputs(n_tx: u32) -> Vec<F> {
    vec![F::new(n_tx)]
}

pub struct BlockTxKernelAir;

impl<F2: p3_field::Field> BaseAir<F2> for BlockTxKernelAir {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for BlockTxKernelAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let next = main.row_slice(1);
        let pis = builder.public_values();
        let n_tx: AB::Expr = pis[0].into();
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let nx = |i: usize| -> AB::Expr { next[i].into() };
        let one = AB::Expr::one();

        let (act, op, txb) = (l(ACT), l(OP), l(TXB));

        builder.assert_zero(act.clone() * (act.clone() - one.clone()));
        builder.assert_zero(op.clone() * (op.clone() - one.clone()));
        builder.assert_zero(txb.clone() * (txb.clone() - one.clone()));
        builder.assert_zero((one.clone() - act.clone()) * txb.clone());
        builder.assert_zero(act.clone() * txb.clone() * op.clone());

        builder.when_first_row().assert_eq(act.clone(), one.clone());
        builder.when_first_row().assert_eq(txb.clone(), one.clone());
        builder.when_first_row().assert_zero(op.clone());
        builder.when_first_row().assert_eq(l(TXCNT), one.clone());

        builder
            .when_transition()
            .assert_zero((one.clone() - act.clone()) * nx(ACT));

        builder.when_transition().assert_zero(
            // A tx ends when the next row begins a tx or is padding; its last op must be an insert.
            act.clone() * (nx(TXB) + one.clone() - nx(ACT)) * (one.clone() - op.clone()),
        );
        builder
            .when_last_row()
            .assert_zero(act.clone() * (one.clone() - op.clone()));

        builder
            .when_transition()
            .assert_eq(nx(TXCNT), l(TXCNT) + nx(ACT) * nx(TXB));
        builder.when_last_row().assert_eq(l(TXCNT), n_tx);
    }
}
