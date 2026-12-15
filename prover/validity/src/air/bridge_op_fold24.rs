//! AIR for one fold step of the bridge-op digest, binding a transition proof to the block's digest.
//!
//! Proves one op-leaf fold, bit-identical to block_tx24's executionRoot leaf and fold:
//!     leaf   = h2_12([op_type, tx_index, idx_lo, idx_hi, 0^8], pair)
//!     bd_out = h2_12(bd_in, leaf)
//! Chained over a block's op-3/4/5 ops (bd_out(k) == bd_in(k+1), bd_in(0) == ZERO12), the final
//! `bd_out` equals the native `bridge_op_digest_of` and block_tx24's final `BDACC`.
//! `pair` is the op's right-hand value; it is a public input here and the transition proof binds it to
//! the op's raw values. Public inputs: bd_in(12) || op_type || tx_index || pair(12) || bd_out(12) ||
//! idx_lo || idx_hi. Op-3/op-5 wrappers pin the slot limbs to 0; op-4 carries the released coin's
//! destination slot. Range is not checked here; the block AIR's path bits are the range authority.

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, perm_into, Consts24, Word12, N2, PB2, W2};

const PLEAF: usize = 0;
const PFOLD: usize = PLEAF + PB2;
pub const WIDTH: usize = PFOLD + PB2;

const BD_IN: usize = 0;
const OPTYPE: usize = BD_IN + N2;
const TXI: usize = OPTYPE + 1;
const PAIR: usize = TXI + 1;
const BD_OUT: usize = PAIR + N2;
const IDXLO: usize = BD_OUT + N2;
const IDXHI: usize = IDXLO + 1;
pub const NUM_PIS: usize = IDXHI + 1;
pub const PI_IDX_LO: usize = IDXLO;
pub const PI_IDX_HI: usize = IDXHI;
pub const BD_OUT_OFF: usize = BD_OUT;

/// Computes bd_out = h2_12(bd_in, h2_12(op_word, pair)) for one op.
pub fn fold_step(c: &Consts24, bd_in: &Word12, op_type: u32, tx_index: u32, pair: &Word12, idx: u32) -> Word12 {
    let mut op_word = [F::zero(); N2];
    op_word[0] = F::from_canonical_u32(op_type);
    op_word[1] = F::from_canonical_u32(tx_index);
    op_word[2] = F::from_canonical_u32(idx & 0xFFFF);
    op_word[3] = F::from_canonical_u32(idx >> 16);
    let leaf = crate::poseidon2_w24::hash_two_n12(c, &op_word, pair);
    crate::poseidon2_w24::hash_two_n12(c, bd_in, &leaf)
}

pub fn build_trace(c: &Consts24, bd_in: &Word12, op_type: u32, tx_index: u32, pair: &Word12, idx: u32, rows: usize) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    let mut row = vec![F::zero(); WIDTH];
    let mut op_word = [F::zero(); N2];
    op_word[0] = F::from_canonical_u32(op_type);
    op_word[1] = F::from_canonical_u32(tx_index);
    op_word[2] = F::from_canonical_u32(idx & 0xFFFF);
    op_word[3] = F::from_canonical_u32(idx >> 16);
    let leaf = perm_into(c, &mut row, PLEAF, &op_word, pair);
    let _bd_out = perm_into(c, &mut row, PFOLD, bd_in, &leaf);
    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub fn public_inputs(c: &Consts24, bd_in: &Word12, op_type: u32, tx_index: u32, pair: &Word12, idx: u32) -> Vec<F> {
    let mut out = Vec::with_capacity(NUM_PIS);
    out.extend_from_slice(bd_in);
    out.push(F::from_canonical_u32(op_type));
    out.push(F::from_canonical_u32(tx_index));
    out.extend_from_slice(pair);
    out.extend_from_slice(&fold_step(c, bd_in, op_type, tx_index, pair, idx));
    out.push(F::from_canonical_u32(idx & 0xFFFF));
    out.push(F::from_canonical_u32(idx >> 16));
    out
}

pub struct BridgeOpFold24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for BridgeOpFold24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for BridgeOpFold24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pi: Vec<AB::Expr> = {
            let pis = builder.public_values();
            (0..NUM_PIS).map(|i| pis[i].into()).collect()
        };
        let l = |i: usize| -> AB::Expr { local[i].into() };

        let leaf_in: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i == 0 {
                pi[OPTYPE].clone()
            } else if i == 1 {
                pi[TXI].clone()
            } else if i == 2 {
                pi[IDXLO].clone()
            } else if i == 3 {
                pi[IDXHI].clone()
            } else if i < N2 {
                AB::Expr::zero()
            } else {
                pi[PAIR + (i - N2)].clone()
            }
        });
        let leaf = emit_perm(builder, &self.c, leaf_in, PLEAF, &l);
        let fold_in: [AB::Expr; W2] =
            core::array::from_fn(|i| if i < N2 { pi[BD_IN + i].clone() } else { leaf[i - N2].clone() });
        let bd_out = emit_perm(builder, &self.c, fold_in, PFOLD, &l);
        for i in 0..N2 {
            builder.assert_eq(bd_out[i].clone(), pi[BD_OUT + i].clone());
        }
    }
}
