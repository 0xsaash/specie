//! AIR deriving the bridge-lock op's `pair` value: pair = h2_12(amount_word, mint).
//!
//! `amount_word` is [a_lock_lo, a_lock_hi, 0^10]. The result is bit-identical to block_tx24's op-type-3
//! leaf `right` and to the native `bridge_op_digest_of`. `a_lock` is exposed as the same two 16-bit
//! limbs `balance_weld24` takes as its amount, so composition welds one `a_lock` to both the block's
//! bridge-op digest (through `bridge_op_fold24`) and the registry balance credit: no over-credit and no
//! amount substitution. `mint` is the mint commitment (def:mintcommit), which commits chain_id and
//! serves as the registry key. Public inputs: a_lock(2) || mint(12) || pair(12).
//! Limb canonicity is not range-checked here; `balance_weld24` range-checks the same limbs.

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, perm_block, Consts24, Word12, N2, PB2, W2};

const PPAIR: usize = 0;
pub const WIDTH: usize = PPAIR + PB2;

const A_LOCK: usize = 0;
const MINT: usize = A_LOCK + 2;
const PAIR: usize = MINT + N2;
pub const NUM_PIS: usize = PAIR + N2;
pub const PAIR_OFF: usize = PAIR;

/// Computes pair = h2_12([a_lock_lo, a_lock_hi, 0^10], mint).
pub fn lock_pair(c: &Consts24, a_lock: u64, mint: &Word12) -> Word12 {
    let amount_word = crate::hash::amount_word_12(a_lock);
    crate::poseidon2_w24::hash_two_n12(c, &amount_word, mint)
}

pub fn build_trace(c: &Consts24, a_lock: u64, mint: &Word12, rows: usize) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    let mut row = vec![F::zero(); WIDTH];
    let amount_word = crate::hash::amount_word_12(a_lock);
    let mut inp = [F::zero(); W2];
    inp[..N2].copy_from_slice(&amount_word);
    inp[N2..].copy_from_slice(mint);
    let (blk, _pair) = perm_block(c, &inp);
    row[PPAIR..PPAIR + PB2].copy_from_slice(&blk);
    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub fn public_inputs(c: &Consts24, a_lock: u64, mint: &Word12) -> Vec<F> {
    let amount_word = crate::hash::amount_word_12(a_lock);
    let mut out = Vec::with_capacity(NUM_PIS);
    out.push(amount_word[0]);
    out.push(amount_word[1]);
    out.extend_from_slice(mint);
    out.extend_from_slice(&lock_pair(c, a_lock, mint));
    out
}

pub struct BridgeLockPair24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for BridgeLockPair24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for BridgeLockPair24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pi: Vec<AB::Expr> = {
            let pis = builder.public_values();
            (0..NUM_PIS).map(|i| pis[i].into()).collect()
        };
        let l = |i: usize| -> AB::Expr { local[i].into() };

        let pair_in: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i == 0 {
                pi[A_LOCK].clone()
            } else if i == 1 {
                pi[A_LOCK + 1].clone()
            } else if i < N2 {
                AB::Expr::zero()
            } else {
                pi[MINT + (i - N2)].clone()
            }
        });
        let pair = emit_perm(builder, &self.c, pair_in, PPAIR, &l);
        for i in 0..N2 {
            builder.assert_eq(pair[i].clone(), pi[PAIR + i].clone());
        }
    }
}
