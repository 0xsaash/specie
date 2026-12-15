//! Width-24 commitment AIR: proves `C = h2_12(h2_12(amount_word_12, owner), salt)` over 12-limb
//! Words.
//! It carries a real consensus commitment onto the width-24 hash, building on the raw permutation
//! in `crate::poseidon2_w24`. Each row holds two width-24 compressions.
//! Public inputs: amount_lo || amount_hi || owner(12) || salt(12) || C(12).

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::hash::amount_word_12;
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, perm_block, Consts24, Word12, N2, PB2, W2};

const ALO: usize = 0;
const AHI: usize = 1;
const OWNER: usize = 2;
const SALT: usize = OWNER + N2;
const P1: usize = SALT + N2;
const P2: usize = P1 + PB2;
/// Trace width in columns.
pub const WIDTH: usize = P2 + PB2;

/// Builds the commitment trace for the given amount, owner and salt.
pub fn build_trace(c: &Consts24, amount: u64, owner: &Word12, salt: &Word12, height: usize) -> RowMajorMatrix<F> {
    assert!(height.is_power_of_two());
    let aw = amount_word_12(amount);
    let mut in1 = [F::zero(); W2];
    in1[..N2].copy_from_slice(&aw);
    in1[N2..].copy_from_slice(owner);
    let (p1, inner) = perm_block(c, &in1);
    let mut in2 = [F::zero(); W2];
    in2[..N2].copy_from_slice(&inner);
    in2[N2..].copy_from_slice(salt);
    let (p2, _) = perm_block(c, &in2);
    let mut row = [F::zero(); WIDTH];
    row[ALO] = aw[0];
    row[AHI] = aw[1];
    row[OWNER..OWNER + N2].copy_from_slice(owner);
    row[SALT..SALT + N2].copy_from_slice(salt);
    row[P1..P1 + PB2].copy_from_slice(&p1);
    row[P2..P2 + PB2].copy_from_slice(&p2);
    let mut values = Vec::with_capacity(height * WIDTH);
    for _ in 0..height {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

/// AIR proving a width-24 commitment of amount, owner and salt.
pub struct Commitment24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for Commitment24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for Commitment24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pis = builder.public_values();
        let a_lo: AB::Expr = pis[0].into();
        let a_hi: AB::Expr = pis[1].into();
        let owner: Vec<AB::Expr> = (0..N2).map(|i| pis[2 + i].into()).collect();
        let salt: Vec<AB::Expr> = (0..N2).map(|i| pis[2 + N2 + i].into()).collect();
        let c_pi: Vec<AB::Expr> = (0..N2).map(|i| pis[2 + 2 * N2 + i].into()).collect();
        let l = |i: usize| -> AB::Expr { local[i].into() };

        builder.assert_eq(l(ALO), a_lo);
        builder.assert_eq(l(AHI), a_hi);
        for i in 0..N2 {
            builder.assert_eq(l(OWNER + i), owner[i].clone());
        }
        for i in 0..N2 {
            builder.assert_eq(l(SALT + i), salt[i].clone());
        }

        let in1: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i == 0 {
                l(ALO)
            } else if i == 1 {
                l(AHI)
            } else if i < N2 {
                AB::Expr::zero()
            } else {
                l(OWNER + (i - N2))
            }
        });
        let inner = emit_perm(builder, &self.c, in1, P1, &l);
        let in2: [AB::Expr; W2] =
            core::array::from_fn(|i| if i < N2 { inner[i].clone() } else { l(SALT + (i - N2)) });
        let cc = emit_perm(builder, &self.c, in2, P2, &l);
        for i in 0..N2 {
            builder.assert_eq(cc[i].clone(), c_pi[i].clone());
        }
    }
}
