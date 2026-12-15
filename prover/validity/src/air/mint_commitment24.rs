//! Width-24 AIR for the bridge-out mint commitment (def:mintcommit).
//! The chain_id is the self-certifying 372-bit registry key (def:registry), a full Word12, so
//! token_word folds it as a nested hash step:
//!   token_struct = [DOM_BRIDGE_MINT, mint_selector, 0^10]  (ten forced-zero limbs)
//!   token_word   = h2_12(token_struct, chain_id)
//!   C            = h2_12(h2_12(token_word, dest), nonce)
//! Each row carries three width-24 permutation blocks: the first computes token_word, the other two
//! compute C. Public inputs: chain_id(12) | mint_selector | dest(12) | nonce(12) | C(12).

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::hash::{token_struct_12, DOM_BRIDGE_MINT};
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, perm_block, Consts24, Word12, N2, PB2, W2};

const CID: usize = 0;
pub const CID_COL: usize = CID;
const TID: usize = CID + N2;
const DEST: usize = TID + 1;
const NONCE: usize = DEST + N2;
const P0: usize = NONCE + N2;
const P1: usize = P0 + PB2;
const P2: usize = P1 + PB2;
pub const WIDTH: usize = P2 + PB2;

/// Every named main-trace column in declaration order; partitions 0..WIDTH, aliases excluded.
pub const COLUMNS: &[(&str, usize)] = &[
    ("CID", CID),
    ("TID", TID),
    ("DEST", DEST),
    ("NONCE", NONCE),
    ("P0", P0),
    ("P1", P1),
    ("P2", P2),
    ("WIDTH", WIDTH),
];

/// Base column of the final permutation block, whose output limbs hold C.
pub const P2_COL: usize = P2;

const PI_CID: usize = 0;
const PI_TID: usize = PI_CID + N2;
const PI_DEST: usize = PI_TID + 1;
const PI_NONCE: usize = PI_DEST + N2;
const PI_C: usize = PI_NONCE + N2;
pub const NUM_PIS: usize = PI_C + N2;

pub fn build_trace(c: &Consts24, chain_id: &Word12, mint_selector: u32, dest: &Word12, nonce: &Word12, rows: usize) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    let ts = token_struct_12(mint_selector);
    let mut in0 = [F::zero(); W2];
    in0[..N2].copy_from_slice(&ts);
    in0[N2..].copy_from_slice(chain_id);
    let (p0, tw) = perm_block(c, &in0);
    let mut in1 = [F::zero(); W2];
    in1[..N2].copy_from_slice(&tw);
    in1[N2..].copy_from_slice(dest);
    let (p1, inner) = perm_block(c, &in1);
    let mut in2 = [F::zero(); W2];
    in2[..N2].copy_from_slice(&inner);
    in2[N2..].copy_from_slice(nonce);
    let (p2, _) = perm_block(c, &in2);
    let mut row = [F::zero(); WIDTH];
    row[CID..CID + N2].copy_from_slice(chain_id);
    row[TID] = F::new(mint_selector);
    row[DEST..DEST + N2].copy_from_slice(dest);
    row[NONCE..NONCE + N2].copy_from_slice(nonce);
    row[P0..P0 + PB2].copy_from_slice(&p0);
    row[P1..P1 + PB2].copy_from_slice(&p1);
    row[P2..P2 + PB2].copy_from_slice(&p2);
    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub fn public_inputs(c: &Consts24, chain_id: &Word12, mint_selector: u32, dest: &Word12, nonce: &Word12) -> Vec<F> {
    use crate::hash::mint_commitment_12;
    let cc = mint_commitment_12(c, mint_selector, chain_id, dest, nonce);
    let mut p = vec![F::zero(); NUM_PIS];
    p[PI_CID..PI_CID + N2].copy_from_slice(chain_id);
    p[PI_TID] = F::new(mint_selector);
    p[PI_DEST..PI_DEST + N2].copy_from_slice(dest);
    p[PI_NONCE..PI_NONCE + N2].copy_from_slice(nonce);
    p[PI_C..PI_C + N2].copy_from_slice(&cc);
    p
}

pub struct MintCommitment24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for MintCommitment24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for MintCommitment24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pi: Vec<AB::Expr> = {
            let pis = builder.public_values();
            (0..NUM_PIS).map(|i| pis[i].into()).collect()
        };
        let l = |i: usize| -> AB::Expr { local[i].into() };

        for i in 0..N2 {
            builder.assert_eq(l(CID + i), pi[PI_CID + i].clone());
        }
        builder.assert_eq(l(TID), pi[PI_TID].clone());
        for i in 0..N2 {
            builder.assert_eq(l(DEST + i), pi[PI_DEST + i].clone());
            builder.assert_eq(l(NONCE + i), pi[PI_NONCE + i].clone());
        }
        // Limbs 2..12 of token_struct are literal zeros in the constraint, not witness columns;
        // this defeats O(1) inversion of the outer permutation.
        let in0: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i == 0 {
                AB::Expr::from(F::from_canonical_u32(DOM_BRIDGE_MINT))
            } else if i == 1 {
                l(TID)
            } else if i < N2 {
                AB::Expr::zero()
            } else {
                l(CID + (i - N2))
            }
        });
        let tw = emit_perm(builder, &self.c, in0, P0, &l);
        let in1: [AB::Expr; W2] =
            core::array::from_fn(|i| if i < N2 { tw[i].clone() } else { l(DEST + (i - N2)) });
        let inner = emit_perm(builder, &self.c, in1, P1, &l);
        let in2: [AB::Expr; W2] =
            core::array::from_fn(|i| if i < N2 { inner[i].clone() } else { l(NONCE + (i - N2)) });
        let cc = emit_perm(builder, &self.c, in2, P2, &l);
        for i in 0..N2 {
            builder.assert_eq(cc[i].clone(), pi[PI_C + i].clone());
        }
    }
}
