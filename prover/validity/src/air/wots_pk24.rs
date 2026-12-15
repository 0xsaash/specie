//! WOTS+ public-key compression AIR (width-24 Poseidon2).
//! Proves `owner = compress_pk(ends, kp_seed)`: a sequential fold of the 133 chain ends, then one
//! tweaked tag compression against `[DOM_PK, kp_seed(5), 0^6]`, so `owner` binds `kp_seed`.
//! Each row holds one Poseidon2; 132 fold rows plus 1 tag row, padded to 256. The accumulator is
//! carried from row to row. The ends are witnessed and bound to the per-chain endpoint proofs when
//! proofs are composed.
//! Public inputs (KP + 3*N2 = 41): kp_seed(5), owner(12), end0(12), ends_digest(12). `end0` is the
//! first chain end; `ends_digest` is the accumulator entering the tag row, which lets a batched
//! endpoint proof weld its own fold over all 133 ends to this one.

use p3_matrix::Matrix;
use p3_field::AbstractField;
use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, AirBuilder, BaseAir};
use p3_matrix::dense::RowMajorMatrix;

use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, pend_out, perm_block, Consts24, Word12, N2, PB2, W2};
use crate::wots_w24::{pk_tag, KpSeed, CHAINS, KP};

const LEFT: usize = 0;
const RIGHT: usize = LEFT + N2;
const PERM: usize = RIGHT + N2;
pub const WIDTH: usize = PERM + PB2;
#[inline] fn out(i: usize) -> usize { PERM + pend_out(i) }

const FOLD_ROWS: usize = CHAINS - 1;
const TAG_ROW: usize = FOLD_ROWS;
pub const ROWS: usize = 256;

/// Hash chain over all chain ends; equals the accumulator entering the tag row.
pub fn ends_digest(c: &Consts24, ends: &[Word12; CHAINS]) -> Word12 {
    let mut acc = ends[0];
    for r in 0..(CHAINS - 1) { acc = crate::poseidon2_w24::hash_two_n12(c, &acc, &ends[r + 1]); }
    acc
}

/// Builds the compression trace from the 133 chain ends; returns it with the owner.
pub fn build_trace(c: &Consts24, ends: &[Word12; CHAINS], kp: &KpSeed) -> (RowMajorMatrix<F>, Word12) {
    let mut v = vec![F::zero(); ROWS * WIDTH];
    let set = |v: &mut [F], r: usize, left: &Word12, right: &Word12| {
        let b = r * WIDTH;
        v[b + LEFT..b + LEFT + N2].copy_from_slice(left);
        v[b + RIGHT..b + RIGHT + N2].copy_from_slice(right);
        let mut inp = [F::zero(); W2];
        inp[..N2].copy_from_slice(left); inp[N2..].copy_from_slice(right);
        v[b + PERM..b + PERM + PB2].copy_from_slice(&perm_block(c, &inp).0);
    };
    let mut acc = ends[0];
    for r in 0..FOLD_ROWS {
        set(&mut v, r, &acc, &ends[r + 1]);
        let mut inp = [F::zero(); W2]; inp[..N2].copy_from_slice(&acc); inp[N2..].copy_from_slice(&ends[r + 1]);
        acc = perm_block(c, &inp).1;
    }
    let tag = pk_tag(kp);
    set(&mut v, TAG_ROW, &acc, &tag);
    let mut inp = [F::zero(); W2]; inp[..N2].copy_from_slice(&acc); inp[N2..].copy_from_slice(&tag);
    let owner = perm_block(c, &inp).1;
    let z = Word12::default();
    for r in (TAG_ROW + 1)..ROWS { set(&mut v, r, &z, &z); }
    (RowMajorMatrix::new(v, WIDTH), owner)
}

pub struct WotsPkAir { pub c: Consts24 }

impl BaseAir<F> for WotsPkAir {
    fn width(&self) -> usize { WIDTH }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let mut v = vec![F::zero(); ROWS * 2];
        for r in 0..FOLD_ROWS { v[r * 2] = F::one(); }
        v[TAG_ROW * 2 + 1] = F::one();
        Some(RowMajorMatrix::new(v, 2))
    }
}

impl<AB: AirBuilderWithPublicValues<F = F> + p3_air::PairBuilder> Air<AB> for WotsPkAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let next = main.row_slice(1);
        let (sfold, stag) = {
            let p = builder.preprocessed();
            let s = p.row_slice(0);
            let e = |i: usize| -> AB::Expr { s[i].into() };
            (e(0), e(1))
        };
        let pis: Vec<AB::Expr> = (0..KP + 3 * N2).map(|i| builder.public_values()[i].into()).collect();
        let kp = |i: usize| pis[i].clone();
        let owner = |i: usize| pis[KP + i].clone();
        let end0 = |i: usize| pis[KP + N2 + i].clone();
        let ends_digest = |i: usize| pis[KP + 2 * N2 + i].clone();
        let l = |i: usize| -> AB::Expr { local[i].into() };

        let inp: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { l(LEFT + i) } else { l(RIGHT + (i - N2)) });
        let _ = emit_perm(builder, &self.c, inp, PERM, &l);

        for i in 0..N2 { builder.when_first_row().assert_zero(l(LEFT + i) - end0(i)); }

        for i in 0..N2 {
            builder.when_transition().assert_zero(sfold.clone() * (next[LEFT + i].into() - l(out(i))));
        }

        let dom_pk = AB::Expr::from(F::new(crate::wots_w24::DOM_PK));
        builder.assert_zero(stag.clone() * (l(RIGHT) - dom_pk));
        for i in 0..KP { builder.assert_zero(stag.clone() * (l(RIGHT + 1 + i) - kp(i))); }
        for i in (1 + KP)..N2 { builder.assert_zero(stag.clone() * l(RIGHT + i)); }
        for i in 0..N2 { builder.assert_zero(stag.clone() * (l(out(i)) - owner(i))); }
        for i in 0..N2 { builder.assert_zero(stag.clone() * (l(LEFT + i) - ends_digest(i))); }
    }
}
