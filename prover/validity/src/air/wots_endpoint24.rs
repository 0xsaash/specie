//! WOTS+ digit-indexed endpoint AIR, the unforgeability core of the signature check.
//! For w = 4 (chain length L = 3) it proves `e = chain^(L-d)(sigma)` for chain `chain_i` under a
//! per-key `kp_seed`, with the digit `d` committed in the public inputs.
//! Each of the three chain steps fills the permutation capacity with the tweak
//! `[DOM_CHAIN, chain_i, step_pos, kp_seed(5)]`, where step positions are the absolute chain
//! positions d, d+1, d+2, so the tweak is bound to the digit just like the step count.
//! Public inputs: sigma(12) | d | chain_index | kp_seed(5) | e(12). See `crate::wots_w24`.

use p3_matrix::Matrix;
use p3_field::AbstractField;
use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_matrix::dense::RowMajorMatrix;

use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, perm_block, Consts24, Word12, N2, PB2, W2};
use crate::wots_w24::{chain_step, KpSeed, DOM_CHAIN, KP, L};

const A0: usize = 0;
const P1: usize = A0 + N2;
const P2: usize = P1 + PB2;
const P3: usize = P2 + PB2;
const D0: usize = P3 + PB2;
const D1: usize = D0 + 1;
const E: usize = D1 + 1;
pub const WIDTH: usize = E + N2;

/// Native chain endpoint through the tweakable chain.
pub fn endpoint(c: &Consts24, sigma: &Word12, d: usize, kp: &KpSeed, chain_i: u32) -> Word12 {
    crate::wots_w24::endpoint(c, sigma, d as u32, kp, chain_i)
}

/// Fixed kp_seed for benchmarks and timing; not a consensus value.
pub fn bench_kp() -> KpSeed { [F::new(1), F::new(2), F::new(3), F::new(4), F::new(5)] }

fn tweaked_input(a: &Word12, kp: &KpSeed, chain_i: u32, step_pos: u32) -> [F; W2] {
    let mut s = [F::zero(); W2];
    s[..N2].copy_from_slice(a);
    s[N2] = F::new(DOM_CHAIN);
    s[N2 + 1] = F::new(chain_i);
    s[N2 + 2] = F::new(step_pos);
    s[N2 + 3..N2 + 3 + KP].copy_from_slice(kp);
    s
}

pub fn build_trace(c: &Consts24, sigma: &Word12, d: usize, kp: &KpSeed, chain_i: u32, height: usize) -> RowMajorMatrix<F> {
    assert!(height.is_power_of_two() && d <= L);
    let a0 = *sigma;
    let (dp0, dp1, dp2) = (d as u32, d as u32 + 1, d as u32 + 2);
    let (p1, a1) = perm_block(c, &tweaked_input(&a0, kp, chain_i, dp0));
    let (p2, a2) = perm_block(c, &tweaked_input(&a1, kp, chain_i, dp1));
    let (p3, a3) = perm_block(c, &tweaked_input(&a2, kp, chain_i, dp2));
    let e = [a3, a2, a1, a0][d];
    let _ = chain_step;
    let mut row = [F::zero(); WIDTH];
    row[A0..A0 + N2].copy_from_slice(&a0);
    row[P1..P1 + PB2].copy_from_slice(&p1);
    row[P2..P2 + PB2].copy_from_slice(&p2);
    row[P3..P3 + PB2].copy_from_slice(&p3);
    row[D0] = F::from_bool(d & 1 == 1);
    row[D1] = F::from_bool((d >> 1) & 1 == 1);
    row[E..E + N2].copy_from_slice(&e);
    let mut values = Vec::with_capacity(height * WIDTH);
    for _ in 0..height { values.extend_from_slice(&row); }
    RowMajorMatrix::new(values, WIDTH)
}

pub struct WotsEndpointAir { pub c: Consts24 }

impl<F2: p3_field::Field> BaseAir<F2> for WotsEndpointAir {
    fn width(&self) -> usize { WIDTH }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for WotsEndpointAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pis = builder.public_values();
        let sigma: Vec<AB::Expr> = (0..N2).map(|i| pis[i].into()).collect();
        let d_pi: AB::Expr = pis[N2].into();
        let chain_i: AB::Expr = pis[N2 + 1].into();
        let kp: Vec<AB::Expr> = (0..KP).map(|i| pis[N2 + 2 + i].into()).collect();
        let e_pi: Vec<AB::Expr> = (0..N2).map(|i| pis[N2 + 2 + KP + i].into()).collect();
        let l = |i: usize| -> AB::Expr { local[i].into() };

        let a0: [AB::Expr; N2] = core::array::from_fn(|i| l(A0 + i));
        for i in 0..N2 { builder.assert_eq(a0[i].clone(), sigma[i].clone()); }

        let dom = AB::Expr::from(F::new(DOM_CHAIN));
        let inp = |a: &[AB::Expr; N2], pos: AB::Expr| -> [AB::Expr; W2] {
            core::array::from_fn(|i| {
                if i < N2 { a[i].clone() }
                else if i == N2 { dom.clone() }
                else if i == N2 + 1 { chain_i.clone() }
                else if i == N2 + 2 { pos.clone() }
                else if i < N2 + 3 + KP { kp[i - (N2 + 3)].clone() }
                else { AB::Expr::zero() }
            })
        };
        let one = AB::Expr::one();
        let a1 = emit_perm(builder, &self.c, inp(&a0, d_pi.clone()), P1, &l);
        let a2 = emit_perm(builder, &self.c, inp(&a1, d_pi.clone() + one.clone()), P2, &l);
        let a3 = emit_perm(builder, &self.c, inp(&a2, d_pi.clone() + AB::Expr::two()), P3, &l);

        let d0 = l(D0);
        let d1 = l(D1);
        builder.assert_zero(d0.clone() * (d0.clone() - one.clone()));
        builder.assert_zero(d1.clone() * (d1.clone() - one.clone()));
        builder.assert_eq(d0.clone() + d1.clone() * AB::Expr::two(), d_pi);

        let s0 = (one.clone() - d0.clone()) * (one.clone() - d1.clone());
        let s1 = d0.clone() * (one.clone() - d1.clone());
        let s2 = (one.clone() - d0.clone()) * d1.clone();
        let s3 = d0.clone() * d1.clone();
        for i in 0..N2 {
            let sel = s0.clone() * a3[i].clone() + s1.clone() * a2[i].clone()
                + s2.clone() * a1[i].clone() + s3.clone() * a0[i].clone();
            builder.assert_eq(l(E + i), sel);
            builder.assert_eq(l(E + i), e_pi[i].clone());
        }
    }
}
