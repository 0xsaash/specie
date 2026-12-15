//! Width-24 AIR for the bridge-in release coin (spec def:release).
//! It proves `coin = commitment_of_12(net, dest, s)` where the salt is derived from the nullifier:
//! `s = h2_12(nf, [DOM_BRIDGE_SALT, 0^11])`. The coin is an ordinary commitment over the derived
//! salt, so a later spend can rebuild the leaf from `(net, dest, s)` and open it.
//! The trace holds three width-24 permutation blocks (salt, `a`, coin).
//! Public inputs: net_word(12) || dest(12) || nf(12) || coin(12).

use p3_air::{Air, AirBuilderWithPublicValues, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::hash::{amount_word_12, DOM_BRIDGE_SALT};
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, pack_w2, perm_block, Consts24, Word12, N2, PB2, W2};

const P_SALT: usize = 0;
const P_A: usize = PB2;
const P_COIN: usize = 2 * PB2;
pub const WIDTH: usize = 3 * PB2;

const PI_NET: usize = 0;
const PI_DEST: usize = N2;
const PI_NF: usize = 2 * N2;
const PI_COIN: usize = 3 * N2;

/// Public-input offset of the network word.
pub const NET_OFF: usize = PI_NET;
/// Public-input offset of the destination word.
pub const DEST_OFF: usize = PI_DEST;
/// Public-input offset of the nullifier word.
pub const NF_OFF: usize = PI_NF;
/// Public-input offset of the released coin word.
pub const COIN_OFF: usize = PI_COIN;
/// Total public-input count (four 12-limb Words).
pub const NUM_PIS: usize = 4 * N2;

fn dom(tag: u32) -> Word12 {
    let mut w = [F::zero(); N2];
    w[0] = F::new(tag);
    w
}

/// Builds the trace and returns it with the derived release coin.
pub fn build_trace(c: &Consts24, net: u64, dest: &Word12, nf: &Word12, rows: usize) -> (RowMajorMatrix<F>, Word12) {
    assert!(rows.is_power_of_two());
    let (p_salt, salt) = perm_block(c, &pack_w2(nf, &dom(DOM_BRIDGE_SALT)));
    let (p_a, a) = perm_block(c, &pack_w2(&amount_word_12(net), dest));
    let (p_coin, coin) = perm_block(c, &pack_w2(&a, &salt));
    let mut row = [F::zero(); WIDTH];
    row[P_SALT..P_SALT + PB2].copy_from_slice(&p_salt);
    row[P_A..P_A + PB2].copy_from_slice(&p_a);
    row[P_COIN..P_COIN + PB2].copy_from_slice(&p_coin);
    let mut v = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        v.extend_from_slice(&row);
    }
    (RowMajorMatrix::new(v, WIDTH), coin)
}

/// Assembles the public-input vector in the order the AIR expects.
pub fn public_inputs(net: u64, dest: &Word12, nf: &Word12, coin: &Word12) -> Vec<F> {
    let mut p = vec![F::zero(); NUM_PIS];
    p[PI_NET..PI_NET + N2].copy_from_slice(&amount_word_12(net));
    p[PI_DEST..PI_DEST + N2].copy_from_slice(dest);
    p[PI_NF..PI_NF + N2].copy_from_slice(nf);
    p[PI_COIN..PI_COIN + N2].copy_from_slice(coin);
    p
}

pub struct BridgeReleaseCoin24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for BridgeReleaseCoin24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for BridgeReleaseCoin24Air {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let local = main.row_slice(0);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let net_w: [AB::Expr; N2];
        let dest: [AB::Expr; N2];
        let nf: [AB::Expr; N2];
        let coin_pi: [AB::Expr; N2];
        {
            let pis = b.public_values();
            net_w = core::array::from_fn(|i| pis[PI_NET + i].into());
            dest = core::array::from_fn(|i| pis[PI_DEST + i].into());
            nf = core::array::from_fn(|i| pis[PI_NF + i].into());
            coin_pi = core::array::from_fn(|i| pis[PI_COIN + i].into());
        }
        let dsalt = |i: usize| -> AB::Expr {
            if i == 0 { AB::Expr::from_canonical_u32(DOM_BRIDGE_SALT) } else { AB::Expr::zero() }
        };
        let salt_in: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { nf[i].clone() } else { dsalt(i - N2) });
        let salt = emit_perm(b, &self.c, salt_in, P_SALT, &l);
        let a_in: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { net_w[i].clone() } else { dest[i - N2].clone() });
        let a = emit_perm(b, &self.c, a_in, P_A, &l);
        let coin_in: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { a[i].clone() } else { salt[i - N2].clone() });
        let coin = emit_perm(b, &self.c, coin_in, P_COIN, &l);
        for i in 0..N2 {
            b.assert_eq(coin[i].clone(), coin_pi[i].clone());
        }
    }
}
