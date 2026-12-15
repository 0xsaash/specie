//! Width-24 AIR deriving a bridge `chain_id` from its parameters (spec def:registry,
//! rule:bridgeregister).
//! `chain_id` is the Merkle-Damgard fold `acc = [DOM_CHAIN_ID, 0^11]; acc = h2(acc, W_i)` over the
//! five canonical parameter Words (burn_contract, anchor_genesis, recovery_rule,
//! release_vk_commit, config). The AIR proves `chain_id` from those parameters and exposes
//! `anchor_genesis`, so the register component can weld the inserted leaf's anchor and chain id to
//! this fold. It also pins the config Word to the supported envelope version.
//! Five width-24 Poseidon2 blocks. Public inputs: W0..W4 (5x12) || chain_id(12) = 72.

use p3_air::{Air, AirBuilderWithPublicValues, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::bridge_register::DOM_CHAIN_ID;
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, pack_w2, perm_block, Consts24, Word12, N2, PB2, W2};

// spec: def:registry
/// Number of canonical parameter Words folded into the chain id.
pub const NW: usize = 5;

pub const WIDTH: usize = NW * PB2;

const W0: usize = 0;

/// Public-input offset of parameter word k, derived from the wire's parameter order.
pub const fn param_off(k: usize) -> usize {
    assert!(k < NW, "param word index out of range for this fold's arity");
    k * N2
}

/// Public-input offset of the burn contract word.
pub const BURN_CONTRACT_OFF: usize = param_off(crate::tx_wire::pw::BURN_CONTRACT);
/// Public-input offset of the anchor genesis word.
pub const ANCHOR_GENESIS_OFF: usize = param_off(crate::tx_wire::pw::ANCHOR_GENESIS);
/// Public-input offset of the recovery rule word.
pub const RECOVERY_RULE_OFF: usize = param_off(crate::tx_wire::pw::RECOVERY_RULE);
/// Public-input offset of the release verifier-key commitment word.
pub const RELEASE_VK_COMMIT_OFF: usize = param_off(crate::tx_wire::pw::RELEASE_VK_COMMIT);
/// Offset of the config Word [envelope_version, staleness_window, 0^10], the last parameter.
pub const CFG_OFF: usize = param_off(crate::tx_wire::pw::CFG);

const _: () = assert!(NW == crate::tx_wire::pw::COUNT, "chain_id_fold24 arity != tx_wire::pw::COUNT");
const _: () = assert!(CFG_OFF == (NW - 1) * N2, "the config Word must be the LAST param word");

const CFG: usize = CFG_OFF;
const CHAIN_ID: usize = NW * N2;
/// Public-input offset of the derived chain id.
pub const CHAIN_ID_OFF: usize = CHAIN_ID;
/// Total public-input count (72).
pub const NUM_PIS: usize = CHAIN_ID + N2;

/// Named column blocks of the main trace, one Poseidon2 block per fold step.
pub const COLUMNS: &[(&str, usize)] = &[
    ("FOLD0", 0 * PB2),
    ("FOLD1", 1 * PB2),
    ("FOLD2", 2 * PB2),
    ("FOLD3", 3 * PB2),
    ("FOLD4", 4 * PB2),
    ("WIDTH", WIDTH),
];
const _: () = assert!(NW == 5, "chain_id_fold24::COLUMNS names five fold blocks; NW changed");


fn seed() -> Word12 {
    let mut w = [F::zero(); N2];
    w[0] = F::from_canonical_u32(DOM_CHAIN_ID);
    w
}

/// Builds the fold trace for the given parameter Words.
pub fn build_trace(c: &Consts24, param_words: &[Word12; NW], rows: usize) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    let mut row = vec![F::zero(); WIDTH];
    let mut acc = seed();
    for (i, w) in param_words.iter().enumerate() {
        let (blk, out) = perm_block(c, &pack_w2(&acc, w));
        row[i * PB2..i * PB2 + PB2].copy_from_slice(&blk);
        acc = out;
    }
    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

/// Assembles the public inputs: the parameter Words followed by the derived chain id.
pub fn public_inputs(c: &Consts24, param_words: &[Word12; NW]) -> Vec<F> {
    let mut out = Vec::with_capacity(NUM_PIS);
    for w in param_words.iter() {
        out.extend_from_slice(w);
    }
    out.extend_from_slice(&crate::bridge_register::chain_id_12(c, param_words));
    out
}

pub struct ChainIdFold24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for ChainIdFold24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for ChainIdFold24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pi: Vec<AB::Expr> = {
            let pis = builder.public_values();
            (0..NUM_PIS).map(|i| pis[i].into()).collect()
        };
        let l = |i: usize| -> AB::Expr { local[i].into() };

        let mut acc: [AB::Expr; N2] = core::array::from_fn(|i| {
            if i == 0 { AB::Expr::from(F::from_canonical_u32(DOM_CHAIN_ID)) } else { AB::Expr::zero() }
        });
        for step in 0..NW {
            let inp: [AB::Expr; W2] =
                core::array::from_fn(|i| if i < N2 { acc[i].clone() } else { pi[W0 + step * N2 + (i - N2)].clone() });
            acc = emit_perm(builder, &self.c, inp, step * PB2, &l);
        }
        for i in 0..N2 {
            builder.assert_eq(acc[i].clone(), pi[CHAIN_ID + i].clone());
        }

        // spec: rule:bridgeregister
        // Pins only the config Word. The release_vk_commit Word is left free: each chain supplies
        // its own verifier key, and the in-fold release check binds it to the frozen shape.
        builder.assert_eq(pi[CFG].clone(), AB::Expr::from(F::from_canonical_u32(crate::bridge_verify::ENVELOPE_VERSION_V1)));
        for i in 2..N2 {
            builder.assert_eq(pi[CFG + i].clone(), AB::Expr::zero());
        }
    }
}
