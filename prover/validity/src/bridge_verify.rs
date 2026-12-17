//! Burn attestation AIRs, public inputs, and release derivation vectors.
//! The single-burn and batch AIRs model a reference source chain.
//! Production release verification uses the fold verifier in `specie_fold::vk`.

use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;
use p3_uni_stark::prove;

use crate::config::V3Config;
use crate::hash::amount_word_12;
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, hash_two_n12, perm_block, Consts24, Word12, N2, PB2, W2, ZERO12};

// spec: def:release

/// Domain tag (ASCII "BBAT") seeding the batch release-statement Word fold.
pub const DOM_BURN_BATCH: u32 = 0x4242_4154;

/// One burn inside a batch release proof: gross amount, destination and nullifier.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BurnItem {
    pub gross_amount: u64,
    pub dest_owner: Word12,
    pub nf: Word12,
}

/// Signing-domain limbs a burn or batch names: `(n0, n1, d0, d1)`, low 16-bit limbs first.
#[inline]
pub fn burn_domain() -> [u32; 4] {
    crate::signing_domain::trace_signing_domain()
}

/// Seed Word of the batch statement fold: tag, count, then the four domain limbs.
pub fn batch_seed(count: u32, domain: [u32; 4]) -> Word12 {
    let mut acc = ZERO12;
    acc[0] = F::new(DOM_BURN_BATCH);
    acc[1] = F::new(count);
    acc[2] = F::new(domain[0]);
    acc[3] = F::new(domain[1]);
    acc[4] = F::new(domain[2]);
    acc[5] = F::new(domain[3]);
    acc
}

/// Public inputs of a batch release proof: chain, anchor, contract, digest and count.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BatchBurnPIs {
    pub chain_id: Word12,
    pub anchored_head: Word12,
    pub burn_contract: Word12,
    pub batch_digest: Word12,
    pub batch_count: u32,
}

pub const BATCH_PI_CHAIN: usize = 0;
pub const BATCH_PI_ANCHOR: usize = N2;
pub const BATCH_PI_BURN: usize = 2 * N2;
pub const BATCH_PI_DIGEST: usize = 3 * N2;
pub const BATCH_PI_COUNT: usize = 4 * N2;
pub const BATCH_NUM_PIS: usize = 4 * N2 + 1;
pub const BATCH_WRAP_NUM_PIS: usize = BATCH_NUM_PIS + 8;

// spec: def:release
/// Folds the batch seed and each (amount, dest, nf) into the canonical statement digest.
pub fn batch_statement_digest(c: &Consts24, items: &[BurnItem], domain: [u32; 4]) -> Word12 {
    let mut acc = batch_seed(items.len() as u32, domain);
    for it in items {
        acc = hash_two_n12(c, &acc, &amount_word_12(it.gross_amount));
        acc = hash_two_n12(c, &acc, &it.dest_owner);
        acc = hash_two_n12(c, &acc, &it.nf);
    }
    acc
}

impl BatchBurnPIs {
    pub fn from_items(
        c: &Consts24,
        chain_id: Word12,
        anchored_head: Word12,
        burn_contract: Word12,
        items: &[BurnItem],
        domain: [u32; 4],
    ) -> Self {
        assert!(!items.is_empty() && items.len() <= crate::registry_w24::MAX_BRIDGE_PROOFS as usize);
        Self {
            chain_id,
            anchored_head,
            burn_contract,
            batch_digest: batch_statement_digest(c, items, domain),
            batch_count: items.len() as u32,
        }
    }

    pub fn to_pis(&self) -> Vec<F> {
        let mut v = vec![F::zero(); BATCH_NUM_PIS];
        v[BATCH_PI_CHAIN..BATCH_PI_CHAIN + N2].copy_from_slice(&self.chain_id);
        v[BATCH_PI_ANCHOR..BATCH_PI_ANCHOR + N2].copy_from_slice(&self.anchored_head);
        v[BATCH_PI_BURN..BATCH_PI_BURN + N2].copy_from_slice(&self.burn_contract);
        v[BATCH_PI_DIGEST..BATCH_PI_DIGEST + N2].copy_from_slice(&self.batch_digest);
        v[BATCH_PI_COUNT] = F::new(self.batch_count);
        v
    }
}


/// Fixed BatchBurnAttestAir height: one row per burn slot, equal to MAX_BRIDGE_PROOFS.
pub const BATCH_BURN_ROWS: usize = 32;
const _: () = assert!(
    BATCH_BURN_ROWS == crate::registry_w24::MAX_BRIDGE_PROOFS as usize && BATCH_BURN_ROWS.is_power_of_two(),
    "BATCH_BURN_ROWS must equal MAX_BRIDGE_PROOFS (power of two)"
);

/// One witnessed foreign burn in a batch trace; nf is derived from chain_id and burn_id.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BatchBurnWitness {
    pub gross_amount: u64,
    pub dest_owner: Word12,
    pub burn_id: Word12,
    /// Signing-domain pair this burn names, four 16-bit limbs, low first.
    pub domain: [u32; 4],
}

impl BatchBurnWitness {
    /// A burn naming the trace-time signing domain.
    pub fn new(gross_amount: u64, dest_owner: Word12, burn_id: Word12) -> Self {
        Self { gross_amount, dest_owner, burn_id, domain: burn_domain() }
    }

    pub fn to_item(&self, c: &Consts24, chain_id: &Word12) -> BurnItem {
        BurnItem {
            gross_amount: self.gross_amount,
            dest_owner: self.dest_owner,
            nf: expected_nf(c, chain_id, &self.burn_id),
        }
    }
}

const BB_ACTIVE: usize = 0;
const BB_CNT: usize = BB_ACTIVE + 1;
const BB_GLO: usize = BB_CNT + 1;
const BB_GHI: usize = BB_GLO + 1;
const BB_GBITS: usize = BB_GHI + 1;
const BB_DEST: usize = BB_GBITS + 32;
const BB_BURNID: usize = BB_DEST + N2;
const BB_DOM: usize = BB_BURNID + N2;
const BB_ACC: usize = BB_DOM + 4;
const BB_NF_PERM: usize = BB_ACC + N2;
const BB_F_AMT: usize = BB_NF_PERM + PB2;
const BB_F_DEST: usize = BB_F_AMT + PB2;
const BB_F_NF: usize = BB_F_DEST + PB2;
pub const BATCH_WIDTH: usize = BB_F_NF + PB2;
pub const BB_ACTIVE_COL: usize = BB_ACTIVE;

/// Builds the 32-row batch trace and 49-element public inputs for 1 to 32 burns.
pub fn build_batch_trace_and_pis(
    c: &Consts24,
    chain_id: Word12,
    anchored_head: Word12,
    burn_contract: Word12,
    burns: &[BatchBurnWitness],
) -> (RowMajorMatrix<F>, BatchBurnPIs) {
    assert!(
        !burns.is_empty() && burns.len() <= BATCH_BURN_ROWS,
        "batch burn count must lie in 1..={BATCH_BURN_ROWS}, got {}",
        burns.len()
    );
    let items: Vec<BurnItem> = burns.iter().map(|b| b.to_item(c, &chain_id)).collect();
    let domain = burns[0].domain;
    let pis = BatchBurnPIs::from_items(c, chain_id, anchored_head, burn_contract, &items, domain);
    let trace = build_batch_trace(c, &chain_id, burns);
    (trace, pis)
}

/// Builds the 32-row BatchBurnAttestAir trace over 1 to 32 burns.
pub fn build_batch_trace(
    c: &Consts24,
    chain_id: &Word12,
    burns: &[BatchBurnWitness],
) -> RowMajorMatrix<F> {
    assert!(
        !burns.is_empty() && burns.len() <= BATCH_BURN_ROWS,
        "batch burn count must lie in 1..={BATCH_BURN_ROWS}, got {}",
        burns.len()
    );
    let b_cnt = burns.len();
    let mut values = vec![F::zero(); BATCH_BURN_ROWS * BATCH_WIDTH];
    let mut acc = batch_seed(b_cnt as u32, burns[0].domain);
    let mut cnt = 0u32;

    for row in 0..BATCH_BURN_ROWS {
        let base = row * BATCH_WIDTH;
        let active = row < b_cnt;
        if active {
            cnt += 1;
        }
        let (glo, ghi, dest, burn_id) = if active {
            let b = &burns[row];
            let lo = (b.gross_amount & 0xFFFF) as u32;
            let hi = ((b.gross_amount >> 16) & 0xFFFF) as u32;
            (lo, hi, b.dest_owner, b.burn_id)
        } else {
            (0u32, 0u32, ZERO12, ZERO12)
        };

        values[base + BB_ACTIVE] = F::from_bool(active);
        values[base + BB_CNT] = F::new(cnt);
        values[base + BB_GLO] = F::new(glo);
        values[base + BB_GHI] = F::new(ghi);
        for k in 0..16 {
            values[base + BB_GBITS + k] = F::from_bool(((glo >> k) & 1) == 1);
            values[base + BB_GBITS + 16 + k] = F::from_bool(((ghi >> k) & 1) == 1);
        }
        values[base + BB_DEST..base + BB_DEST + N2].copy_from_slice(&dest);
        values[base + BB_BURNID..base + BB_BURNID + N2].copy_from_slice(&burn_id);
        if active {
            for k in 0..4 {
                values[base + BB_DOM + k] = F::new(burns[row].domain[k]);
            }
        }
        values[base + BB_ACC..base + BB_ACC + N2].copy_from_slice(&acc);

        let mut nf_in = [F::zero(); W2];
        nf_in[..N2].copy_from_slice(chain_id);
        nf_in[N2..].copy_from_slice(&burn_id);
        let (nf_blk, nf_out) = perm_block(c, &nf_in);
        values[base + BB_NF_PERM..base + BB_NF_PERM + PB2].copy_from_slice(&nf_blk);

        let mut amt_in = [F::zero(); W2];
        amt_in[..N2].copy_from_slice(&acc);
        amt_in[N2] = F::new(glo);
        amt_in[N2 + 1] = F::new(ghi);
        let (amt_blk, acc1) = perm_block(c, &amt_in);
        values[base + BB_F_AMT..base + BB_F_AMT + PB2].copy_from_slice(&amt_blk);

        let mut dest_in = [F::zero(); W2];
        dest_in[..N2].copy_from_slice(&acc1);
        dest_in[N2..].copy_from_slice(&dest);
        let (dest_blk, acc2) = perm_block(c, &dest_in);
        values[base + BB_F_DEST..base + BB_F_DEST + PB2].copy_from_slice(&dest_blk);

        let mut fnf_in = [F::zero(); W2];
        fnf_in[..N2].copy_from_slice(&acc2);
        fnf_in[N2..].copy_from_slice(&nf_out);
        let (fnf_blk, acc3) = perm_block(c, &fnf_in);
        values[base + BB_F_NF..base + BB_F_NF + PB2].copy_from_slice(&fnf_blk);

        if active {
            acc = acc3;
        }
    }
    RowMajorMatrix::new(values, BATCH_WIDTH)
}

/// Stand-in batch burn-attestation AIR: 49 statement PIs and a fixed 32-row trace.
pub struct BatchBurnAttestAir {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for BatchBurnAttestAir {
    fn width(&self) -> usize {
        BATCH_WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for BatchBurnAttestAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let next = main.row_slice(1);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let one = AB::Expr::one();

        let (chain_pi, digest_pi, cnt_pi): ([AB::Expr; N2], [AB::Expr; N2], AB::Expr) = {
            let pis = builder.public_values();
            (
                core::array::from_fn(|i| pis[BATCH_PI_CHAIN + i].into()),
                core::array::from_fn(|i| pis[BATCH_PI_DIGEST + i].into()),
                pis[BATCH_PI_COUNT].into(),
            )
        };

        let active = l(BB_ACTIVE);
        let inactive = one.clone() - active.clone();
        let next_active: AB::Expr = next[BB_ACTIVE].into();

        builder.assert_zero(active.clone() * (active.clone() - one.clone()));
        builder.when_first_row().assert_eq(active.clone(), one.clone());
        builder.when_transition().assert_zero(inactive.clone() * next_active.clone());
        builder.when_first_row().assert_eq(l(BB_CNT), one.clone());
        builder.when_transition().assert_eq(next[BB_CNT].into(), l(BB_CNT) + next_active.clone());
        builder.when_last_row().assert_eq(l(BB_CNT), cnt_pi.clone());

        builder.assert_zero(inactive.clone() * l(BB_GLO));
        builder.assert_zero(inactive.clone() * l(BB_GHI));
        let mut glo_rec = AB::Expr::zero();
        let mut ghi_rec = AB::Expr::zero();
        for k in 0..16 {
            let blo = l(BB_GBITS + k);
            let bhi = l(BB_GBITS + 16 + k);
            builder.assert_zero(blo.clone() * (blo.clone() - one.clone()));
            builder.assert_zero(bhi.clone() * (bhi.clone() - one.clone()));
            let pow = AB::Expr::from(F::new(1u32 << k));
            glo_rec += blo * pow.clone();
            ghi_rec += bhi * pow;
        }
        builder.assert_eq(l(BB_GLO), glo_rec);
        builder.assert_eq(l(BB_GHI), ghi_rec);
        for i in 0..N2 {
            builder.assert_zero(inactive.clone() * l(BB_DEST + i));
            builder.assert_zero(inactive.clone() * l(BB_BURNID + i));
        }

        builder.when_first_row().assert_eq(l(BB_ACC), AB::Expr::from(F::new(DOM_BURN_BATCH)));
        builder.when_first_row().assert_eq(l(BB_ACC + 1), cnt_pi);
        for i in 0..4 {
            builder.when_first_row().assert_eq(l(BB_ACC + 2 + i), l(BB_DOM + i));
            builder.assert_zero(inactive.clone() * l(BB_DOM + i));
            builder.when_transition().assert_zero(
                next_active.clone() * (next[BB_DOM + i].into() - l(BB_DOM + i)),
            );
        }
        for i in 6..N2 {
            builder.when_first_row().assert_zero(l(BB_ACC + i));
        }

        let nf_in: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i < N2 { chain_pi[i].clone() } else { l(BB_BURNID + (i - N2)) }
        });
        let nf_out = emit_perm(builder, &self.c, nf_in, BB_NF_PERM, &l);

        let amt_in: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i < N2 {
                l(BB_ACC + i)
            } else if i == N2 {
                l(BB_GLO)
            } else if i == N2 + 1 {
                l(BB_GHI)
            } else {
                AB::Expr::zero()
            }
        });
        let acc1 = emit_perm(builder, &self.c, amt_in, BB_F_AMT, &l);

        let dest_in: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i < N2 { acc1[i].clone() } else { l(BB_DEST + (i - N2)) }
        });
        let acc2 = emit_perm(builder, &self.c, dest_in, BB_F_DEST, &l);

        let fnf_in: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i < N2 { acc2[i].clone() } else { nf_out[i - N2].clone() }
        });
        let acc3 = emit_perm(builder, &self.c, fnf_in, BB_F_NF, &l);

        for i in 0..N2 {
            let next_val = active.clone() * acc3[i].clone() + inactive.clone() * l(BB_ACC + i);
            builder.when_transition().assert_eq(next[BB_ACC + i].into(), next_val.clone());
            builder.when_last_row().assert_eq(next_val, digest_pi[i].clone());
        }
    }
}


/// Public inputs of a burn proof; bound to the release effect, never re-derived by Specie.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BurnPIs {
    pub remote_chain_id: Word12,
    pub anchored_head: Word12,
    pub burn_contract: Word12,
    pub amount: u64,
    pub dest_owner: Word12,
    pub nf: Word12,
    pub burn_id: Word12,
}

pub const PI_AMOUNT: usize = 0;
pub const PI_DEST: usize = N2;
pub const PI_NF: usize = 2 * N2;
pub const PI_CHAIN: usize = 3 * N2;
pub const PI_ANCHOR: usize = 4 * N2;
pub const PI_BURN: usize = 5 * N2;
pub const PI_BURNID: usize = 6 * N2;
pub const NUM_PIS: usize = 7 * N2;

impl BurnPIs {
    pub fn to_pis(&self) -> Vec<F> {
        let mut v = vec![F::zero(); NUM_PIS];
        v[PI_AMOUNT..PI_AMOUNT + N2].copy_from_slice(&amount_word_12(self.amount));
        v[PI_DEST..PI_DEST + N2].copy_from_slice(&self.dest_owner);
        v[PI_NF..PI_NF + N2].copy_from_slice(&self.nf);
        v[PI_CHAIN..PI_CHAIN + N2].copy_from_slice(&self.remote_chain_id);
        v[PI_ANCHOR..PI_ANCHOR + N2].copy_from_slice(&self.anchored_head);
        v[PI_BURN..PI_BURN + N2].copy_from_slice(&self.burn_contract);
        v[PI_BURNID..PI_BURNID + N2].copy_from_slice(&self.burn_id);
        v
    }
}


const A_COMMIT: usize = 0;
pub const WIDTH: usize = PB2;

/// Nullifier a burn identified by (remote_chain_id, burn_id) must expose.
pub fn expected_nf(c: &Consts24, remote_chain_id: &Word12, burn_id: &Word12) -> Word12 {
    hash_two_n12(c, remote_chain_id, burn_id)
}

/// Builds the BurnAttestAir trace for the given public inputs.
pub fn build_trace(c: &Consts24, pis: &BurnPIs, rows: usize) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    assert!(rows >= 2, "burn-attest trace must be height >= 2 (a 1-row trace degenerates FRI to 0 commit phases)");
    let mut input = [F::zero(); W2];
    input[..N2].copy_from_slice(&pis.remote_chain_id);
    input[N2..].copy_from_slice(&pis.burn_id);
    let (p, _) = perm_block(c, &input);
    let mut row = [F::zero(); WIDTH];
    row[A_COMMIT..A_COMMIT + PB2].copy_from_slice(&p);
    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub struct BurnAttestAir {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for BurnAttestAir {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for BurnAttestAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let input: [AB::Expr; W2];
        let nf: [AB::Expr; N2];
        {
            let pis = builder.public_values();
            input = core::array::from_fn(|i| if i < N2 { pis[PI_CHAIN + i].into() } else { pis[PI_BURNID + (i - N2)].into() });
            nf = core::array::from_fn(|i| pis[PI_NF + i].into());
        }
        let out = emit_perm(builder, &self.c, input, A_COMMIT, &l);
        for i in 0..N2 {
            builder.assert_eq(out[i].clone(), nf[i].clone());
        }
    }
}

// spec: def:envelope

/// The launch verifier profile version.
pub const ENVELOPE_VERSION_V1: u32 = 1;

/// Builds the config Word [envelope_version, staleness_window, 0^10] that the circuit gate pins.
pub fn conformant_cfg_word(staleness_window: u32) -> Word12 {
    let mut cfg = ZERO12;
    cfg[0] = F::new(ENVELOPE_VERSION_V1);
    cfg[1] = F::new(staleness_window);
    cfg
}


// spec: def:register
/// Emits release derivation KATs at the 372-bit digest.
pub fn kat_json(c: &Consts24, spec_version: &str) -> String {
    use crate::bridge_register::hexw_12 as hexw;
    use crate::state_machine::{release_fee, release_net, AGG_LAG, F_FEE, FLOOR};
    let height = AGG_LAG + 1;
    let chain_id: Word12 = core::array::from_fn(|i| F::new(0x1000 + i as u32));
    let dest: Word12 = core::array::from_fn(|i| F::new(0x2000 + i as u32));
    let burn_id: Word12 = core::array::from_fn(|i| F::new(0x3000 + i as u32));
    let amount = 25_000u64;
    let nf = expected_nf(c, &chain_id, &burn_id);
    let salt = crate::hash::bridge_derived_salt_12(c, &nf);
    let fee = release_fee(height, amount);
    let net = release_net(height, amount).expect("sample_release amount must mint at AGG_LAG+1");
    let coin = crate::hash::bridge_released_coin_12(c, net, &dest, &nf);
    let simple_word = |x: u32| -> Word12 { let mut w = ZERO12; w[0] = F::new(x); w };
    let materialization_samples = [(150u64, simple_word(0xDE0001), simple_word(11)),
                                   (10_000, simple_word(0xDE0002), simple_word(22))]
        .into_iter()
        .map(|(gross, owner, sample_nf)| {
            let sample_fee = release_fee(height, gross);
            let sample_net = gross - sample_fee;
            format!(
                "    {{ \"a\": {gross}, \"f_fee\": {F_FEE}, \"release_fee\": {sample_fee}, \"net\": {sample_net}, \"dest_owner\": \"{}\", \"nf\": \"{}\", \"derived_salt\": \"{}\", \"released_coin\": \"{}\" }}",
                hexw(&owner), hexw(&sample_nf),
                hexw(&crate::hash::bridge_derived_salt_12(c, &sample_nf)),
                hexw(&crate::hash::bridge_released_coin_12(c, sample_net, &owner, &sample_nf)),
            )
        })
        .collect::<Vec<_>>().join(",\n");
    format!(
        r#"{{
  "spec_version": "{spec}",
  "digest_width": 24,
  "dom_bridge_salt": "0x{dom_salt:08x}",
  "envelope_version": {ev},
  "f_fee": {ffee},
  "floor": {floor},
  "min_release_amount": {minamt},
  "materialization_samples": [
{materialization_samples}
  ],
  "sample_release": {{
    "chain_id": "{cid}",
    "amount": {amount},
    "dest_owner": "{dest}",
    "burn_id": "{burnid}",
    "nf": "{nf}",
    "derived_salt": "{salt}",
    "release_fee": {fee},
    "net_amount": {net},
    "released_coin": "{coin}"
  }}
}}
"#,
        spec = spec_version,
        ev = ENVELOPE_VERSION_V1,
        ffee = F_FEE,
        floor = FLOOR,
        dom_salt = crate::hash::DOM_BRIDGE_SALT,
        minamt = F_FEE + FLOOR,
        cid = hexw(&chain_id),
        amount = amount,
        dest = hexw(&dest),
        burnid = hexw(&burn_id),
        nf = hexw(&nf),
        salt = hexw(&salt),
        fee = fee,
        net = net,
        coin = hexw(&coin),
        materialization_samples = materialization_samples,
    )
}

/// Proves a burn for the given public inputs (test and relayer helper).
pub fn prove_burn(c: &Consts24, config: &V3Config, pis: &BurnPIs) -> p3_uni_stark::Proof<V3Config> {
    let air = BurnAttestAir { c: c.clone() };
    let trace = build_trace(c, pis, 2);
    prove(config, &air, trace, &pis.to_pis())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn w(k: u32) -> Word12 {
        core::array::from_fn(|i| F::new(k.wrapping_mul(1000).wrapping_add(i as u32).wrapping_add(1)))
    }

    fn sample_burn() -> (Consts24, BurnPIs) {
        let c = Consts24::frozen();
        let chain_id = w(7);
        let burn_contract = w(9);
        let anchor_state = w(11);
        let amount = 25_000u64;
        let dest_owner = w(13);
        let burn_id = w(17);
        let nf = expected_nf(&c, &chain_id, &burn_id);
        let pis = BurnPIs { remote_chain_id: chain_id, anchored_head: anchor_state, burn_contract, amount, dest_owner, nf, burn_id };
        (c, pis)
    }

    #[test]
    #[should_panic(expected = "height >= 2")]
    fn degenerate_single_row_burn_trace_is_rejected() {
        let (c, pis) = sample_burn();
        let _ = build_trace(&c, &pis, 1);
    }

    #[test]
    fn oversize_degree_bits_rejected_before_alloc() {
        let (c, pis) = sample_burn();
        let config = crate::config::make_config();
        let air = BurnAttestAir { c: c.clone() };
        let proof = prove_burn(&c, &config, &pis);
        assert!(
            p3_uni_stark::verify(&config, &air, &proof, &pis.to_pis()).is_ok(),
            "the honest burn proof must verify at its real degree_bits"
        );
        let mut v = serde_json::to_value(&proof).expect("proof serializes");
        v["degree_bits"] = serde_json::Value::from(33u64);
        let bad: p3_uni_stark::Proof<V3Config> =
            serde_json::from_value(v).expect("mutated proof deserializes");
        let e = p3_uni_stark::verify(&config, &air, &bad, &pis.to_pis())
            .expect_err("a degree_bits past MAX_DEGREE_BITS must NOT verify");
        assert!(
            matches!(e, p3_uni_stark::VerificationError::InvalidProofShape),
            "an oversize degree_bits must be a graceful InvalidProofShape (rejected BEFORE the 1<<degree_bits alloc), got {e:?}"
        );
    }

    #[test]
    fn kat_pins_release_derivations() {
        use crate::bridge_register::hexw_12;
        let c = Consts24::frozen();
        let chain_id: Word12 = core::array::from_fn(|i| F::new(0x1000 + i as u32));
        let dest: Word12 = core::array::from_fn(|i| F::new(0x2000 + i as u32));
        let burn_id: Word12 = core::array::from_fn(|i| F::new(0x3000 + i as u32));
        let amount = 25_000u64;
        let nf = expected_nf(&c, &chain_id, &burn_id);
        let height = crate::state_machine::AGG_LAG + 1;
        let fee = crate::state_machine::release_fee(height, amount);
        let net = crate::state_machine::release_net(height, amount).expect("sample_release amount must mint");
        let coin = crate::hash::bridge_released_coin_12(&c, net, &dest, &nf);
        let kat = kat_json(&c, "0.18");
        assert!(
            kat.contains(&format!("\"envelope_version\": {ENVELOPE_VERSION_V1}")),
            "KAT pins the admitted verifier profile"
        );
        assert!(!kat.contains("release_vk_envelope"), "the descriptor envelope must be gone from the KAT");
        assert!(kat.contains(&format!("\"release_fee\": {fee}")), "KAT pins the production release_fee");
        assert!(kat.contains(&hexw_12(&coin)), "KAT pins the front-run-safe released coin");
        assert!(kat.contains(&hexw_12(&crate::hash::bridge_derived_salt_12(&c, &nf))), "KAT pins the derived salt");
    }

    #[test]
    fn batch_statement_digest_commits_order_count_and_every_field() {
        let c = Consts24::frozen();
        let cid = w(1);
        let ag = w(2);
        let bc = w(3);
        let a = BurnItem { gross_amount: 25_000, dest_owner: w(10), nf: expected_nf(&c, &cid, &w(100)) };
        let b = BurnItem { gross_amount: 40_000, dest_owner: w(11), nf: expected_nf(&c, &cid, &w(101)) };
        let domain = burn_domain();
        let pis = BatchBurnPIs::from_items(&c, cid, ag, bc, &[a, b], domain);
        let flat = pis.to_pis();
        assert_eq!(flat.len(), BATCH_NUM_PIS);
        assert_eq!(BATCH_NUM_PIS, 49);
        assert_eq!(BATCH_WRAP_NUM_PIS, 57);
        assert_eq!(flat[BATCH_PI_COUNT], F::new(2));
        assert_ne!(batch_statement_digest(&c, &[a, b], domain), batch_statement_digest(&c, &[b, a], domain));
        assert_ne!(batch_statement_digest(&c, &[a, b], domain), batch_statement_digest(&c, &[a], domain));
        let mut a_amt = a; a_amt.gross_amount += 1;
        assert_ne!(batch_statement_digest(&c, &[a, b], domain), batch_statement_digest(&c, &[a_amt, b], domain));
        let mut a_dest = a; a_dest.dest_owner = w(99);
        assert_ne!(batch_statement_digest(&c, &[a, b], domain), batch_statement_digest(&c, &[a_dest, b], domain));
        let mut a_nf = a; a_nf.nf = w(98);
        assert_ne!(batch_statement_digest(&c, &[a, b], domain), batch_statement_digest(&c, &[a_nf, b], domain));
        let other = crate::signing_domain::Network::Regtest.domain_limbs(0);
        assert_ne!(
            batch_statement_digest(&c, &[a, b], domain),
            batch_statement_digest(&c, &[a, b], other),
            "the domain limbs must reach the batch seed"
        );
    }
}
