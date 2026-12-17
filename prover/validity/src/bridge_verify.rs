//! Native peg soundness for bridge-in releases: verifies the foreign burn-inclusion proof
//! against the chain's registered verifier and binds its public inputs to the release effect.
//! Without this a release (nullifier insert, reserve debit, coin insert) would not check that a
//! remote burn happened.
//!
//! A single-release proof binds chain id, anchored head, burn contract, amount, dest and nf.
//! A batch proof folds many burns into one statement digest (DOM_BURN_BATCH) of count 1 to 32.
//! A valid proof with unbound inputs would be theft. This is the native reference; the live path
//! is the generic in-fold verifier in `specie_fold::vk`. `BurnAttestAir` and `BatchBurnAttestAir`
//! are stand-in translators for a dummy chain, not verifiers Specie selects.

use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;
use p3_uni_stark::{prove, verify, StarkGenericConfig};

use crate::bridge_release::{apply_releases_12, Release12, ReleaseError};
use crate::config::V3Config;
use crate::hash::amount_word_12;
use crate::indexed_tree_w24::BlockStateTree;
use crate::nullifier_w24::Nullifier;
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, hash_two_n12, perm_block, Consts24, Word12, N2, PB2, W2, ZERO12};
use crate::registry_w24::Registry;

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


/// Registered per-chain parameters a release check consults.
#[derive(Clone, Copy)]
pub struct ChainParams {
    pub chain_id: Word12,
    pub envelope_version: u32,
    pub burn_contract: Word12,
    pub anchor_state: Word12,
}

/// The release effect a proof must attest: gross and net amount, destination, nf and coin.
#[derive(Clone, Copy)]
pub struct ReleaseEffect {
    pub amount: u64,
    pub net_amount: u64,
    pub dest_owner: Word12,
    pub nf: Word12,
    pub coin: Word12,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyError {
    // spec: rule:bridgeregister
    UnknownVk,
    BadProof,
    PiUnbound,
    CoinMismatch,
    StaleAnchor,
    WeakConfig,
}

// spec: rule:bridgein
/// Verifies the burn proof and binds its public inputs to the release effect.
pub fn verify_release(
    c: &Consts24,
    config: &V3Config,
    proof: &p3_uni_stark::Proof<V3Config>,
    pis: &BurnPIs,
    params: &ChainParams,
    effect: &ReleaseEffect,
) -> Result<(), VerifyError> {
    if params.envelope_version != ENVELOPE_VERSION_V1 {
        return Err(VerifyError::UnknownVk);
    }
    let (cfg_lb, cfg_nq, cfg_pow) = config.pcs().fri_params();
    if cfg_lb < crate::config::PROD_LOG_BLOWUP
        || cfg_nq < crate::config::PROD_NUM_QUERIES
        || cfg_pow < crate::config::PROD_POW_BITS
    {
        return Err(VerifyError::WeakConfig);
    }
    let air = BurnAttestAir { c: c.clone() };
    if verify(config, &air, proof, &pis.to_pis()).is_err() {
        return Err(VerifyError::BadProof);
    }
    if pis.amount != effect.amount
        || pis.dest_owner != effect.dest_owner
        || pis.nf != effect.nf
        || pis.remote_chain_id != params.chain_id
        || pis.burn_contract != params.burn_contract
    {
        return Err(VerifyError::PiUnbound);
    }
    // spec: rule:bridgein
    if pis.anchored_head != params.anchor_state {
        return Err(VerifyError::StaleAnchor);
    }
    if effect.net_amount > effect.amount
        || effect.coin != crate::hash::bridge_released_coin_12(c, effect.net_amount, &pis.dest_owner, &pis.nf)
    {
        return Err(VerifyError::CoinMismatch);
    }
    Ok(())
}


/// Per-release proof bundle the node verifies and then applies.
pub struct ReleaseWitness {
    pub chain_id: Word12,
    pub amount: u64,
    pub dest_owner: Word12,
    pub nf: Word12,
    pub pis: BurnPIs,
    pub proof: p3_uni_stark::Proof<V3Config>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReleaseGateError {
    Unregistered,
    BelowFee,
    AboveMax,
    Verify(VerifyError),
    Apply(ReleaseError),
}

// spec: rule:bridgein, rule:releaseheight
/// Gates every release on its proof, then applies reserve and nullifier effects atomically.
pub fn verify_and_apply_releases(
    c: &Consts24,
    config: &V3Config,
    registry: &mut Registry,
    nullifier: &mut Nullifier,
    witnesses: &[ReleaseWitness],
    chain_params: impl Fn(&Word12) -> Option<(u32, Word12)>,
    height: u64,
) -> Result<(), ReleaseGateError> {
    if height <= crate::state_machine::AGG_LAG {
        return Ok(());
    }
    for w in witnesses {
        let (envelope_version, burn_contract) =
            chain_params(&w.chain_id).ok_or(ReleaseGateError::Unregistered)?;
        let anchor_state = registry
            .anchor(&w.chain_id)
            .map(|(a, _)| a)
            .ok_or(ReleaseGateError::Unregistered)?;
        let params = ChainParams { chain_id: w.chain_id, envelope_version, burn_contract, anchor_state };
        // spec: def:release
        if w.amount < crate::state_machine::F_FEE + crate::state_machine::FLOOR {
            return Err(ReleaseGateError::BelowFee);
        }
        if w.amount > crate::hash::A_MAX {
            return Err(ReleaseGateError::AboveMax);
        }
        let net = w.amount - crate::state_machine::F_FEE;
        let coin = crate::hash::bridge_released_coin_12(c, net, &w.dest_owner, &w.nf);
        let effect = ReleaseEffect { amount: w.amount, net_amount: net, dest_owner: w.dest_owner, nf: w.nf, coin };
        verify_release(c, config, &w.proof, &w.pis, &params, &effect)
            .map_err(ReleaseGateError::Verify)?;
    }
    let releases: Vec<Release12> = witnesses
        .iter()
        .map(|w| Release12 { chain_id: w.chain_id, amount: w.amount, nf: w.nf })
        .collect();
    apply_releases_12(c, registry, nullifier, &releases, height).map_err(ReleaseGateError::Apply)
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

/// Gates, applies reserve and nullifier effects, then inserts each released coin into the state tree.
pub fn apply_bridge_in(
    c: &Consts24,
    config: &V3Config,
    tree: &mut BlockStateTree,
    registry: &mut Registry,
    nullifier: &mut Nullifier,
    witnesses: &[ReleaseWitness],
    chain_params: impl Fn(&Word12) -> Option<(u32, Word12)>,
    height: u64,
) -> Result<(), ReleaseGateError> {
    // spec: rule:releaseheight
    if height <= crate::state_machine::AGG_LAG {
        return Ok(());
    }
    verify_and_apply_releases(c, config, registry, nullifier, witnesses, chain_params, height)?;
    for w in witnesses {
        let net = w.amount - crate::state_machine::F_FEE;
        let coin = crate::hash::bridge_released_coin_12(c, net, &w.dest_owner, &w.nf);
        tree.insert(coin);
    }
    Ok(())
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
    use crate::config::{make_config, make_config_production};

    const H_APPLY: u64 = crate::state_machine::AGG_LAG + 1;

    fn w(k: u32) -> Word12 {
        core::array::from_fn(|i| F::new(k.wrapping_mul(1000).wrapping_add(i as u32).wrapping_add(1)))
    }

    fn setup() -> (Consts24, V3Config, ChainParams, BurnPIs, ReleaseEffect) {
        let c = Consts24::frozen();
        let config = make_config_production();
        let chain_id = w(7);
        let burn_contract = w(9);
        let anchor_state = w(11);
        let amount = 25_000u64;
        let dest_owner = w(13);
        let burn_id = w(17);
        let nf = expected_nf(&c, &chain_id, &burn_id);
        let pis = BurnPIs { remote_chain_id: chain_id, anchored_head: anchor_state, burn_contract, amount, dest_owner, nf, burn_id };
        let params = ChainParams { chain_id, envelope_version: ENVELOPE_VERSION_V1, burn_contract, anchor_state };
        let net = amount - crate::state_machine::F_FEE;
        let coin = crate::hash::bridge_released_coin_12(&c, net, &dest_owner, &nf);
        let effect = ReleaseEffect { amount, net_amount: net, dest_owner, nf, coin };
        (c, config, params, pis, effect)
    }

    #[test]
    fn valid_release_verifies_and_binds() {
        let (c, config, params, pis, effect) = setup();
        let proof = prove_burn(&c, &config, &pis);
        assert_eq!(
            verify_release(&c, &config, &proof, &pis, &params, &effect),
            Ok(())
        );
    }

    #[test]
    #[should_panic(expected = "height >= 2")]
    fn degenerate_single_row_burn_trace_is_rejected() {
        let (c, _config, _params, pis, _effect) = setup();
        let _ = build_trace(&c, &pis, 1);
    }

    #[test]
    fn oversize_degree_bits_rejected_before_alloc() {
        let (c, _prod_config, _params, pis, _effect) = setup();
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
    fn weak_config_rejected() {
        let (c, _prod, params, pis, effect) = setup();
        let weak = make_config();
        let (wlb, wnq, wpow) = weak.pcs().fri_params();
        assert!(
            wnq < crate::config::PROD_NUM_QUERIES,
            "dev num_queries {wnq} must be < the profile's {}", crate::config::PROD_NUM_QUERIES
        );
        let _ = (wlb, wpow);
        let proof = prove_burn(&c, &weak, &pis);
        assert_eq!(
            verify_release(&c, &weak, &proof, &pis, &params, &effect),
            Err(VerifyError::WeakConfig),
            "a dev-FRI config must not verify a release the profile requires PROD FRI for"
        );
    }

    #[test]
    fn unregistered_verifier_rejected() {
        let (c, config, mut params, pis, effect) = setup();
        let proof = prove_burn(&c, &config, &pis);
        params.envelope_version = ENVELOPE_VERSION_V1 + 1;
        assert_eq!(
            verify_release(&c, &config, &proof, &pis, &params, &effect),
            Err(VerifyError::UnknownVk)
        );
    }

    #[test]
    fn pi_unbound_amount_rejected() {
        let (c, config, params, pis, mut effect) = setup();
        let proof = prove_burn(&c, &config, &pis);
        effect.amount += 1;
        assert_eq!(
            verify_release(&c, &config, &proof, &pis, &params, &effect),
            Err(VerifyError::PiUnbound)
        );
    }

    #[test]
    fn pi_unbound_wrong_burn_contract_rejected() {
        let (c, config, mut params, pis, effect) = setup();
        let proof = prove_burn(&c, &config, &pis);
        params.burn_contract = w(123);
        assert_eq!(
            verify_release(&c, &config, &proof, &pis, &params, &effect),
            Err(VerifyError::PiUnbound)
        );
    }

    #[test]
    fn forged_nf_is_unprovable() {
        let (c, config, params, pis, effect) = setup();
        let proof = prove_burn(&c, &config, &pis);
        let mut forged = pis.clone();
        forged.nf = w(4242);
        assert_eq!(
            verify_release(&c, &config, &proof, &forged, &params, &effect),
            Err(VerifyError::BadProof)
        );
    }

    #[test]
    fn coin_mismatch_rejected() {
        let (c, config, params, pis, mut effect) = setup();
        let proof = prove_burn(&c, &config, &pis);
        effect.coin = w(555);
        assert_eq!(
            verify_release(&c, &config, &proof, &pis, &params, &effect),
            Err(VerifyError::CoinMismatch)
        );
    }

    #[test]
    fn stale_anchor_rejected() {
        let (c, config, params, _pis, effect) = setup();
        // spec: rule:bridgein
        let stale_pis = BurnPIs {
            remote_chain_id: params.chain_id,
            anchored_head: w(99),
            burn_contract: params.burn_contract,
            amount: effect.amount,
            dest_owner: effect.dest_owner,
            nf: effect.nf,
            burn_id: w(17),
        };
        let proof = prove_burn(&c, &config, &stale_pis);
        assert_eq!(
            verify_release(&c, &config, &proof, &stale_pis, &params, &effect),
            Err(VerifyError::StaleAnchor)
        );
    }


    use crate::bridge_register::{chain_id_12, param_words_of_12};

    fn funded_chain(c: &Consts24) -> (Registry, Nullifier, Word12, Word12, Word12) {
        let cid = chain_id_12(c, &param_words_of_12(&[0xA1, 0xA2]));
        let ag = ZERO12;
        let burn_contract = w(9);
        let mut registry = Registry::seeded();
        registry.register(&cid, &ag).unwrap();
        registry.credit(&cid, 300_000).unwrap();
        (registry, Nullifier::seeded(), cid, burn_contract, ag)
    }

    #[test]
    fn gate_verifies_then_applies() {
        let c = Consts24::frozen();
        let config = make_config_production();
        let (mut registry, mut nullifier, cid, burn_contract, ag) = funded_chain(&c);
        let bal_before = registry.balance(&cid);
        let (amount, dest) = (25_000u64, w(13));
        let burn_id = w(17);
        let nf = expected_nf(&c, &cid, &burn_id);
        let pis = BurnPIs { remote_chain_id: cid, anchored_head: ag, burn_contract, amount, dest_owner: dest, nf, burn_id };
        let proof = prove_burn(&c, &config, &pis);
        let ws = vec![ReleaseWitness { chain_id: cid, amount, dest_owner: dest, nf, pis, proof }];
        let params = |x: &Word12| if *x == cid { Some((ENVELOPE_VERSION_V1, burn_contract)) } else { None };
        assert_eq!(
            verify_and_apply_releases(&c, &config, &mut registry, &mut nullifier, &ws, params, H_APPLY),
            Ok(())
        );
        assert_eq!(registry.balance(&cid), bal_before - amount, "reserve debited by the attested amount");
    }

    #[test]
    fn gate_blocks_theft_and_applies_nothing() {
        let c = Consts24::frozen();
        let config = make_config_production();
        let (mut registry, mut nullifier, cid, burn_contract, ag) = funded_chain(&c);
        let bal_before = registry.balance(&cid);
        let null_root_before = nullifier.root(&c);
        let (attested, claimed, dest) = (25_000u64, 26_000u64, w(13));
        let burn_id = w(17);
        let nf = expected_nf(&c, &cid, &burn_id);
        let pis = BurnPIs { remote_chain_id: cid, anchored_head: ag, burn_contract, amount: attested, dest_owner: dest, nf, burn_id };
        let proof = prove_burn(&c, &config, &pis);
        let ws = vec![ReleaseWitness { chain_id: cid, amount: claimed, dest_owner: dest, nf, pis, proof }];
        let params = |x: &Word12| if *x == cid { Some((ENVELOPE_VERSION_V1, burn_contract)) } else { None };
        assert_eq!(
            verify_and_apply_releases(&c, &config, &mut registry, &mut nullifier, &ws, params, H_APPLY),
            Err(ReleaseGateError::Verify(VerifyError::PiUnbound))
        );
        assert_eq!(registry.balance(&cid), bal_before, "reserve UNCHANGED — theft blocked before apply");
        assert_eq!(nullifier.root(&c), null_root_before, "nullifier UNCHANGED");
    }

    #[test]
    fn gate_above_amax_rejects_clean_state_unchanged() {
        let c = Consts24::frozen();
        let config = make_config_production();
        let (mut registry, mut nullifier, cid, burn_contract, ag) = funded_chain(&c);
        let bal_before = registry.balance(&cid);
        let null_root_before = nullifier.root(&c);
        let dest = w(13);
        let burn_id = w(17);
        let nf = expected_nf(&c, &cid, &burn_id);
        let pis = BurnPIs { remote_chain_id: cid, anchored_head: ag, burn_contract, amount: 25_000, dest_owner: dest, nf, burn_id };
        let proof = prove_burn(&c, &config, &pis);
        let ws = vec![ReleaseWitness { chain_id: cid, amount: crate::hash::A_MAX + 1, dest_owner: dest, nf, pis, proof }];
        let params = |x: &Word12| if *x == cid { Some((ENVELOPE_VERSION_V1, burn_contract)) } else { None };
        assert_eq!(
            verify_and_apply_releases(&c, &config, &mut registry, &mut nullifier, &ws, params, H_APPLY),
            Err(ReleaseGateError::AboveMax)
        );
        assert_eq!(registry.balance(&cid), bal_before, "reserve UNCHANGED — oversized release rejected before apply");
        assert_eq!(nullifier.root(&c), null_root_before, "nullifier UNCHANGED");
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
    fn apply_bridge_in_mints_coin_into_s() {
        use crate::indexed_tree_w24::BlockStateTree;
        let c = Consts24::frozen();
        let config = make_config_production();
        let (mut registry, mut nullifier, cid, burn_contract, ag) = funded_chain(&c);
        let mut tree = BlockStateTree::new(c.clone(), 30);
        let r_before = tree.root();
        let (amount, dest) = (25_000u64, w(13));
        let burn_id = w(17);
        let nf = expected_nf(&c, &cid, &burn_id);
        let pis = BurnPIs { remote_chain_id: cid, anchored_head: ag, burn_contract, amount, dest_owner: dest, nf, burn_id };
        let proof = prove_burn(&c, &config, &pis);
        let ws = vec![ReleaseWitness { chain_id: cid, amount, dest_owner: dest, nf, pis, proof }];
        let params = |x: &Word12| if *x == cid { Some((ENVELOPE_VERSION_V1, burn_contract)) } else { None };
        let bal_before = registry.balance(&cid);
        assert_eq!(apply_bridge_in(&c, &config, &mut tree, &mut registry, &mut nullifier, &ws, params, H_APPLY), Ok(()));
        let net = amount - crate::state_machine::F_FEE;
        let coin = crate::hash::bridge_released_coin_12(&c, net, &dest, &nf);
        assert_ne!(tree.root(), r_before, "S root changed — the coin was minted into the UTXO set");
        assert_eq!(tree.index_of(&coin), 0, "the released coin is live in S");
        assert_eq!(registry.balance(&cid), bal_before - amount, "reserve debited by the gross amount");
    }

    #[test]
    fn gate_below_fee_rejected() {
        let c = Consts24::frozen();
        let config = make_config();
        let (mut registry, mut nullifier, cid, burn_contract, ag) = funded_chain(&c);
        let amount = crate::state_machine::FLOOR;
        let dest = w(13);
        let burn_id = w(17);
        let nf = expected_nf(&c, &cid, &burn_id);
        let pis = BurnPIs { remote_chain_id: cid, anchored_head: ag, burn_contract, amount, dest_owner: dest, nf, burn_id };
        let proof = prove_burn(&c, &config, &pis);
        let ws = vec![ReleaseWitness { chain_id: cid, amount, dest_owner: dest, nf, pis, proof }];
        let params = |x: &Word12| if *x == cid { Some((ENVELOPE_VERSION_V1, burn_contract)) } else { None };
        assert_eq!(
            verify_and_apply_releases(&c, &config, &mut registry, &mut nullifier, &ws, params, H_APPLY),
            Err(ReleaseGateError::BelowFee)
        );
    }

    #[test]
    fn reused_burn_id_recolludes_nf_and_strands_second_release_contained() {
        let c = Consts24::frozen();
        let config = make_config_production();
        let (mut registry, mut nullifier, cid, burn_contract, ag) = funded_chain(&c);
        let reused = w(17);
        let (amt_a, dest_a) = (25_000u64, w(13));
        let (amt_b, dest_b) = (30_000u64, w(14));
        let nf_a = expected_nf(&c, &cid, &reused);
        let nf_b = expected_nf(&c, &cid, &reused);
        assert_eq!(nf_a, nf_b, "reused burn_id ⇒ SAME nf even for different (amount,dest) — NOT enforced unique");

        let mk = |amount, dest, nf| {
            let pis = BurnPIs { remote_chain_id: cid, anchored_head: ag, burn_contract, amount, dest_owner: dest, nf, burn_id: reused };
            let proof = prove_burn(&c, &config, &pis);
            ReleaseWitness { chain_id: cid, amount, dest_owner: dest, nf, pis, proof }
        };
        let params = |x: &Word12| if *x == cid { Some((ENVELOPE_VERSION_V1, burn_contract)) } else { None };

        assert_eq!(verify_and_apply_releases(&c, &config, &mut registry, &mut nullifier, &vec![mk(amt_a, dest_a, nf_a)], params, H_APPLY), Ok(()));
        let bal_after_a = registry.balance(&cid);
        assert!(matches!(
            verify_and_apply_releases(&c, &config, &mut registry, &mut nullifier, &vec![mk(amt_b, dest_b, nf_b)], params, H_APPLY),
            Err(ReleaseGateError::Apply(_))
        ), "second burn sharing the reused burn_id must be rejected as a replay (uniqueness is the chain's job)");
        assert_eq!(registry.balance(&cid), bal_after_a, "reserve UNCHANGED on the stranded replay — contained");
    }

    // spec: rule:releaseheight
    #[test]
    fn ramp_noop_leaves_state_unchanged() {
        use crate::bridge_release::{apply_releases_12, Release12};
        use crate::indexed_tree_w24::BlockStateTree;
        let c = Consts24::frozen();
        let config = make_config_production();
        let agg_lag = crate::state_machine::AGG_LAG;

        for h in 1..=agg_lag {
            let (mut registry, mut nullifier, cid, _bc, _ag) = funded_chain(&c);
            let reg0 = registry.root(&c);
            let nul0 = nullifier.root(&c);
            let rel = [Release12 { chain_id: cid, amount: 25_000, nf: w(0x51) }];
            assert_eq!(apply_releases_12(&c, &mut registry, &mut nullifier, &rel, h), Ok(()), "ramp height {h}: NO-OP");
            assert_eq!(registry.root(&c), reg0, "ramp height {h}: registry root UNCHANGED");
            assert_eq!(nullifier.root(&c), nul0, "ramp height {h}: nullifier root UNCHANGED");
        }
        {
            let (mut registry, mut nullifier, cid, _bc, _ag) = funded_chain(&c);
            let reg0 = registry.root(&c);
            let nul0 = nullifier.root(&c);
            let rel = [Release12 { chain_id: cid, amount: 25_000, nf: w(0x51) }];
            assert_eq!(apply_releases_12(&c, &mut registry, &mut nullifier, &rel, agg_lag + 1), Ok(()));
            assert_ne!(registry.root(&c), reg0, "control height {}: registry root CHANGED", agg_lag + 1);
            assert_ne!(nullifier.root(&c), nul0, "control height {}: nullifier root CHANGED", agg_lag + 1);
        }

        {
            let (mut registry, mut nullifier, cid, burn_contract, ag) = funded_chain(&c);
            let mut tree = BlockStateTree::new(c.clone(), 30);
            let (s0, reg0, nul0) = (tree.root(), registry.root(&c), nullifier.root(&c));
            let (amount, dest) = (25_000u64, w(13));
            let burn_id = w(17);
            let nf = expected_nf(&c, &cid, &burn_id);
            let pis = BurnPIs { remote_chain_id: cid, anchored_head: ag, burn_contract, amount, dest_owner: dest, nf, burn_id };
            let proof = prove_burn(&c, &config, &pis);
            let ws = vec![ReleaseWitness { chain_id: cid, amount, dest_owner: dest, nf, pis, proof }];
            let params = |x: &Word12| if *x == cid { Some((ENVELOPE_VERSION_V1, burn_contract)) } else { None };
            assert_eq!(apply_bridge_in(&c, &config, &mut tree, &mut registry, &mut nullifier, &ws, params, agg_lag), Ok(()), "ramp bridge-in is a NO-OP");
            assert_eq!(tree.root(), s0, "ramp bridge-in: S root UNCHANGED (no coin minted)");
            assert_eq!(registry.root(&c), reg0, "ramp bridge-in: registry root UNCHANGED");
            assert_eq!(nullifier.root(&c), nul0, "ramp bridge-in: nullifier root UNCHANGED");
        }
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
