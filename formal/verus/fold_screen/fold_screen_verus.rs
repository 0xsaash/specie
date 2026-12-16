//! Verus verification of `prover/fold/specie-fold/src/screen.rs`:
//! the native accept gate for bridge-in release batches (`ReleaseScreenVerdict`,
//! `accept_batch_release_inner`, `accept_batch_release_self_cert`,
//! `accept_batch_release_stateless`).
//!
//! Proves under `verus --no-cheating`:
//!   1. `ReleaseScreenVerdict::code` <-> `from_code`: exact bijection between all 10 variants
//!      and `0u8..=9u8`, rejecting all `>= 10`, with `code == 0 <==> Foldable`.
//!   2. `check_release_amount` (in `state_machine.rs`): exact overflow-free partition into
//!      `AmountRange`, `AmountLimitExceeded`, `BelowFloor`, and `Ok((fee, net))` across all
//!      heights and `u64` gross amounts.
//!   3. `accept_batch_release_inner` (in `screen.rs`):
//!      - Panic-freedom across all inputs.
//!      - Fail-closed iff theorem: returns `Foldable` if and only if batch shape, per-item
//!        amount/floor/chain_id, registration pins, `cfg` envelope version + zero padding
//!        (`cfg[0] == 1`, `cfg[2..12] == 0`), `chain_id` hash binding, canonical proof decode,
//!        and batch-burn wrap verification ALL hold.
//!      - DoS-bound non-interference theorem: whenever any cheap check fails (including
//!        `BelowFloor`), the verdict is strictly independent of proof deserialization and
//!        cryptographic wrap verification (expensive crypto is never reached).
//!      - Reserved-verdict non-emission: `Unregistered` and `StateRejected` are never returned.
//!      - Exact error mapping for `WrapReleaseError` (`BadProofOrVk`, `AmountRange`,
//!        `AmountLimitExceeded`, and catch-all `PiUnbound`).
//!
//! Run via `formal/verus/fold_screen/verify.sh`, which mechanically pins constants and logic
//! against `prover/fold/specie-fold/src/screen.rs` and `prover/validity/src/{state_machine.rs,
//! bridge_verify.rs, tx_wire.rs, registry_w24.rs}` and kills 6 mutants.

use vstd::prelude::*;

verus! {

// Pinned consensus constants
pub const F_FEE: u64 = 2;
pub const FLOOR: u64 = 21_000;
pub const MAX_RELEASE_AMOUNT: u64 = 1_000_000_000;
pub const HALVING_INTERVAL: u64 = 210_000;
pub const SEC_FEE_BPS: [u64; 11] = [4, 4, 4, 4, 4, 4, 4, 12, 16, 18, 19];
pub const SEC_FEE_BPS_MAX: u64 = 20;
pub const MAX_BRIDGE_PROOFS: usize = 32;
pub const ENVELOPE_VERSION_V1: u32 = 1;

// Param-word indices (`tx_wire.rs::pw`)
pub const PW_BURN_CONTRACT: usize = 0;
pub const PW_ANCHOR_GENESIS: usize = 1;
pub const PW_RECOVERY_RULE: usize = 2;
pub const PW_RELEASE_VK_COMMIT: usize = 3;
pub const PW_CFG: usize = 4;
pub const PW_COUNT: usize = 5;

pub type Word12 = [u32; 12];

// =========================================================================
// 1. ReleaseScreenVerdict code <-> from_code bijection (in `screen.rs`)
// =========================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ReleaseScreenVerdict {
    Foldable,
    Malformed,
    Unregistered,
    ParamMismatch,
    ProofOrVkRejected,
    PiUnbound,
    AmountRange,
    BelowFloor,
    StateRejected,
    AmountLimitExceeded,
}

impl ReleaseScreenVerdict {
    pub open spec fn code_spec(self) -> u8 {
        match self {
            ReleaseScreenVerdict::Foldable => 0,
            ReleaseScreenVerdict::Malformed => 1,
            ReleaseScreenVerdict::Unregistered => 2,
            ReleaseScreenVerdict::ParamMismatch => 3,
            ReleaseScreenVerdict::ProofOrVkRejected => 4,
            ReleaseScreenVerdict::PiUnbound => 5,
            ReleaseScreenVerdict::AmountRange => 6,
            ReleaseScreenVerdict::BelowFloor => 7,
            ReleaseScreenVerdict::StateRejected => 8,
            ReleaseScreenVerdict::AmountLimitExceeded => 9,
        }
    }

    pub fn code(self) -> (c: u8)
        ensures
            c == self.code_spec(),
            c <= 9,
            (c == 0) <==> (self == ReleaseScreenVerdict::Foldable),
    {
        use ReleaseScreenVerdict::*;
        match self {
            Foldable => 0,
            Malformed => 1,
            Unregistered => 2,
            ParamMismatch => 3,
            ProofOrVkRejected => 4,
            PiUnbound => 5,
            AmountRange => 6,
            BelowFloor => 7,
            StateRejected => 8,
            AmountLimitExceeded => 9,
        }
    }

    pub fn from_code(x: u8) -> (res: Option<Self>)
        ensures
            match res {
                Some(v) => x <= 9 && v.code_spec() == x,
                None => x > 9,
            },
    {
        use ReleaseScreenVerdict::*;
        Some(match x {
            0 => Foldable,
            1 => Malformed,
            2 => Unregistered,
            3 => ParamMismatch,
            4 => ProofOrVkRejected,
            5 => PiUnbound,
            6 => AmountRange,
            7 => BelowFloor,
            8 => StateRejected,
            9 => AmountLimitExceeded,
            _ => return None,
        })
    }
}

pub proof fn lemma_verdict_code_bijection(v: ReleaseScreenVerdict, x: u8)
    ensures
        v.code_spec() <= 9,
        forall|v1: ReleaseScreenVerdict, v2: ReleaseScreenVerdict|
            v1.code_spec() == v2.code_spec() ==> v1 == v2,
{
}

// =========================================================================
// 2. Release fee & amount check (in `state_machine.rs`)
// =========================================================================

pub open spec fn sec_fee_bps_spec(height: u64) -> u64 {
    let k = height / HALVING_INTERVAL;
    if k < 7 {
        4
    } else if k == 7 {
        12
    } else if k == 8 {
        16
    } else if k == 9 {
        18
    } else if k == 10 {
        19
    } else {
        SEC_FEE_BPS_MAX
    }
}

pub open spec fn release_fee_spec(height: u64, gross: u64) -> u64 {
    let rate: int = 2 * (sec_fee_bps_spec(height) as int);
    let ad_valorem = ((gross as int) * rate / 10_000) as u64;
    if ad_valorem < F_FEE { F_FEE } else { ad_valorem }
}

pub fn sec_fee_bps(height: u64) -> (r: u64)
    requires
        height / HALVING_INTERVAL <= usize::MAX as u64,
    ensures
        r == sec_fee_bps_spec(height),
        4 <= r <= SEC_FEE_BPS_MAX,
{
    // The in-circuit derivation reads this rate too; keep one copy of the schedule.
    let k = (height / HALVING_INTERVAL) as usize;
    if k >= SEC_FEE_BPS.len() { SEC_FEE_BPS_MAX } else { SEC_FEE_BPS[k] }
}

pub fn release_fee_bps(height: u64) -> (r: u64)
    requires
        height / HALVING_INTERVAL <= usize::MAX as u64,
    ensures
        r as int == 2 * (sec_fee_bps_spec(height) as int),
        8 <= r <= 40,
{
    2 * sec_fee_bps(height)
}

#[verifier::nonlinear]
pub fn release_fee(height: u64, gross: u64) -> (fee: u64)
    requires
        height / HALVING_INTERVAL <= usize::MAX as u64,
    ensures
        fee == release_fee_spec(height, gross),
        fee >= F_FEE,
        gross <= MAX_RELEASE_AMOUNT ==> fee <= gross * 40 / 10_000 || fee == F_FEE,
{
    let ad_valorem = ((gross as u128) * (release_fee_bps(height) as u128) / 10_000u128) as u64;
    ad_valorem.max(F_FEE)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ReleaseAmountError {
    AmountRange,
    AmountLimitExceeded,
    BelowFloor,
}

pub open spec fn release_amount_ok(height: u64, gross: u64) -> bool {
    gross <= MAX_RELEASE_AMOUNT
        && gross >= release_fee_spec(height, gross)
        && gross - release_fee_spec(height, gross) >= FLOOR
}

pub open spec fn release_amount_below_floor(height: u64, gross: u64) -> bool {
    gross <= MAX_RELEASE_AMOUNT
        && (gross < release_fee_spec(height, gross)
            || gross - release_fee_spec(height, gross) < FLOOR)
}

pub fn check_release_amount(height: u64, gross: u64) -> (res: Result<(u64, u64), ReleaseAmountError>)
    requires
        height / HALVING_INTERVAL <= usize::MAX as u64,
    ensures
        match res {
            Ok((fee, net)) => {
                &&& release_amount_ok(height, gross)
                &&& fee == release_fee_spec(height, gross)
                &&& net == gross - fee
                &&& net >= FLOOR
                &&& fee >= F_FEE
            }
            Err(ReleaseAmountError::AmountRange) => gross > u32::MAX as u64,
            Err(ReleaseAmountError::AmountLimitExceeded) => {
                gross <= u32::MAX as u64 && gross > MAX_RELEASE_AMOUNT
            }
            Err(ReleaseAmountError::BelowFloor) => release_amount_below_floor(height, gross),
        },
{
    if gross > u32::MAX as u64 {
        return Err(ReleaseAmountError::AmountRange);
    }
    if gross > MAX_RELEASE_AMOUNT {
        return Err(ReleaseAmountError::AmountLimitExceeded);
    }
    let fee = release_fee(height, gross);
    let Some(net) = gross.checked_sub(fee) else {
        return Err(ReleaseAmountError::BelowFloor);
    };
    if net < FLOOR {
        return Err(ReleaseAmountError::BelowFloor);
    }
    Ok((fee, net))
}

// =========================================================================
// 3. Batch release accept gate (in `screen.rs`)
// =========================================================================

pub struct WireReleaseGross {
    pub chain_id: Word12,
    pub gross: u64,
    pub dest: Word12,
    pub nf: Word12,
    pub idx: u32,
}

pub struct WireBatchWitnessMeta {
    pub b_cnt: u32,
    pub param_words: [Word12; 5],
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WrapReleaseError {
    BadProofOrVk,
    AmountRange,
    AmountLimitExceeded,
    PiMismatch,
}

pub fn word_eq(a: &Word12, b: &Word12) -> (eq: bool)
    ensures
        eq <==> (*a == *b),
{
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            forall|j: int| 0 <= j < i ==> a[j] == b[j],
        decreases 12 - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    assert(*a =~= *b);
    true
}

pub open spec fn cfg_word_ok(cfg: Word12) -> bool {
    cfg[0] == ENVELOPE_VERSION_V1
        && forall|i: int| 2 <= i < 12 ==> cfg[i] == 0u32
}

pub fn check_cfg_word(cfg: &Word12) -> (ok: bool)
    ensures
        ok <==> cfg_word_ok(*cfg),
{
    if cfg[0] != ENVELOPE_VERSION_V1 {
        return false;
    }
    let mut i: usize = 2;
    while i < 12
        invariant
            2 <= i <= 12,
            cfg[0] == ENVELOPE_VERSION_V1,
            forall|j: int| 2 <= j < i ==> cfg[j] == 0u32,
        decreases 12 - i,
    {
        if cfg[i] != 0u32 {
            return false;
        }
        i = i + 1;
    }
    true
}

pub open spec fn batch_shape_ok(releases: Seq<WireReleaseGross>, b_cnt: u32) -> bool {
    1 <= releases.len() <= MAX_BRIDGE_PROOFS && (b_cnt as usize) == releases.len()
}

pub open spec fn all_amounts_in_cap_and_same_chain(releases: Seq<WireReleaseGross>) -> bool
    recommends releases.len() >= 1,
{
    forall|k: int| 0 <= k < releases.len() ==> {
        &&& releases[k].gross <= MAX_RELEASE_AMOUNT
        &&& releases[k].chain_id == releases[0].chain_id
    }
}

pub open spec fn all_amounts_above_floor(height: u64, releases: Seq<WireReleaseGross>) -> bool {
    forall|k: int| 0 <= k < releases.len() ==> release_amount_ok(height, releases[k].gross)
}

pub open spec fn reg_pins_ok(
    param_words: [Word12; 5],
    reg_pins: Option<(Word12, Word12)>,
) -> bool {
    match reg_pins {
        Some((reg_vk_commit, reg_burn_contract)) => {
            param_words[PW_RELEASE_VK_COMMIT as int] == reg_vk_commit
                && param_words[PW_BURN_CONTRACT as int] == reg_burn_contract
        }
        None => true,
    }
}

pub open spec fn cheap_checks_pass(
    height: u64,
    releases: Seq<WireReleaseGross>,
    witness: WireBatchWitnessMeta,
    reg_pins: Option<(Word12, Word12)>,
    chain_id_hash: Word12,
) -> bool {
    &&& batch_shape_ok(releases, witness.b_cnt)
    &&& all_amounts_in_cap_and_same_chain(releases)
    &&& reg_pins_ok(witness.param_words, reg_pins)
    &&& cfg_word_ok(witness.param_words[PW_CFG as int])
    &&& chain_id_hash == releases[0].chain_id
    &&& all_amounts_above_floor(height, releases)
}

/// Verified mirror of `accept_batch_release_inner` in `screen.rs`.
/// Returns `(verdict, crypto_reached)` where `crypto_reached` is `true` iff control passed
/// all cheap checks (including `BelowFloor`) and reached proof deserialization / wrap verification.
pub fn accept_batch_release_inner(
    height: u64,
    releases: &[WireReleaseGross],
    witness: &WireBatchWitnessMeta,
    reg_pins: Option<(&Word12, &Word12)>,
    chain_id_hash: &Word12,
    proof_deserialized: bool,
    wrap_result: Result<(), WrapReleaseError>,
) -> (out: (ReleaseScreenVerdict, bool))
    requires
        height / HALVING_INTERVAL <= usize::MAX as u64,
    ensures
        ({
            let (v, crypto_reached) = out;
            let pins_spec = match reg_pins {
                Some((vk, burn)) => Some((*vk, *burn)),
                None => None,
            };
            let cheap_ok = cheap_checks_pass(height, releases@, *witness, pins_spec, *chain_id_hash);
            // 1. DoS-bound: proof deserialization & wrap verification are reached iff all cheap
            // checks pass.
            &&& (crypto_reached <==> cheap_ok)
            // 2. Fail-closed iff theorem: Foldable iff cheap checks, canonical proof decode, and
            // wrap verify all pass.
            &&& ((v == ReleaseScreenVerdict::Foldable)
                <==> (cheap_ok && proof_deserialized && wrap_result is Ok))
            // 3. Reserved verdicts are never emitted here.
            &&& v != ReleaseScreenVerdict::Unregistered
            &&& v != ReleaseScreenVerdict::StateRejected
            // 4. Exact verdict mapping once crypto is reached.
            &&& (cheap_ok ==> (
                if !proof_deserialized {
                    v == ReleaseScreenVerdict::Malformed
                } else {
                    match wrap_result {
                        Ok(()) => v == ReleaseScreenVerdict::Foldable,
                        Err(WrapReleaseError::BadProofOrVk) => v == ReleaseScreenVerdict::ProofOrVkRejected,
                        Err(WrapReleaseError::AmountRange) => v == ReleaseScreenVerdict::AmountRange,
                        Err(WrapReleaseError::AmountLimitExceeded) => v == ReleaseScreenVerdict::AmountLimitExceeded,
                        Err(WrapReleaseError::PiMismatch) => v == ReleaseScreenVerdict::PiUnbound,
                    }
                }
            ))
            // 5. Exact BelowFloor verdict when all higher-precedence cheap checks pass.
            &&& (batch_shape_ok(releases@, witness.b_cnt)
                && all_amounts_in_cap_and_same_chain(releases@)
                && reg_pins_ok(witness.param_words, pins_spec)
                && cfg_word_ok(witness.param_words[PW_CFG as int])
                && *chain_id_hash == releases[0].chain_id
                && !all_amounts_above_floor(height, releases@)
                ==> (v == ReleaseScreenVerdict::BelowFloor && !crypto_reached))
        }),
{
    if releases.len() == 0
        || releases.len() > MAX_BRIDGE_PROOFS
        || (witness.b_cnt as usize) != releases.len()
    {
        return (ReleaseScreenVerdict::Malformed, false);
    }

    let chain_id: Word12 = releases[0].chain_id;
    let mut below_floor: bool = false;
    let mut k: usize = 0;
    while k < releases.len()
        invariant
            height / HALVING_INTERVAL <= usize::MAX as u64,
            0 <= k <= releases.len(),
            batch_shape_ok(releases@, witness.b_cnt),
            chain_id == releases[0].chain_id,
            forall|j: int| 0 <= j < k ==> {
                &&& releases[j].gross <= MAX_RELEASE_AMOUNT
                &&& releases[j].chain_id == releases[0].chain_id
            },
            below_floor <==> exists|j: int| 0 <= j < k && !release_amount_ok(height, releases[j].gross),
        decreases releases.len() - k,
    {
        let r = &releases[k];
        match check_release_amount(height, r.gross) {
            Ok(_) => {}
            Err(ReleaseAmountError::AmountRange) => {
                assert(0 <= k < releases.len() && releases[k as int].gross > MAX_RELEASE_AMOUNT);
                return (ReleaseScreenVerdict::AmountRange, false);
            }
            Err(ReleaseAmountError::AmountLimitExceeded) => {
                assert(0 <= k < releases.len() && releases[k as int].gross > MAX_RELEASE_AMOUNT);
                return (ReleaseScreenVerdict::AmountLimitExceeded, false);
            }
            Err(ReleaseAmountError::BelowFloor) => {
                below_floor = true;
            }
        }
        if !word_eq(&r.chain_id, &chain_id) {
            assert(0 <= k < releases.len() && releases[k as int].chain_id != releases[0].chain_id);
            return (ReleaseScreenVerdict::ParamMismatch, false);
        }
        proof {
            if below_floor {
                if !release_amount_ok(height, r.gross) {
                    assert(0 <= k < k + 1 && !release_amount_ok(height, releases[k as int].gross));
                }
            }
        }
        k = k + 1;
    }

    match reg_pins {
        Some((reg_vk_commit, reg_burn_contract)) => {
            if !word_eq(&witness.param_words[PW_RELEASE_VK_COMMIT], reg_vk_commit)
                || !word_eq(&witness.param_words[PW_BURN_CONTRACT], reg_burn_contract)
            {
                return (ReleaseScreenVerdict::ParamMismatch, false);
            }
        }
        None => {}
    }

    let cfg = &witness.param_words[PW_CFG];
    let cfg_ok = check_cfg_word(cfg);
    if !cfg_ok || !word_eq(chain_id_hash, &chain_id) {
        return (ReleaseScreenVerdict::ParamMismatch, false);
    }

    if below_floor {
        return (ReleaseScreenVerdict::BelowFloor, false);
    }

    proof {
        assert forall|j: int| 0 <= j < releases.len() implies release_amount_ok(height, releases[j].gross) by {
            if !release_amount_ok(height, releases[j].gross) {
                assert(below_floor);
            }
        };
    }

    if !proof_deserialized {
        return (ReleaseScreenVerdict::Malformed, true);
    }

    match wrap_result {
        Ok(()) => (ReleaseScreenVerdict::Foldable, true),
        Err(WrapReleaseError::BadProofOrVk) => (ReleaseScreenVerdict::ProofOrVkRejected, true),
        Err(WrapReleaseError::AmountRange) => (ReleaseScreenVerdict::AmountRange, true),
        Err(WrapReleaseError::AmountLimitExceeded) => (ReleaseScreenVerdict::AmountLimitExceeded, true),
        Err(WrapReleaseError::PiMismatch) => (ReleaseScreenVerdict::PiUnbound, true),
    }
}

pub fn accept_batch_release_self_cert(
    height: u64,
    releases: &[WireReleaseGross],
    witness: &WireBatchWitnessMeta,
    chain_id_hash: &Word12,
    proof_deserialized: bool,
    wrap_result: Result<(), WrapReleaseError>,
) -> (v: ReleaseScreenVerdict)
    requires
        height / HALVING_INTERVAL <= usize::MAX as u64,
    ensures
        (v == ReleaseScreenVerdict::Foldable)
            <==> (cheap_checks_pass(height, releases@, *witness, None, *chain_id_hash)
                && proof_deserialized
                && wrap_result is Ok),
        v != ReleaseScreenVerdict::Unregistered,
        v != ReleaseScreenVerdict::StateRejected,
{
    accept_batch_release_inner(height, releases, witness, None, chain_id_hash, proof_deserialized, wrap_result).0
}

pub fn accept_batch_release_stateless(
    height: u64,
    releases: &[WireReleaseGross],
    witness: &WireBatchWitnessMeta,
    reg_vk_commit: &Word12,
    reg_burn_contract: &Word12,
    chain_id_hash: &Word12,
    proof_deserialized: bool,
    wrap_result: Result<(), WrapReleaseError>,
) -> (v: ReleaseScreenVerdict)
    requires
        height / HALVING_INTERVAL <= usize::MAX as u64,
    ensures
        (v == ReleaseScreenVerdict::Foldable)
            <==> (cheap_checks_pass(
                height,
                releases@,
                *witness,
                Some((*reg_vk_commit, *reg_burn_contract)),
                *chain_id_hash,
            )
                && proof_deserialized
                && wrap_result is Ok),
        v != ReleaseScreenVerdict::Unregistered,
        v != ReleaseScreenVerdict::StateRejected,
{
    accept_batch_release_inner(
        height,
        releases,
        witness,
        Some((reg_vk_commit, reg_burn_contract)),
        chain_id_hash,
        proof_deserialized,
        wrap_result,
    ).0
}

} // verus!

fn main() {}
