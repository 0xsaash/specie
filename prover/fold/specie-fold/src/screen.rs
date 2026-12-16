//! Native accept gate for bridge-in release batches: does this batch proof, checked against the
//! chain's registration record, authorize these release records. It is the accept decision, not an
//! advisory screen: the fold calls the self-certifying entry before proving every batch and refuses
//! a non-`Foldable` one, and the node calls the stateless entry through the C ABI as its tip check.
//! `BridgeBlock24Air` enforces the same binding in circuit; `tests/release_native_fold_parity.rs`
//! checks that the two agree. Live-state rejects (nullifier freshness, unregistered or inactive
//! chain, reserve underflow) stay with the caller. Release amounts, caps, fee and dust floor come
//! from `state_machine::check_release_amount`, so the rule has one home. `accept_release_stateless`
//! is the single-release gate over the one-to-one burn wrap; it serves only the tests that export
//! the Lean accept vectors and pin that wrap's preprocessed table, and must not gain callers.

use crate::config::{D, NHO};
use crate::vk::{deserialize_wrap_proof, verify_against_witnessed_wrap, verify_and_apply_wrap_release, verify_supplied_wrap, WrapRelease, WrapReleaseError};
use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use plonky2::plonk::circuit_data::CommonCircuitData;
use specie_prover::bridge_register::chain_id_12;
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::nullifier_w24::Nullifier;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::registry_w24::Registry;
use specie_prover::state_machine::F_FEE;
use specie_prover::tx_wire::{WireRelease, WireReleaseWitness};

/// Why a release would not fold, at the granularity the native gate can distinguish.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReleaseScreenVerdict {
    /// All checks pass: the accept decision the fold and the node both reach.
    Foldable,
    /// The batch shape is wrong or the proof bytes fail the bounded canonical parse.
    Malformed,
    /// No registration record for the chain id; reserved for callers, never returned here.
    Unregistered,
    /// The parameter words disagree with the chain id or the registered parameters.
    ParamMismatch,
    /// The proof failed to verify, or the supplied VK does not match the registered commitment.
    ProofOrVkRejected,
    /// A burn public input differs from the claimed effect or a registered parameter.
    PiUnbound,
    /// The gross is at least 2^32, outside the two 16-bit limbs of the amount word.
    AmountRange,
    /// The net after the release fee would fall below the dust floor.
    BelowFloor,
    /// Reserve debit or nullifier insert would reject; reserved for the apply path.
    StateRejected,
    /// A representable gross above the per-release cap `MAX_RELEASE_AMOUNT`.
    AmountLimitExceeded,
}

impl ReleaseScreenVerdict {
    /// Stable wire code for the daemon's screen response; 0 is `Foldable`, any other means exclude.
    pub fn code(self) -> u8 {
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

    /// Inverse of `code`, for a client decoding a screen response.
    pub fn from_code(x: u8) -> Option<Self> {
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

#[allow(clippy::too_many_arguments)]
fn accept_batch_release_inner(
    c: &Consts24,
    canonical_common: &CommonCircuitData<KoalaBear, D, NHO>,
    network: specie_prover::signing_domain::Network,
    height: u64,
    releases: &[specie_prover::tx_wire::WireReleaseGross],
    witness: &specie_prover::tx_wire::WireBatchWitness,
    reg_pins: Option<(&Word12, &Word12)>,
    reg_anchor: &Word12,
) -> ReleaseScreenVerdict {
    use ReleaseScreenVerdict::*;
    use specie_prover::bridge_verify::BurnItem;
    use specie_prover::state_machine::{check_release_amount, ReleaseAmountError};

    if releases.is_empty()
        || releases.len() > specie_prover::registry_w24::MAX_BRIDGE_PROOFS as usize
        || witness.b_cnt as usize != releases.len()
    {
        return Malformed;
    }

    let chain_id = releases[0].chain_id;
    let mut below_floor = false;
    for r in releases {
        match check_release_amount(height, r.gross) {
            Ok(_) => {}
            Err(ReleaseAmountError::AmountRange) => return AmountRange,
            Err(ReleaseAmountError::AmountLimitExceeded) => return AmountLimitExceeded,
            Err(ReleaseAmountError::BelowFloor) => below_floor = true,
        }
        if r.chain_id != chain_id {
            return ParamMismatch;
        }
    }

    if let Some((reg_vk_commit, reg_burn_contract)) = reg_pins {
        if witness.param_words[specie_prover::tx_wire::pw::RELEASE_VK_COMMIT] != *reg_vk_commit
            || witness.param_words[specie_prover::tx_wire::pw::BURN_CONTRACT] != *reg_burn_contract
        {
            return ParamMismatch;
        }
    }

    let cfg = witness.param_words[specie_prover::tx_wire::pw::CFG];
    let cfg_ok = cfg[0] == KoalaBear::from_canonical_u32(specie_prover::bridge_verify::ENVELOPE_VERSION_V1)
        && cfg[2..].iter().all(|&x| x == KoalaBear::from_canonical_u32(0));
    if !cfg_ok || chain_id_12(c, &witness.param_words) != chain_id {
        return ParamMismatch;
    }

    // All cheap checks, including this floor verdict, run before the recursive proof is
    // deserialized or verified, which bounds the work a hostile batch can cause.
    if below_floor {
        return BelowFloor;
    }

    let proof = match deserialize_wrap_proof(&witness.proof_bytes, canonical_common) {
        Some(p) => p,
        None => return Malformed,
    };

    let items: Vec<BurnItem> = releases
        .iter()
        .map(|r| BurnItem { gross_amount: r.gross, dest_owner: r.dest, nf: r.nf })
        .collect();
    match crate::vk::verify_batch_burn_wrap(
        c,
        canonical_common,
        &witness.param_words[specie_prover::tx_wire::pw::RELEASE_VK_COMMIT],
        &witness.param_words[specie_prover::tx_wire::pw::BURN_CONTRACT],
        reg_anchor,
        &chain_id,
        &items,
        network.domain_limbs(height),
        &witness.vk_bytes,
        &proof,
    ) {
        Ok(()) => {}
        Err(WrapReleaseError::BadProofOrVk) => return ProofOrVkRejected,
        Err(WrapReleaseError::AmountRange) => return AmountRange,
        Err(WrapReleaseError::AmountLimitExceeded) => return AmountLimitExceeded,
        Err(_) => return PiUnbound,
    }

    Foldable
}

/// Accept gate for fold callers, which read the chain id and anchor from their own registry.
pub fn accept_batch_release_self_cert(
    c: &Consts24,
    canonical_common: &CommonCircuitData<KoalaBear, D, NHO>,
    network: specie_prover::signing_domain::Network,
    height: u64,
    releases: &[specie_prover::tx_wire::WireReleaseGross],
    witness: &specie_prover::tx_wire::WireBatchWitness,
    reg_anchor: &Word12,
) -> ReleaseScreenVerdict {
    accept_batch_release_inner(c, canonical_common, network, height, releases, witness, None, reg_anchor)
}

/// Accept gate for callers holding the full registration record, also checking its pins.
#[allow(clippy::too_many_arguments)]
pub fn accept_batch_release_stateless(
    c: &Consts24,
    canonical_common: &CommonCircuitData<KoalaBear, D, NHO>,
    network: specie_prover::signing_domain::Network,
    height: u64,
    releases: &[specie_prover::tx_wire::WireReleaseGross],
    witness: &specie_prover::tx_wire::WireBatchWitness,
    reg_vk_commit: &Word12,
    reg_burn_contract: &Word12,
    reg_anchor: &Word12,
) -> ReleaseScreenVerdict {
    accept_batch_release_inner(
        c,
        canonical_common,
        network,
        height,
        releases,
        witness,
        Some((reg_vk_commit, reg_burn_contract)),
        reg_anchor,
    )
}


/// Single-release accept gate over the one-to-one burn wrap, used only by Lean KAT export tests.
#[allow(clippy::too_many_arguments)]
pub fn accept_release_stateless(
    c: &Consts24,
    canonical_common: &CommonCircuitData<KoalaBear, D, NHO>,
    release: &WireRelease,
    witness: &WireReleaseWitness,
    reg_vk_commit: &Word12,
    reg_burn_contract: &Word12,
    reg_anchor: &Word12,
) -> ReleaseScreenVerdict {
    use ReleaseScreenVerdict::*;
    use p3_field::PrimeField32;
    use specie_prover::bridge_verify::{NUM_PIS, PI_AMOUNT, PI_ANCHOR, PI_BURN, PI_CHAIN, PI_DEST, PI_NF};

    let amount = match release.net.checked_add(F_FEE) {
        Some(a) if a <= u32::MAX as u64 => a,
        _ => return AmountRange,
    };
    // The gross is capped, not the net: capping the net would admit a gross of the cap plus
    // the fee. The circuit enforces the same bound, so an over-cap release is also unprovable.
    if amount > specie_prover::state_machine::MAX_RELEASE_AMOUNT {
        return AmountLimitExceeded;
    }

    if chain_id_12(c, &witness.param_words) != release.chain_id
        || witness.param_words[specie_prover::tx_wire::pw::RELEASE_VK_COMMIT] != *reg_vk_commit
        || witness.param_words[specie_prover::tx_wire::pw::BURN_CONTRACT] != *reg_burn_contract
        || witness.param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS] != *reg_anchor
    {
        return ParamMismatch;
    }

    let proof = match deserialize_wrap_proof(&witness.proof_bytes, canonical_common) {
        Some(p) => p,
        None => return Malformed,
    };

    if !verify_supplied_wrap(&witness.vk_bytes, &proof, reg_vk_commit, canonical_common) {
        return ProofOrVkRejected;
    }

    let pis = &proof.public_inputs;
    if pis.len() < NUM_PIS {
        return PiUnbound;
    }
    let want_amount = specie_prover::hash::amount_word_12(amount);
    let eq = |off: usize, want: &Word12| (0..12).all(|i| pis[off + i].as_canonical_u32() == want[i].as_canonical_u32());
    // The wrap's preprocessed-table commitment must equal the designated value; otherwise one
    // release statement would have many authenticated public-input vectors.
    let d_release = crate::pipeline::release_preproc_commitment();
    let suffix_ok = pis.len() >= NUM_PIS + d_release.len()
        && d_release.iter().enumerate().all(|(k, &limb)| pis[NUM_PIS + k].as_canonical_u32() == limb.as_canonical_u32());
    if !(suffix_ok
        && eq(PI_AMOUNT, &want_amount)
        && eq(PI_DEST, &release.dest)
        && eq(PI_NF, &release.nf)
        && eq(PI_CHAIN, &release.chain_id)
        && eq(PI_ANCHOR, reg_anchor)
        && eq(PI_BURN, reg_burn_contract))
    {
        return PiUnbound;
    }

    if amount < F_FEE + specie_prover::state_machine::FLOOR {
        return BelowFloor;
    }

    Foldable
}
