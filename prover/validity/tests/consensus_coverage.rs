//! Consensus coverage gate: maps every reject reason of the C++ consensus authority to the place
//! a proof-trusting verifier can rely on for it.
//!
//! A light client or the recursive IVC never re-runs the C++ `validate`, so each rule must be enforced
//! by an in-circuit AIR constraint, an enumerated node obligation, the op-sequence audit, or Poseidon2
//! resistance. A reason covered by none of these is a silent prover/consensus divergence.
//! `reject_locus` and `block_reject_locus` are exhaustive matches, so a new `RejectReason` or
//! `BlockReject` variant without a locus does not compile. Every in-circuit reject must also name its
//! evidence (constraint, negative test, seam), and the pinned gap and discharge sets must match the
//! formal coverage record.

#![recursion_limit = "256"]
use specie_prover::state_machine::{BlockReject, RejectReason};

/// Where a consensus rule is enforced for a proof-trusting verifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Locus {
    InCircuit,
    Obligation(&'static str),
    OpSequenceVk,
    Poseidon2,
    Gap(&'static str),
    Retired,
    NotARule,
}

/// Exhaustive coverage map from per-tx reject reasons to their enforcement locus.
fn reject_locus(r: &RejectReason) -> Locus {
    use RejectReason::*;
    match r {
        None => Locus::NotARule,
        MalformedNoInputs | MalformedNoOutputs => Locus::OpSequenceVk,
        TooManyInputs | TooManyOutputs => Locus::InCircuit,
        BridgeLockInvalidOutputs => Locus::OpSequenceVk,
        BridgeRegisterInvalidOutputs => Locus::OpSequenceVk,
        MalformedDuplicateInput | DoubleSpendInBatch => Locus::InCircuit,
        ChainedSpendNotAllowed => Locus::InCircuit,
        UnknownInput => Locus::InCircuit,
        BadConservation => Locus::InCircuit,
        BadSignature => Locus::InCircuit,
        FeeBelowMinimum => Locus::InCircuit,
        AmountOverflow => Locus::InCircuit,
        BelowFloor => Locus::InCircuit,
        BridgeLockAmountOutOfRange => Locus::InCircuit,
        BridgeLockUnregisteredChain => Locus::InCircuit,
        CommitmentIsEmpty => Locus::Poseidon2,
        BridgeLockReserveMismatch => Locus::InCircuit,
        UnsupportedTxVersion => Locus::OpSequenceVk,
        ExpiredTx => Locus::InCircuit,
        FeeCeilingExceeded => Locus::InCircuit,
        DuplicateNewCommitment => Locus::Retired,
        BridgeLockChainIdMismatch | BridgeLockFieldsInV1 | BridgeLockMalformedCommitment => Locus::Retired,
        IndexOutOfRange | InputSlotMismatch | InputSlotConsumed | OutputSlotOccupied => Locus::InCircuit,
    }
}

/// Exhaustive coverage map from block-level reject reasons to their enforcement locus.
fn block_reject_locus(b: &BlockReject) -> Locus {
    use BlockReject::*;
    match b {
        None => Locus::NotARule,
        TxInvalid(_) => Locus::NotARule,
        CoinbaseWrongEmission => Locus::InCircuit,
        InputReusedInBlock => Locus::InCircuit,
        CoinbaseDuplicateCommitment => Locus::Retired,
        CoinbaseBadSalt => Locus::InCircuit,
        CoinbaseBelowFloor => Locus::Retired,
        BaseFeeWrong => Locus::InCircuit,
        ReleaseBeforeAggLag => Locus::Retired, // spec: rule:releaseheight
        ReleaseAtRampHeight => Locus::InCircuit,
        MaturedCountMismatch => Locus::InCircuit,
        ExecRootMismatch => Locus::InCircuit,
        BodyMalformed => Locus::OpSequenceVk,
        // spec: rule:bridgeposition
        BridgeTxNotLast => Locus::InCircuit,
    }
}


/// The three legs of in-circuit evidence: constraint, negative test, and seam.
#[derive(Debug, Clone, Copy)]
struct Evidence {
    constraint: &'static str,
    negative: &'static str,
    seam: &'static str,
}

impl Evidence {
    const NONE: Evidence = Evidence { constraint: "", negative: "", seam: "" };
    fn legs(&self) -> usize {
        [self.constraint, self.negative, self.seam]
            .iter()
            .filter(|s| !s.is_empty())
            .count()
    }
    fn is_empty(&self) -> bool {
        self.legs() == 0
    }
    fn is_full(&self) -> bool {
        self.legs() == 3
    }
}

/// Exhaustive evidence table for per-tx rejects; in-circuit rows must not be empty.
fn reject_evidence(r: &RejectReason) -> Evidence {
    use RejectReason::*;
    match r {
        MalformedDuplicateInput | DoubleSpendInBatch => Evidence {
            constraint: "block_tx24 carried-root CONTINUITY: smlast·(next.CR − new_root) at every segment boundary (the trace derives each segment's CR from its witness, so a replayed witness re-derives a root with the coin still present ≠ the previous exit root)",
            negative: "mutation_batch_soundness::double_spend_forged_witness_rejected_mutation_proven (FORGED replayed witness via build_from_witnesses; check_constraints; mutation-proven: neutralising the continuity weld ACCEPTS, the fixed-R / in-segment welds do not discriminate) + double_spend_build_aborts_witness_gen (honest generator refuses)",
            seam: "Specie.Block.DoubleSpendSeam.threaded_no_double_spend (vacuity fixed_root_admits_double_spend)",
        },
        ChainedSpendNotAllowed => Evidence {
            constraint: "block_tx24 CR threading forbids consuming a same-block-created commitment",
            negative: "mutation_batch_soundness::chained_spend_rejected_mutation_proven (check_constraints; mutation-proven)",
            seam: "Specie.Block.DoubleSpendSeam.rprev_membership_forbids_chained_spend — the R_prev membership discharged from the gates by Extracted.Chained.extracted_chained_bind (reproduced root == R_prev); modulo Merkle soundness (perm rounds, standing premise) (vacuity threaded_root_admits_chained_spend)",
        },
        UnknownInput => Evidence {
            constraint: "block_tx24 carried-root continuity smlast·(next.CR − new_root) AND the fixed-R weld smlast·(sdel+sins+smat)·(RPNODE_exit − R_prev) — two independent welds",
            negative: "mutation_batch_soundness::unknown_input_forged_witness_rejected_mutation_proven (FORGED membership witness: a non-member leaf on a member's slot/paths; check_constraints; mutation-proven: EITHER weld alone still rejects, BOTH neutralised ACCEPTS) + unknown_input_build_aborts_witness_gen (honest generator refuses)",
            seam: "Specie.Block.DoubleSpendSeam.allInRprev_forbids_unknown",
        },
        BadConservation => Evidence {
            constraint: "block_tx24 surplus identity IAMT-OSUM-a_lock-reg_fee-FEE == q·2^16 (stxe-gated), co-enforced with base-fee division FEE-derivation",
            negative: "mutation_batch_soundness::bad_conservation_surplus_identity_mutation_proven (trace-corruption; check_constraints; mutation-proven)",
            seam: "Specie.Block.ConservationSeam.provable_conservation_seam + no_inflation — borrow via Extracted.Cons.extracted_conservation_lo/hi, hFee (fee-derivation) via Extracted.FeeDeriv.fee_derived_protocol (vacuity conservation_seam_vacuity)",
        },
        BadSignature => Evidence {
            constraint: "block_wots24 root-set → owner_digest weld bind·(cond − owner_pi) (composed sigs-native AIR)",
            negative: "mutation_batch_sig_soundness::bad_signature_rejected_mutation_proven (check_constraints; mutation-proven)",
            seam: "Specie.Machines.SigSeam.provable_sig_seam — owner-root binding discharged from the COMPOSED block_wots24 gates by Extracted.Sig.extracted_owner_bind (reproduced XMSS root-set == owner_digest); modulo the WOTS/XMSS Poseidon2 fold (standing premise) (vacuity free_message_admits_replay)",
        },
        BridgeLockChainIdMismatch => Evidence::NONE,
        FeeBelowMinimum => Evidence {
            constraint: "block_tx24 surplus identity (surplus == FEE) + base-fee division FEE-derivation (FEE == ⌊baseFee·vsize⌋, baseFee ≥ F_FEE) — surplus < basis is unprovable",
            negative: "mutation_batch_soundness::bad_conservation_surplus_identity_mutation_proven (check_constraints; mutation-proven; shared surplus-identity weld)",
            seam: "Specie.Block.ConservationSeam.provable_conservation_seam + no_inflation — borrow via Extracted.Cons.extracted_conservation_lo/hi, hFee (fee-derivation) via Extracted.FeeDeriv.fee_derived_protocol (vacuity conservation_seam_vacuity)",
        },
        AmountOverflow => Evidence {
            constraint: "block_tx24 g_amt·(INO[i]-ar) amount-canonicity weld (16-bit range-bit reconstruction)",
            negative: "mutation_batch_soundness::amount_overflow_canonicity_mutation_proven (trace-corruption; check_constraints; mutation-proven)",
            seam: "Specie.Block.CanonSeam.provable_amount_seam — discharged from the gates by Extracted.Amount.extracted_amount_canonical (both limbs < 2^16) (vacuity uncanonical_limb_overflows)",
        },
        BelowFloor => Evidence {
            constraint: "block_tx24 SFLR: FLOOR compare on >=2-out tx outputs ",
            negative: "mutation_batch_soundness::below_floor_rejected_mutation_proven (check_constraints; mutation-proven)",
            seam: "Specie.Block.FloorSeam.floor_compare_faithful (vacuity floor_without_cb2_admits_subfloor)",
        },
        BridgeLockAmountOutOfRange => Evidence {
            constraint: "block_tx24 g_lock=slock·sc0: a_lock >= F_FEE+FLOOR compare on its OWN LKB2 borrow — split it off the SFLR g_floor·cb2 gate",
            negative: "mutation_batch_soundness::bridge_lock_amount_below_floor_rejected_mutation_proven (check_constraints; mutation-proven)",
            seam: "Specie.Block.FloorSeam.floor_compare_faithful (vacuity floor_without_cb2_admits_subfloor)",
        },
        BridgeLockUnregisteredChain => Evidence {
            constraint: "registry_transition24 last-row weld ONODE_exit == old_root (the lock aggregate's per-op leaf fold; old_root welded to the chain's registryRoot in the fold) — a leaf for an unregistered chain on any path folds to a root ≠ the real registry root",
            negative: "forged_registry_membership::bridge_lock_unregistered_chain_forged_membership_rejected_mutation_proven (FORGED leaf on a registered chain's path vs the real root; check_constraints; mutation-proven: neutralising the old_root weld ACCEPTS) + mutation_batch_bridge_soundness::bridge_lock_unregistered_chain_unbuildable_witness_gen (honest producer refuses)",
            seam: "DoubleSpendSeam-style membership (allInRprev analog: membership reduces to the registry path's Poseidon2 collision resistance)",
        },
        ExpiredTx => Evidence {
            constraint: "block_tx24 ECB2==0 <=> expiry>=H weld + determinacy discharge (SLO_SEG sole W0F)",
            negative: "mutation_batch_soundness::expired_tx_rejected_mutation_proven (check_constraints; mutation-proven)",
            seam: "Specie.Block.ExpirySeam.expiry_compare_faithful (borrow) — discharged from the gates by Extracted.Expiry.extracted_expiry_lo/hi + extracted_expiry_ecb2_zero (vacuity free_gate_admits_expired)",
        },
        FeeCeilingExceeded => Evidence {
            constraint: "block_tx24 FCB2==0 <=> FMAX>=FEE weld + determinacy discharge ",
            negative: "mutation_batch_soundness::fee_ceiling_exceeded_rejected_mutation_proven (check_constraints; mutation-proven)",
            seam: "Specie.Block.ExpirySeam.fee_ceiling_faithful",
        },
        None => Evidence::NONE,
        MalformedNoInputs | MalformedNoOutputs => Evidence::NONE,
        TooManyInputs => Evidence {
            constraint: "block_tx24 input-cap cap: stxe·(NIN + ninc − 32) == 0, ninc = recon(NINCAP,6) ≥ 0 ⇒ NIN ≤ 32",
            negative: "mutation_batch_soundness::too_many_inputs_cap_mutation_proven (trace-corruption; check_constraints; mutation-proven)",
            seam: "TxCap.nin_cap_faithful — discharged from the gates by Extracted.Cap.extracted_caps (vacuity free_cap_admits_overcount)",
        },
        TooManyOutputs => Evidence {
            constraint: "block_tx24 input-cap cap: stxe·(NOUT + noutc − 32) == 0, noutc = recon(NOUTCAP,6) ≥ 0 ⇒ NOUT ≤ 32",
            negative: "mutation_batch_soundness::too_many_outputs_cap_mutation_proven (trace-corruption; check_constraints; mutation-proven)",
            seam: "TxCap.nout_cap_faithful — discharged from the gates by Extracted.Cap.extracted_caps (vacuity free_cap_admits_overcount)",
        },
        BridgeLockInvalidOutputs | BridgeLockFieldsInV1 => Evidence::NONE,
        BridgeRegisterInvalidOutputs => Evidence::NONE,
        CommitmentIsEmpty | BridgeLockMalformedCommitment => Evidence::NONE,
        BridgeLockReserveMismatch => Evidence {
            constraint: "fold: wrap_composed_lock_with_opfold_slot (the circuit prove.rs build_lock_aggregate builds) verifies balance_weld24 in-circuit with is_debit == 0 + lockpair.a_lock == balance.amount + leaf-decode bal_old/bal_new welds; wrap_composed_debit (is_debit == 1) + release weld-7 debit.amount == net + F_FEE; VK-fixed via constant_verifier_data in wrap_uniform_op → wrap_bridge_aggregate_uniform → fold VK",
            negative: "balance_direction_obligations::{lock_amount_decoupled_from_lock_pair_is_a_witness_conflict (valid balance proof of a_lock+1, lock pair a_lock — SOLE rejector the amount weld), lock_over_credit_is_unprovable (balance_weld24 component refusal), lock_proven_as_debit_is_a_witness_conflict, release_debit_proven_as_credit_is_a_witness_conflict [A49]} + release_bridged_digest_welds::weld7_debit_amount_ne_gross_is_unprovable + consensus_gate::specie_ivc_balance_weld_fold",
            seam: "Extracted.BalanceWeld.no_over_credit / no_underflow (extracted balance_weld24 gates, machine-checked) + ci/mutants_fold_release.py rows 'balance direction (lock|debit)' KILLED + 'balance amount (lock|release weld-7)' KILLED",
        },
        UnsupportedTxVersion => Evidence::NONE,
        DuplicateNewCommitment => Evidence::NONE,
        IndexOutOfRange => Evidence {
            constraint: "block_tx24: 30 boolean BIT columns per segment recomposed by the placement-slot accumulators (PLO/PHI weights) into IDXFLO/IDXFHI, welded to the op word's slot limbs on smlast·SOPW ⇒ every committed slot < 2^30",
            negative: "pq_w24_placement_accumulator::bit29_delete_honest_proves_and_forged_rejects + n1_forged_leaf_slot_is_rejected_by_the_weld (leaf slot ≠ walked slot, digests consistent)",
            seam: "ci/mutants_block_tx24.py 'placement-slot weld lo/hi' + (a)/(b)/(c)/(d1)/(h) rows — each constraint the SOLE rejector of one ForgeLeafSlots forgery",
        },
        InputSlotMismatch => Evidence {
            constraint: "block_tx24 R_prev membership fold (RPNODE rail, smlast·sdel) at the walked slot + weld (d) (walked slot == committed slot) ⇒ R_{H-1}[recorded slot] == C; a slot written this block is not in R_{H-1}",
            negative: "pq_w24_placement_accumulator::n1_forged_leaf_slot_is_rejected_by_the_weld (delete variant) + mutation_batch_soundness::unknown_input_build_aborts_witness_gen + chained_spend_rejected_mutation_proven",
            seam: "ci/mutants_block_tx24.py 'placement-slot weld lo/hi' (KILLED) — the SOLE binding of the committed slot to the walked path",
        },
        InputSlotConsumed => Evidence {
            constraint: "block_tx24 carried-root continuity (the same LEAF cannot be deleted twice) + placement-slot weld (d) ⇒ the same RECORDED slot cannot be consumed twice; equal commitments at distinct slots are two honest deletes",
            negative: "slot_uniqueness_negatives::double_delete_across_txs_rejected_mutation_proven (forged re-delete BUILDS, CR continuity rejects; mutant) + mutation_batch_soundness::double_spend_forged_witness_rejected_mutation_proven + duplicate_input_values (two slots, equal values: PROVES) + placement_kats (Rust/C++ InputSlotConsumed vectors)",
            seam: "Specie.Block.DoubleSpendSeam.threaded_no_double_spend + ci/mutants_block_tx24.py 'placement-slot weld lo/hi'",
        },
        OutputSlotOccupied => Evidence {
            constraint: "block_tx24 R_prev NonMem at the walked insert slot (EMPTY in R_{H-1}: the deferred-free rule) + carried-root continuity (a second write to a non-EMPTY slot breaks the old-fold) + weld (d) ⇒ the RECORDED output slot is EMPTY in both",
            negative: "slot_uniqueness_negatives::double_write_in_block_rejected_mutation_proven (re-write, CR continuity; mutant) + output_at_consumed_slot_rejected_mutation_proven (deferred-free, fixed-R fold;) + matured_coin_spent_in_its_block_rejected_mutation_proven + release_at_consumed_slot_rejected_mutation_proven + pq_w24_placement_accumulator::n1_forged_leaf_slot_is_rejected_by_the_weld (output variant) + n8_padding_segment_slot_is_rejected + placement_kats (OutputSlotOccupied vectors)",
            seam: "ci/mutants_block_tx24.py 'placement-slot weld lo/hi' + '(f) padding zero'",
        },
    }
}

/// Exhaustive evidence table for block-level rejects.
fn block_reject_evidence(b: &BlockReject) -> Evidence {
    use BlockReject::*;
    match b {
        CoinbaseWrongEmission => Evidence {
            constraint: "block_tx24 EM_COL_LO/HI: em == EMISSION_INITIAL>>era, era one-hot from PI_HEIGHT (economics·derive_emission) ",
            negative: "pq_w24_block_soundness::over_emission_rejected_and_every_era_provable (check_constraints; mutation-proven)",
            seam: "Specie.Block.CoinbaseSeam.provable_emission_seam_scheduled + free_em_admits_schedule_divergence",
        },
        BaseFeeWrong => Evidence {
            constraint: "block_tx24 in-AIR base_fee_next fragment (C1..extracted-AIR constraint, spec base_fee_next_model.rs): PI_FEE == base_fee_next(PI_PARENT_BF, PI_PARENT_PL, PI_PARENT_LD) on the final row [parent base-fee option c] + fold weld PI_PARENT_* == carried parent triple (both lanes)",
            negative: "base_fee_next_air::air_rejects_off_rule_base_fee (mutation-proven: neutralising the PI_FEE weld flips every RED) + air_parity_with_native_rule + base_fee_next_model::mutation_every_field_rejected + consensus_gate::zero_base_fee_block_unprovable_direct + fold_step_out_of_rule_basefee_unprovable (forged parent triple)",
            seam: "Specie.Block.BlockSeam.provable_basefee_rule_seam + free_basefee_admits_rule_divergence + Extracted.BaseFeeNext.extracted_base_fee_next (the 361 drift-gated block_tx24 gates ⟹ PI_FEE == baseFeeNext(PI_PARENT_* triple) over ℕ, constructing BaseFeeNext.WitnessRelation and closing with base_fee_next_covered — COVERED)",
        },
        ReleaseAtRampHeight => Evidence {
            constraint: "block_tx24 ramp gate: srel ⇒ height == (AGG_LAG+1)+d, d 24-bit slack ",
            negative: "pq_w24_bridge_release_weld::ramp_release_height_gate (mutation-proven)",
            seam: "Specie.Block.BridgeReleaseSeam.provable_ramp_seam — discharged from the gates by Extracted.Ramp.extracted_ramp_height (height > AGG_LAG) + free_height_admits_ramp_release",
        },
        InputReusedInBlock => Evidence {
            constraint: "block_tx24 CR threading across the block (smlast·(next.CR − NNODE)) + the fixed-R fold — SLOT identity (formal/Specie/Machines/SlotUniqueness.lean: a re-delete's old fold has the coin present while the running slot is EMPTY)",
            negative: "slot_uniqueness_negatives::double_delete_across_txs_rejected_mutation_proven (forged trace; mutant) + mutation_batch_soundness::double_spend_build_aborts_witness_gen + chained_spend_rejected_mutation_proven (created-input case)",
            seam: "Specie.Machines.SlotUniqueness.no_double_delete → consumed_nodup → Specie.Block.BlockComposition.slot_facts_derived (DERIVED: Specie.Protocol.ValidBlock.no_reuse no longer a native premise); Specie.Block.DoubleSpendSeam.threaded_no_double_spend (vacuity fixed_root_admits_double_spend)",
        },
        CoinbaseBadSalt => Evidence {
            constraint: "block_tx24 salt weld: witnessed coinbase salt == SALTPERM-derived h2([height],[idx]) over PI_HEIGHT (NOT a preprocessed VK constant) ",
            negative: "mutation_batch_soundness::coinbase_bad_salt_rejected_mutation_proven (check_constraints; mutation-proven)",
            seam: "Specie.Block.CoinbaseSeam.provable_salt_seam — witSalt==derivedSalt discharged from the gates by Extracted.Salt.extracted_salt_bind (12 salt-limb welds); derivedSalt==h2([height],[idx]) is the standing Poseidon2 premise (perm rounds) (vacuity free_salt_admits_wrong)",
        },
        ExecRootMismatch => Evidence {
            constraint: "canonicity.rs classed lane: pow_words[PW_OFF_EXECROOT] == the block's op-digest PI (DACC exit); placement-slot step 3 adds the slot limbs to every op leaf",
            negative: "fold_step_weld_negatives (executionRoot forged in a validly-mined header) — ci/mutants_fold_step.py row 'executionRoot' KILLED",
            seam: "FOLD-WELD (plonky2 connect; executable differential, not a Lean seam)",
        },
        None => Evidence::NONE,
        MaturedCountMismatch => Evidence {
            constraint: "block_tx24 matured weld: each MaturedCoinbaseInsert leaf == the popped ring slot's leaf_old (ring24 wrap), the ring leaf folding exactly this block's coinbase commitments; the count the body names is checked at parse (fold rc 2 / node MaturedCountMismatch) and its slots are bound as S inserts",
            negative: "bundle_entry_negatives (forged extra matured ⇒ StateRootUnreachable) + coinbase_maturation (ring weld negatives) + prove.rs parse_block_body count check",
            seam: "ring24 wrap weld (fold_step 'ring leaf_new' row KILLED) — an executable fold weld, not a Lean seam",
        },
        BodyMalformed => Evidence::NONE,
        TxInvalid(_) => Evidence::NONE,
        CoinbaseDuplicateCommitment => Evidence::NONE,
        CoinbaseBelowFloor => Evidence::NONE,
        ReleaseBeforeAggLag => Evidence::NONE,
        BridgeTxNotLast => Evidence {
            constraint: "block_tx24 tx-boundary grammar: stxs·anydel·(1−PREVOUT) == 0 (:3897) — a tx start after any delete must follow an OUTPUT, so the delete opening a transaction placed after the bridge segment is unsatisfiable; the SLKTX/SRGTX adjacency pins (:4985/:4997/:5003/:5021) fix the bridge segment to its carrying tx's end []",
            negative: "bridge_position_artifact::bridge_tx_non_last_is_rejected_by_the_real_artifact — ARTIFACT level, make_config_production(): for BOTH v2 lock and v3 register a real proof is produced and the verifier REJECTS it, including against the honest block's own verifier object, while the honest last-position control VERIFIES; the pair is a permutation of the same segments (so not unrelated invalidity) and the first violated row is asserted to land in the segment after the bridge op. Native twin: check_ledger positional cases 142/0 with the step-2b neutralisation control 136/6",
            seam: "SlfOwn.no_tx_after_bridge + anydel_at_bridge ⟹ Specie.Machines.BridgeTxPosition.bridgeTxLast_of_trace (both segments built from one exec link, ordered by TXIDX via txidx_mono) ⟹ Specie.Block.BlockComposition.bridge_tx_last_derived (C/K/N, no premise added) ⟹ Specie.Block.PowInstantiated.validBlock_at_concrete_pow_with_position. NOTE: conditional on the native correspondence premises execution_root + tx_nonempty — not independent of native validation",
        },
    }
}

const SEAM_DISCHARGED: &[&str] = &[
    "CoinbaseWrongEmission",
    "BaseFeeWrong",
    "BridgeLockReserveMismatch",
    "ReleaseAtRampHeight",
    "BelowFloor",
    "MalformedDuplicateInput",
    "DoubleSpendInBatch",
    "UnknownInput",
    "BridgeLockUnregisteredChain",
    "CoinbaseBadSalt",
    "ChainedSpendNotAllowed",
    "ExpiredTx",
    "FeeCeilingExceeded",
    "TooManyInputs",
    "TooManyOutputs",
    "BadConservation",
    "AmountOverflow",
    "BadSignature",
    "BridgeLockAmountOutOfRange",
    "FeeBelowMinimum",
];

const COVERED: &[&str] = &[
    "CoinbaseWrongEmission",
    "BelowFloor",
    "FeeCeilingExceeded",
    "BridgeLockAmountOutOfRange",
    "ExpiredTx",
    "AmountOverflow",
    "ReleaseAtRampHeight",
    "TooManyInputs",
    "BaseFeeWrong",
    "TooManyOutputs",
    "BadConservation",
    "FeeBelowMinimum",
    "CoinbaseBadSalt",
    "ChainedSpendNotAllowed",
    "BadSignature",
];

const UNPROVABLE_BY_CONSTRUCTION: &[&str] = &[
    "InputReusedInBlock",
];

const ALL_REJECTS: &[RejectReason] = specie_prover::state_machine::REJECT_REASONS;
const ALL_BLOCK_REJECTS: &[BlockReject] = specie_prover::state_machine::BLOCK_REJECTS;

const KNOWN_GAP_REASONS: &[&str] = &[];

/// Checks the reject enumeration arrays stay in sync with the exhaustive locus matches.
#[test]
fn every_reject_reason_has_a_declared_locus() {
    assert_eq!(ALL_REJECTS.len(), 31, "add the new RejectReason variant to ALL_REJECTS and give it a locus");
    assert_eq!(ALL_BLOCK_REJECTS.len(), 14, "add the new BlockReject variant to ALL_BLOCK_REJECTS and give it a locus");

    for r in ALL_REJECTS {
        let _ = reject_locus(r);
    }
    for b in ALL_BLOCK_REJECTS {
        let _ = block_reject_locus(b);
    }
}

fn evidence_and_locus_by_name() -> Vec<(String, Locus, Evidence)> {
    let mut out: Vec<(String, Locus, Evidence)> = Vec::new();
    for r in ALL_REJECTS {
        out.push((format!("{r:?}"), reject_locus(r), reject_evidence(r)));
    }
    for b in ALL_BLOCK_REJECTS {
        let name = format!("{b:?}");
        if name.starts_with("TxInvalid") {
            continue;
        }
        out.push((name, block_reject_locus(b), block_reject_evidence(b)));
    }
    out
}

/// Fails when an in-circuit reject carries no evidence, or a non-circuit reject carries any.
#[test]
fn every_in_circuit_reject_names_its_evidence() {
    for (name, locus, ev) in evidence_and_locus_by_name() {
        match locus {
            Locus::InCircuit => assert!(
                !ev.is_empty(),
                "{name} is labelled InCircuit but names NO evidence leg — a bare label is not proof \
                 the forgery is unprovable. Add its extracted \
                 constraint / negative / seam to {}_evidence().",
                if ALL_BLOCK_REJECTS.iter().any(|b| format!("{b:?}") == name) { "block_reject" } else { "reject" }
            ),
            _ => assert!(
                ev.is_empty(),
                "{name} is NOT InCircuit ({locus:?}) but carries in-circuit evidence — remove the \
                 stale legs (evidence belongs only on in-circuit rejects)."
            ),
        }
    }
}

/// Checks each seam-discharged reject is in-circuit and carries all three evidence legs.
#[test]
fn seam_discharged_rejects_carry_full_evidence() {
    let all = evidence_and_locus_by_name();
    for want in SEAM_DISCHARGED {
        let (_, locus, ev) = all
            .iter()
            .find(|(n, _, _)| n == want)
            .unwrap_or_else(|| panic!("SEAM_DISCHARGED names {want:?}, which is not a known reject"));
        assert_eq!(*locus, Locus::InCircuit, "{want} is SEAM-DISCHARGED but not InCircuit");
        assert!(
            ev.is_full(),
            "{want} is SEAM-DISCHARGED but has only {}/3 evidence legs (constraint={:?} negative={:?} \
             seam={:?}) — a seam-discharged reject MUST name all three.",
            ev.legs(), ev.constraint, ev.negative, ev.seam
        );
    }
}

/// Checks every fully covered row is also in the seam-discharged set.
#[test]
fn covered_rows_are_seam_discharged() {
    for c in COVERED {
        assert!(
            SEAM_DISCHARGED.contains(c),
            "{c} is in COVERED but not SEAM_DISCHARGED — COVERED is a refinement (extracted-fact discharge \
             ON TOP of the mutation-proven constraint). Add it to SEAM_DISCHARGED first, or remove it here."
        );
    }
}

#[test]
fn unprovable_by_construction_rejects_have_constraint_and_seam() {
    let all = evidence_and_locus_by_name();
    for want in UNPROVABLE_BY_CONSTRUCTION {
        assert!(
            !SEAM_DISCHARGED.contains(want),
            "{want} is in BOTH UNPROVABLE_BY_CONSTRUCTION and SEAM_DISCHARGED — a reject is on \
             exactly one rung. On runner mutation-proof, MOVE it (don't leave it in both)."
        );
        let (_, locus, ev) = all
            .iter()
            .find(|(n, _, _)| n == want)
            .unwrap_or_else(|| panic!("UNPROVABLE_BY_CONSTRUCTION names {want:?}, not a known reject"));
        assert_eq!(*locus, Locus::InCircuit, "{want} is mutation-pending but not InCircuit");
        assert!(
            !ev.constraint.is_empty() && !ev.seam.is_empty(),
            "{want} is SEAM-grounded/mutation-pending but is missing its constraint or seam leg \
             (constraint={:?} seam={:?}) — only the runtime mutation-proof (leg-2) may be runner-pending.",
            ev.constraint, ev.seam
        );
    }
}

const OBLIGATION_GAPS: &[&str] = &[];

#[test]
fn obligations_are_pinned_light_client_gaps() {
    let mut found: Vec<String> = Vec::new();
    for (name, locus, _) in evidence_and_locus_by_name() {
        if let Locus::Obligation(_) = locus {
            found.push(name);
        }
    }
    found.sort();
    found.dedup();
    let mut expected: Vec<String> = OBLIGATION_GAPS.iter().map(|s| s.to_string()).collect();
    expected.sort();
    assert_eq!(
        found, expected,
        "the set of node-obligation (light-client-gap) rejects changed — a light-client verifier does \
         NOT get these from the proof. Update OBLIGATION_GAPS and formal/docs/reject-coverage.md \
         together."
    );
}

#[test]
fn tracked_gaps_match_the_documented_set() {
    let mut found: Vec<String> = Vec::new();
    for r in ALL_REJECTS {
        if let Locus::Gap(_) = reject_locus(r) {
            found.push(format!("{r:?}"));
        }
    }
    for b in ALL_BLOCK_REJECTS {
        if let Locus::Gap(_) = block_reject_locus(b) {
            let name = format!("{b:?}");
            if !name.starts_with("TxInvalid") {
                found.push(name);
            }
        }
    }
    found.sort();
    found.dedup();
    let mut expected: Vec<String> = KNOWN_GAP_REASONS.iter().map(|s| s.to_string()).collect();
    expected.sort();
    assert_eq!(
        found, expected,
        "the set of tracked coverage gaps changed — update KNOWN_GAP_REASONS and \
         formal/docs/reject-coverage.md together"
    );
}

#[test]
fn print_coverage_summary() {
    let mut in_circuit = 0;
    let mut obligation = 0;
    let mut vk = 0;
    let mut p2 = 0;
    let mut gap = 0;
    for r in ALL_REJECTS {
        match reject_locus(r) {
            Locus::InCircuit => in_circuit += 1,
            Locus::Obligation(_) => obligation += 1,
            Locus::OpSequenceVk => vk += 1,
            Locus::Poseidon2 => p2 += 1,
            Locus::Gap(_) => gap += 1,
            _ => {}
        }
    }
    println!("consensus coverage (per-tx Reject): in-circuit={in_circuit} obligation={obligation} \
              op-sequence-VK={vk} poseidon2={p2} GAP={gap}");
    let mut seam_discharged = 0;
    let mut covered = 0;
    let mut pending = 0;
    let mut partial = 0;
    let mut obligations = 0;
    for (name, locus, ev) in evidence_and_locus_by_name() {
        match locus {
            Locus::InCircuit => {
                if SEAM_DISCHARGED.contains(&name.as_str()) {
                    seam_discharged += 1;
                    if COVERED.contains(&name.as_str()) {
                        covered += 1;
                    }
                } else if UNPROVABLE_BY_CONSTRUCTION.contains(&name.as_str()) {
                    pending += 1;
                    println!("  UNPROVABLE-BY-CONSTRUCTION (witness-gen / structural): {name} ({}/3 legs)", ev.legs());
                } else {
                    partial += 1;
                    println!("  PARTIAL in-circuit: {name} ({}/3 legs)", ev.legs());
                }
            }
            Locus::Obligation(o) => {
                obligations += 1;
                println!("  LIGHT-CLIENT GAP (obligation, NOT coverage): {name} — {o}");
            }
            _ => {}
        }
    }
    println!(
        "evidence ladder: COVERED(extracted-fact discharge)={covered} of SEAM-DISCHARGED={seam_discharged} \
         UNPROVABLE-BY-CONSTRUCTION={pending} PARTIAL(in-circuit, legs named)={partial} \
         OBLIGATION(light-client gap, excluded from coverage)={obligations}"
    );
}
