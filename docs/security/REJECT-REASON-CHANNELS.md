# Reject reason enforcement

This table identifies where each block or transaction reject rule is checked. A
channel label identifies an enforcement point; it does not establish the
soundness of the complete proof verifier. See [reject coverage](../../formal/docs/reject-coverage.md)
for the evidence status and remaining premises.

The [specification](../spec/specie-data-structures-spec.tex) defines the rules and
reserved diagnostics. The [coverage registry](../../prover/validity/tests/consensus_coverage.rs)
classifies the Rust `RejectReason` and `BlockReject` variants. The
[channel check](../../ci/check_reject_channels.sh) checks that every variant is
named in the companion table [docs/reject-reasons.md](../reject-reasons.md)
(which mirrors this page); it does not check the accuracy of the channel or
explanation.

**Channels:** `AIR` means a constraint in a proved component; `fold` means a
constraint in the composed block proof; `proof verification` means checking a
proof against its verifier key; `VK shape` means the audited operation shape
committed by the verifier key; `native` means a node check. `Reserved` codes
retain their ordinal but cannot arise from a canonical block. Hash and
signature claims depend on their stated cryptographic assumptions.

## Transaction reasons (`RejectReason`)

| Reason | Channel | Check |
|---|---|---|
| `None` | — | Success sentinel. |
| `MalformedNoInputs`, `MalformedNoOutputs` | VK shape | The transaction shape requires inputs and outputs. |
| `TooManyInputs`, `TooManyOutputs` | AIR | Derived input and output counts are at most 32. |
| `MalformedDuplicateInput`, `DoubleSpendInBatch` | AIR | Carried state roots prevent spending the same slot twice. |
| `ChainedSpendNotAllowed` | AIR | Inputs must belong to the parent state. |
| `UnknownInput` | AIR | Input membership is checked against the parent root. |
| `BadConservation` | AIR | Input value equals output value plus derived fees and any lock or registration amount. |
| `BadSignature` | AIR | The composed WOTS proof binds the signature to the input owner and message. |
| `FeeBelowMinimum` | AIR | Exact conservation and fee derivation enforce the protocol fee; the base fee has a protocol floor. |
| `IndexOutOfRange` | AIR | A recorded slot has 30 path bits and is below `2^30`. |
| `InputSlotMismatch` | AIR | The recorded input slot holds the signed commitment in the parent state. |
| `InputSlotConsumed` | AIR | A recorded input slot is consumed at most once in a block. |
| `OutputSlotOccupied` | AIR | An output slot is empty in the parent state and has not been written earlier in the block. |
| `AmountOverflow` | AIR | Amount limbs are range checked. |
| `BelowFloor` | AIR | Each output of a transaction with at least two outputs, and the single floating change output of a version 2 bridge lock, meets `FLOOR`. |
| `CommitmentIsEmpty` | Hash assumption | An output commitment equal to the empty sentinel would require a Poseidon2 preimage. |
| `BridgeLockInvalidOutputs` | VK shape | A version 2 lock has exactly one output. |
| `BridgeRegisterInvalidOutputs` | VK shape | A version 3 registration has exactly one output. |
| `BridgeLockAmountOutOfRange` | AIR | `MIN_LOCK_AMOUNT ≤ a_lock ≤ A_MAX` (`21,084` units minimum). |
| `BridgeLockUnregisteredChain` | AIR and fold | An active lock requires a nonzero `chain_id` and a matching registered entry. The node returns this reason for the reserved zero key and for unknown chains. |
| `BridgeLockReserveMismatch` | AIR and fold | The credit equals `a_lock` and updates only the selected reserve. |
| `UnsupportedTxVersion` | VK shape and native | The decoder accepts versions 1–3; no other version has a valid operation shape. |
| `ExpiredTx` | AIR | The signed expiry height is at least the block height. |
| `FeeCeilingExceeded` | AIR | The signed `fee_max` covers the realized fee plus the security fee. |
| `DuplicateNewCommitment` | Reserved | Equal commitments may occupy distinct slots. |
| `BridgeLockChainIdMismatch` | Reserved | The mint commitment is derived from the credited `chain_id`; no separate value is transmitted. |
| `BridgeLockFieldsInV1` | Reserved | Version-selected parsing does not admit lock fields in a version 1 transaction. |
| `BridgeLockMalformedCommitment` | Reserved | The canonical parser rejects an invalid mint selector before block validation. |

## Block reasons (`BlockReject`)

| Reason | Channel | Check |
|---|---|---|
| `None`, `TxInvalid` | — | Success sentinel and wrapper for a transaction reason. |
| `CoinbaseWrongEmission` | AIR and native | Coinbase has 1–`MAXCB` outputs; their sum equals `emission(height) + Σ sec_fee + Σ release_fee`. |
| `InputReusedInBlock` | AIR | Carried state roots prevent a second spend of the same slot. |
| `CoinbaseBadSalt` | AIR | The salt is derived from the bound height and coinbase output index. |
| `BaseFeeWrong` | AIR and fold | The AIR derives the next base fee from the parent values, which the fold binds to carried state. |
| `MaturedCountMismatch` | AIR and fold | Matured inserts correspond to the coinbase entries popped from the ring; the body parser checks their count. |
| `ExecRootMismatch` | AIR and fold | The operation digest uses the recorded slots, binds them to Merkle paths, and equals the header root. |
| `BodyMalformed` | VK shape and native | The body must parse under the committed operation grammar. |
| `ReleaseAtRampHeight` | AIR | A release requires `height > AGG_LAG`. |
| `BridgeTxNotLast` | AIR | The transaction grammar excludes a transaction after a lock or registration. |
| `CoinbaseDuplicateCommitment` | Reserved | Equal coinbase commitments are permitted. |
| `CoinbaseBelowFloor` | Reserved | Coinbase outputs are exempt from `FLOOR`. |
| `ReleaseBeforeAggLag` | Reserved | The current ramp-height reason is `ReleaseAtRampHeight`. |

## Bridge release and registration

Production releases and registrations use separate error enums: the fold release
screen and node C ABI (`ReleaseScreenVerdict` in
`prover/fold/specie-fold/src/screen.rs`), node release admission
(`node/src/mempool/release_admission.cpp`), and node connect
(`bridge_release_gate.hpp`, `bridge_state.hpp`). The table lists the checks
relevant to proof acceptance; a native error code does not by itself identify a
proof constraint. Release proof verification, effect binding, and state updates
are separate checks.

| Reason or check | Channel | Check |
|---|---|---|
| `ProofOrVkRejected`, `BadProofOrVk` | Proof verification and native | The supplied batch-burn proof and verifier key must verify under the registered profile and fixed `canonical_common`. |
| `PiUnbound` | Fold and native | The verified statement binds the release amount, destination, nullifier, chain, anchor, and contract to the effect and registered parameters. |
| `ParamMismatch`, register `EnvelopeViolation` | AIR, fold, native | The registration envelope version (`ENVELOPE_VERSION_V1`) is pinned in-circuit (`chain_id_fold24.rs`, `bridge_block24.rs`) and checked by the fold screen and node. |
| `Malformed`, `MixedChainId`, `DuplicateNullifierInBatch` | Native | Canonical batch framing, single chain per batch, and distinct nullifiers within a batch. |
| `BelowFloor`, `BelowFee` | Fold and native | `net = gross − release_fee(gross, height) ≥ FLOOR`, where `release_fee = max(F_FEE, ⌊2 · r_bps · gross / 10^4⌋)`. |
| `AmountRange` | AIR and native | Gross release amount fits the 32-bit amount domain (`≤ A_MAX`). |
| `AmountLimitExceeded` | AIR and native | Gross release amount is at most `MAX_RELEASE_AMOUNT`. |
| `BridgeProofsOverLimit` | AIR, fold, native | Total bridge operations per block (`n_v2 + n_v3 + n_rel`) are at most `MAX_BRIDGE_PROOFS` (`32`), across at most `MAX_RELEASE_BATCHES` (`4`) batch release proofs. |
| `Unregistered`, `NotRegistered` | Fold and native | The release chain has a registry entry. |
| `StateRejected`, `ReserveUnderflow` | AIR, fold, native | The running reserve (after same-block registrations and locks) covers the gross debit `a`. |
| `ReplayedNullifier` | Fold and native | The nullifier is absent before insertion. |
| register `Duplicate` | Fold and native | The new chain identifier is absent from the registry. |
| register `FeeInsufficient` | AIR and native | Registration burns `REGISTRATION_FEE` in addition to transaction fees. |
| `InactivePool` | Reserved | There is no minimum pool balance rule for release. |

The transaction and block [coverage registry](../../prover/validity/tests/consensus_coverage.rs)
currently has no `Gap` or `Obligation` classifications. That count does not
cover the separate bridge error enums or discharge the premises in the
[reject coverage record](../../formal/docs/reject-coverage.md).
