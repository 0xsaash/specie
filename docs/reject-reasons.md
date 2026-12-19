# Reject reasons and where they are enforced

The [consensus specification](spec/specie-data-structures-spec.pdf) defines when a transaction or
block is rejected. This table lists every reject reason in the implementation and where the rule
behind it is enforced. A light client that relies on the validity proof gets every rule enforced
in the proof; a rule enforced only by the node is checked by full nodes alone.

Channels:

- **AIR**: a constraint in a proved component.
- **Fold**: a constraint in the composed block proof.
- **Proof verification**: checking a proof against its verifier key.
- **VK shape**: the operation shape committed by the verifier key.
- **Native**: a check run by the node.
- **Reserved**: the code keeps its number but cannot arise from a canonical block.

Hash and signature claims rest on the usual assumptions about those primitives.

The reasons are the variants of `RejectReason` and `BlockReject` in
`prover/validity/src/state_machine.rs`. `ci/check_reject_channels.sh` fails if a variant is missing
from this page.

## Transaction reasons (`RejectReason`)

| Reason | Channel | Check |
|---|---|---|
| `None` | — | Success. |
| `MalformedNoInputs`, `MalformedNoOutputs` | VK shape | The transaction shape requires inputs and outputs. |
| `TooManyInputs`, `TooManyOutputs` | AIR | Input and output counts are at most 32. |
| `MalformedDuplicateInput`, `DoubleSpendInBatch` | AIR | Carried state roots prevent spending the same slot twice. |
| `ChainedSpendNotAllowed` | AIR | Inputs must belong to the parent state. |
| `UnknownInput` | AIR | Input membership is checked against the parent root. |
| `BadConservation` | AIR | Input value equals output value plus fees and any lock or registration amount. |
| `BadSignature` | AIR | The composed WOTS proof binds the signature to the input owner and message. |
| `FeeBelowMinimum` | AIR | Conservation and fee derivation enforce the protocol fee; the base fee has a floor. |
| `IndexOutOfRange` | AIR | A slot index has 30 path bits and is below `2^30`. |
| `InputSlotMismatch` | AIR | The input slot holds the signed commitment in the parent state. |
| `InputSlotConsumed` | AIR | An input slot is consumed at most once in a block. |
| `OutputSlotOccupied` | AIR | An output slot is empty in the parent state and not written earlier in the block. |
| `AmountOverflow` | AIR | Amount limbs are range checked. |
| `BelowFloor` | AIR | Each output of a transaction with at least two outputs, and the single floating change output of a version 2 bridge lock, meets `FLOOR`. |
| `CommitmentIsEmpty` | Hash assumption | An output commitment equal to the empty sentinel would require a Poseidon2 preimage. |
| `BridgeLockInvalidOutputs` | VK shape | A version 2 lock has exactly one output. |
| `BridgeRegisterInvalidOutputs` | VK shape | A version 3 registration has exactly one output. |
| `BridgeLockAmountOutOfRange` | AIR | `MIN_LOCK_AMOUNT ≤ a_lock ≤ A_MAX` (`21,084` units minimum). |
| `BridgeLockUnregisteredChain` | AIR and fold | The lock's `chain_id` is in the registry. |
| `BridgeLockReserveMismatch` | AIR and fold | The credit equals `a_lock` and updates only the selected reserve. |
| `UnsupportedTxVersion` | VK shape and native | The decoder accepts versions 1–3; no other version has a valid operation shape. |
| `ExpiredTx` | AIR | The signed expiry height is at least the block height. |
| `FeeCeilingExceeded` | AIR | The signed `fee_max` covers the realized fee plus the security fee. |
| `DuplicateNewCommitment` | Reserved | Equal commitments may occupy distinct slots. |
| `BridgeLockChainIdMismatch` | Reserved | The mint commitment is derived from the credited `chain_id`; no separate value is sent. |
| `BridgeLockFieldsInV1` | Reserved | Version 1 transactions are parsed without lock fields. |
| `BridgeLockMalformedCommitment` | Reserved | The parser rejects an invalid mint selector before block validation. |

## Block reasons (`BlockReject`)

| Reason | Channel | Check |
|---|---|---|
| `None`, `TxInvalid` | — | Success, and the wrapper for a transaction reason. |
| `CoinbaseWrongEmission` | AIR and native | The coinbase has 1 to `MAXCB` outputs, summing to `emission(height) + Σ sec_fee + Σ release_fee`. |
| `InputReusedInBlock` | AIR | Carried state roots prevent a second spend of the same slot. |
| `CoinbaseBadSalt` | AIR | The salt is derived from the height and the coinbase output index. |
| `BaseFeeWrong` | AIR and fold | The AIR derives the next base fee from the parent values, which the fold binds to carried state. |
| `MaturedCountMismatch` | AIR and fold | Matured inserts match the coinbase entries popped from the ring; the body parser checks their count. |
| `ExecRootMismatch` | AIR and fold | The operation digest uses the recorded slots, binds them to Merkle paths, and equals the header root. |
| `BodyMalformed` | VK shape and native | The body must parse under the committed operation grammar. |
| `ReleaseAtRampHeight` | AIR | A release requires `height > AGG_LAG`. |
| `BridgeTxNotLast` | AIR | No transaction may follow a lock or registration. |
| `CoinbaseDuplicateCommitment` | Reserved | Equal coinbase commitments are allowed. |
| `CoinbaseBelowFloor` | Reserved | Coinbase outputs are exempt from `FLOOR`. |
| `ReleaseBeforeAggLag` | Reserved | Replaced by `ReleaseAtRampHeight`. |

## Bridge release and registration

Production releases and registrations use separate error enums: the fold release screen and node
C ABI (`ReleaseScreenVerdict` in `prover/fold/specie-fold/src/screen.rs`), node release admission
(`node/src/mempool/release_admission.cpp`), and node connect (`bridge_release_gate.hpp`,
`bridge_state.hpp`). A native error code does not by itself identify a proof constraint; verifying
the release proof, binding its effect and updating state are separate checks.

| Reason or check | Channel | Check |
|---|---|---|
| `ProofOrVkRejected`, `BadProofOrVk` | Proof verification and native | The batch-burn proof and verifier key must verify under the registered profile and fixed `canonical_common`. |
| `PiUnbound` | Fold and native | The verified statement binds release amount, destination, nullifier, chain, anchor and contract to the effect and registered parameters. |
| `ParamMismatch`, register `EnvelopeViolation` | AIR, fold and native | The registration envelope version (`ENVELOPE_VERSION_V1`) is pinned in-circuit (`chain_id_fold24.rs`, `bridge_block24.rs`) and checked by the fold screen and node. |
| `Malformed`, `MixedChainId`, `DuplicateNullifierInBatch` | Native | Canonical batch framing, single chain per batch, and distinct nullifiers within a batch. |
| `BelowFloor`, `BelowFee` | Fold and native | `net = gross − release_fee(gross, height) ≥ FLOOR`, where `release_fee = max(F_FEE, ⌊2 · r_bps · gross / 10^4⌋)`. |
| `AmountRange` | AIR and native | The gross release amount fits the 32-bit amount domain (`≤ A_MAX`). |
| `AmountLimitExceeded` | AIR and native | The gross release amount is at most `MAX_RELEASE_AMOUNT`. |
| `BridgeProofsOverLimit` | AIR, fold and native | Total bridge operations per block (`n_v2 + n_v3 + n_rel`) are at most `MAX_BRIDGE_PROOFS` (`32`), across at most `MAX_RELEASE_BATCHES` (`4`) batch release proofs. |
| `Unregistered`, `NotRegistered` | Fold and native | The release chain has a registry entry. |
| `StateRejected`, `ReserveUnderflow` | AIR, fold and native | The running reserve (after same-block registrations and locks) covers the gross debit `gross`. |
| `ReplayedNullifier` | Fold and native | The nullifier is absent before insertion. |
| register `Duplicate` | Fold and native | The new chain identifier is absent from the registry. |
| register `FeeInsufficient` | AIR and native | Registration burns `REGISTRATION_FEE` on top of transaction fees. |
| `InactivePool` | Reserved | There is no minimum pool balance for a release. |
