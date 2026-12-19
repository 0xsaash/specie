# Bridge gate outcomes

Every rejection the bridge release and registration code can return, the input that causes it,
whether state is left unchanged, and the test that covers it. `ci/check_outcome_matrix.sh` fails if
a variant of these error enums is missing here or a cited Rust file does not exist.

"Unchanged" means the registry, nullifier and state trees are as they were before the rejected
input. Test column: `path::fn` is a `#[test]`; `inline` is a `#[cfg(test)]` module in the gate's own
file.

## `vk::verify_and_apply_wrap_release` (`WrapReleaseError`)

The verifier commitment, contract and anchor come from the chain's registration record.

| Outcome | Input | State | Test |
|---|---|---|---|
| `WrapReleaseError::BadProofOrVk` | the attacker's own verifier key, or a bad proof, against the registered commitment | reserve and nullifiers unchanged | `fold::burn_wrap_shape::permissionless_native_e2e`, `vk.rs` inline |
| `WrapReleaseError::PiUnbound` | verified proof fields differ from the release effect | unchanged | same |
| `WrapReleaseError::BelowFee` | `amount < F_FEE + FLOOR` | unchanged | same |
| `WrapReleaseError::Apply` | unbacked release, or replay at apply | unchanged (atomic) | same |
| `WrapReleaseError::Unregistered` | release for a chain with no record | unchanged | same |
| `WrapReleaseError::AmountRange` | `amount ≥ 2^32` | unchanged | same |
| `WrapReleaseError::AmountLimitExceeded` | gross release `amount > MAX_RELEASE_AMOUNT` | tree, nullifiers and reserve unchanged | `prover/fold/specie-fold/tests/burn_wrap_shape.rs::permissionless_native_e2e` |

## `bridge_release::apply_releases_12` (`ReleaseError`)

A rejection reverts registry and nullifier changes.

| Outcome | Input | State | Test |
|---|---|---|---|
| `ReleaseError::NotRegistered` | release on an unregistered chain | registry and nullifier roots unchanged | `prover::native_gate_negatives::release_unregistered_rejects_state_unchanged` |
| `ReleaseError::InactivePool` | reserved: there is no minimum pool balance | never returned | `prover::native_gate_negatives::release_from_a_thin_pool_succeeds_and_uncovered_rejects_atomically` (shows a thin pool is accepted) |
| `ReleaseError::ReserveUnderflow` | gross debit `> reserve` | roots and balance unchanged | `prover::native_gate_negatives::release_reserve_underflow_rejects_state_unchanged` |
| `ReleaseError::ReplayedNullifier` | reuse of a spent nullifier | roots and balance unchanged, no partial debit | `prover::native_gate_negatives::release_replayed_nullifier_rejects_state_unchanged` |

## `bridge_register::apply_registrations_12` (`RegisterError`)

This reference implementation backs the tests and conformance vectors. Production acceptance is
decided by the node and the circuit.

| Outcome | Input | State | Test |
|---|---|---|---|
| `RegisterError::EnvelopeViolation` | unsupported envelope version | root unchanged (atomic) | `bridge_register.rs` inline; `prover::native_gate_negatives::register_envelope_violation_rejects_root_unchanged` |
| `RegisterError::Duplicate` | an existing `chain_id` | root unchanged | `prover::native_gate_negatives::register_duplicate_rejects_root_unchanged` |
| `RegisterError::FeeInsufficient` | `fee_burned < REGISTRATION_FEE` | root unchanged | `prover::native_gate_negatives::register_fee_insufficient_rejects_root_unchanged` |

## `registry_w24::Registry` (`RegistryError`)

| Outcome | Input | State | Test |
|---|---|---|---|
| `RegistryError::DuplicateRegistration` | duplicate registration | root unchanged | `prover::pq_w24_registry::pq_w24_registry_register_splice` |
| `RegistryError::ReserveUnderflow` | debit `> balance` | balance unchanged | `prover::pq_w24_registry::pq_w24_registry_credit_debit_underflow` |
| `RegistryError::NotRegistered` | credit, debit or advance on an unregistered chain | unchanged | `prover::pq_w24_registry::pq_w24_registry_credit_debit_underflow`, `_advance_monotone` |
| `RegistryError::NonMonotone` | advance with a non-increasing counter | unchanged | `prover::pq_w24_registry::pq_w24_registry_advance_monotone` |
| `RegistryError::RegistryFull` | registration beyond the `2^DEPTH` capacity | root unchanged (rejected before insertion) | `registry_w24.rs` inline (`register_at_depth_capacity_rejects_full_root_unchanged`) |

## Producer and body parser

These stop before a block proof is produced. A release debits the reserve by its gross amount
`gross`; the released coin receives `gross - release_fee(height, gross)`, where the fee is
`max(F_FEE, floor(gross * 2 * sec_bps / 10000))`.

| Rejected input | Check | Test |
|---|---|---|
| Replayed nullifier | producer returns `None` | `bridge_lock_roundtrip`, replay case |
| Unbacked release (`gross > reserve`) | producer returns `None` | `bridge_lock_roundtrip`, reserve case |
| Release without a burn witness | body parser returns `None` | `tx_wire::producer_body_with_releases_roundtrips` |
| Release with `net < FLOOR` | fold range check | `release_bridged_component`, floor case |

## Burn and release bindings

`wrap_composed_release_bridged` ties the verified burn to the release. Each test changes one bound
value and checks the release is rejected.

| Binding | Without it | Test |
|---|---|---|
| Witnessed verifier commitment = registered commitment | an unregistered verifier could authorize a release | `release_bridged_component`; `release_vk_binding` |
| Registered parameters derive the burn proof's chain ID | the burn proof could use another chain's parameters | `release_bridged_effect_binding`, chain ID case |
| Burn chain ID = debited reserve's chain ID | a burn on one chain could debit another chain's reserve | `prover/fold/specie-fold/tests/rogue_translator_cross_chain_release.rs` |
| Burn destination = released coin's destination | a release could pay someone else | `release_bridged_effect_binding`, destination case |
| Burn nullifier = release nullifier | one burn could back several releases | `release_bridged_effect_binding`, nullifier case |
| Burn amount = gross reserve debit | a release could debit a different amount | `release_bridged_effect_binding`, amount case |
| Burn anchor = registered anchor | a release could use a stale anchor | `release_bridged_effect_binding`, anchor case |
| Burn contract = registered burn contract | a release could use another contract | `release_bridged_effect_binding`, contract case |

## Native record lookup

The fold release path derives the chain ID from the registered parameter words through `chain_id_fold24`.
