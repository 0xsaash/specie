# Bridge fold bindings

The Lean extractor reads the constraints in component `eval` functions, but not the fold's `connect`
and `split_le` calls. The bridge conditions those calls enforce are listed here, each with the
production check and the test that covers it. `ci/check_fold_weld_faithfulness.sh` fails if one of
the test markers is missing from `prover/fold/specie-fold/tests`.

## Release

Lean: [`Specie.Block.BridgeReleaseSeam`](../Specie/Block/BridgeReleaseSeam.lean). The reserve is
debited by the gross release amount, with
`net = gross − release_fee(height, gross)` and
`release_fee(height, gross) = max(F_FEE, ⌊2 · sec_bps(height) · gross / 10^4⌋)`.

| Condition | Production check | Test or extraction |
|---|---|---|
| `above_floor` | fold range check `net ≥ FLOOR` | `release_bridged_component`, sub-floor case |
| `backed` | `balance_weld24`: prior reserve ≥ gross | `ExtractedBalanceWeldProof`; `bridge_lock_roundtrip` (producer guard) |
| `vk_bound` | witnessed verifier commitment = registered commitment | `release_vk_binding` |
| `chain_bound`, `chain_selfcert` | burn, debit and registered parameters share one derived `chain_id` | `release_bridged_effect_binding`; [`rogue_translator_cross_chain_release.rs`](../../prover/fold/specie-fold/tests/rogue_translator_cross_chain_release.rs); `ExtractedChainIdFoldProof` |
| `dest_bound` | burn destination = released coin destination | `release_bridged_effect_binding` |
| `nf_bound` | burn nullifier = release nullifier | `release_bridged_effect_binding` |
| `amount_bound` | burn amount = gross | `release_bridged_effect_binding` |
| `anchor_bound` | burn anchor = registered anchor | `release_bridged_effect_binding` |
| `contract_bound` | burn contract = registered contract | `release_bridged_effect_binding` |
| gross carry | `gross = net + release_fee` across the 16-bit limb boundary (at the `F_FEE` floor leg) | `release_bridged_component`, carry case (`net = 65535`, `gross = 65537`, legacy flat-`F_FEE` leg) |

The debit AIR caps gross at `MAX_RELEASE_AMOUNT`; the Lean model states the larger bound `A_MAX`.
Replay is prevented by the nullifier insertion, not by `NodeReleaseValidFull`.

## Registration and lock

Lean: [`Specie.Block.BridgeRegisterSeam`](../Specie/Block/BridgeRegisterSeam.lean).

| Condition | Production check | Test or extraction |
|---|---|---|
| `fee_ok` | registration fee ≥ `REGISTRATION_FEE` | `registration_kats.json`; `native_gate_negatives::register_fee_insufficient_rejects_root_unchanged` |
| `fresh_mono`, `fresh_bal` | the new registry leaf has zero counter and balance | `wrap_composed_register` |
| `anchor_bound`, `chain_selfcert` | anchor and `chain_id` match the registered parameters | `ExtractedChainIdFoldProof` |
| duplicate registration | the chain is absent from the registry before insertion | `native_gate_negatives::register_duplicate_rejects_root_unchanged`; `pq_w24_registry` |
| lock balance | a lock changes only the selected balance, by `a_lock` | `wrap_composed_lock`; `ExtractedBalanceWeldProof` |

The applicator checks the fee lower bound; transaction conservation makes the burn exactly
`REGISTRATION_FEE`.

`component_field_census` checks that every range-check bit the components use is constrained.
