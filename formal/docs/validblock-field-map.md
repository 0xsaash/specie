# ValidBlock field map

[`ValidBlock`](../Specie/Protocol/ValidBlock.lean) is block validity in the Lean protocol model. Its
`txs` field requires a `ValidTx` for every transaction. The tables below give the supplier of each
field in [`Specie.Block.BlockComposition.validBlock_scaffold`](../Specie/Block/BlockComposition.lean).
If this page and the source disagree, the source is right.

Abbreviations:

- `V`: the parent context, `ValidParent` (assumed)
- `N`: the node's native checks, `NativeChecks` (assumed)
- `C`: the component proofs, `ComponentProofs`, which include `ModPremises` (assumed; see
  [`ModPremises`](modpremises.md))
- `K`: the cryptographic assumptions
- `NB`: the `NativeBridge` input (see below)
- `U`: `slot_facts_derived`, derived from `C`, `K`, `N`, `V` and the other scaffold inputs

A field supplied by a derivation theorem still rests on the assumed bundles its inputs come from.

For K=32, [`BatchBridge.nativeBridge_of_wire_run`](../Specie/Block/BatchBridge.lean) supplies all
three fields of `NB` from a successful run on the placed release tail, the matching parent and body,
and equality of the resulting bridge root with the header. Each batch is checked against the registry
after the transactions execute, so a registration and lock can fund a withdrawal in the same block.
Verification of the foreign proof remains an input. For the identity and single-operation fixtures,
[`bridge_of_evidence`](../Specie/Block/BridgeDispatch.lean) also supplies `NB` from the circuit
evidence.

## Block fields

| `ValidBlock` field | Supplier |
|---|---|
| `chain` | `V.chain` |
| `covered` | `V.covered` |
| `parent_body` | `V.parent_body` |
| `parent_parses` | `V.parent_parses` |
| `parent_state` | `V.parent_state` |
| `parent_ring` | `V.parent_ring` |
| `parent_bridge` | `V.parent_bridge` |
| `height` | `N.height` |
| `prev` | `N.prev` |
| `version` | `N.version` |
| `pow` | `N.pow` |
| `difficulty` | `N.difficulty` |
| `time` | `N.time` |
| `base_fee` | `V.base_fee` |
| `parses` | `N.parses` |
| `payload` | `N.payload` |
| `size` | `N.size` |
| `capacity` | `N.capacity` |
| `cb_count` | Derived by `cb_count_derived` from the ring and coinbase link |
| `cb_amounts` | Derived by `cb_amounts_derived` from coinbase amount words |
| `cb_emission` | Derived by `cb_emission_derived` from the accumulator gates, formula premises, transaction security-fee sum and sum of the individual release fees |
| `cb_salt` | Derived by `cb_salt_derived` from coinbase salt gates and formula premises |
| `cb_leaves` | `K.no_zero_coinbase` |
| `matured_from_ring` | Derived by `matured_from_ring_derived` using ring welds, historical coins and materialization assumptions |
| `ring` | Definitional equality for `ringNext` and `RingModel.ringStepM` |
| `ring_root` | `ring_root_next`, using `N.ring_root` |
| `txs` | The `ValidTx` constructor below, for each body transaction |
| `no_reuse` | `U.no_reuse` |
| `no_double_write` | `U.no_double_write` |
| `inserts_empty` | `inserts_empty_derived` and `U.written_not_consumed` |
| `releases` | `NB.releases` |
| `release_height` | `N.release_height` |
| `release_amounts` | `N.release_amounts` |
| `bridge` | `NB.bridge` |
| `bridge_root` | `NB.bridge_root` |
| `next_state` | Definitional equality for `Specie.Protocol.ExecLink.nextState` |
| `state_root` | `Specie.Machines.TxToState.block_roots_to_header`, `next_root_derived` and `K.tree_is_merkle` |
| `execution_root` | `N.execution_root` |
| `bridge_count` | `N.bridge_ops`, transported by `BridgeShape.wire_bridge_count` |
| `bridge_position` | `bridge_tx_suffix_derived` |

`cb_emission` covers emission, security fees and release fees.
[`Specie.Block.SecFeeBody.hsecsum_body`](../Specie/Block/SecFeeBody.lean) supplies the security-fee
sum from the trace. `BlockComposition.release_fee_total_derived` supplies the release-fee sum, using
the inclusion-height schedule on each gross withdrawal: `ReleaseFeeBody.fee_total_of_body` identifies
the release accumulator with the sum over authenticated gross amounts, and
`ReleaseFeeSegments.local_fee` supplies each release's term.

`base_fee` comes from `V.base_fee`. The extracted AIR also contains the base-fee rule, but the
scaffold does not use it for this field.

## Transaction fields

`tx_econ_derived` combines component facts with the node's checks of the signed transaction head
(`N.head_rules`), so its results are not purely AIR-derived.

| `ValidTx` field | Supplier |
|---|---|
| `n_in` | `tx_econ_derived` (`hnin`) |
| `n_out` | `n_out_match` combines `tx_econ_derived` for spends with `bridge_nout_derived` for locks and registrations |
| `expiry` | `N.head_rules` for the lower bound; `tx_econ_derived` for the height bound |
| `amounts` | `tx_econ_derived`: trace amount bounds and `N.head_rules` for signed head fields |
| `floor` | `tx_econ_derived` |
| `slots_in_range` | Input/output segment facts and `Specie.Protocol.ExecLink.slot_in_range`, using the capacity pin |
| `inputs_exist` | `input_exists_of_delete` for each mapped input |
| `inputs_distinct` | `Specie.Protocol.ExecLink.inputs_nodup_of_no_reuse` from `U.no_reuse` |
| `authorized` | `N.wire_sig` for the signature carried by each decoded input |
| `outputs_empty` | `output_empty_of_insert` for the parent state and `output_running_empty` for the running state |
| `outputs_nonzero` | `K.no_zero_output` |
| `outputs_distinct` | `Specie.Protocol.ExecLink.outputs_nodup_of_no_double_write` from `U.no_double_write` |
| `conservation` | `tx_econ_derived` for each transaction kind |
| `fee_ceiling` | `tx_econ_derived`, using `N.head_rules` on the signed wire head |
| `lock_amount` | `tx_econ_derived` for locks; its collision conversion also uses `N.lock_amount` |
| `lock_chain` | `N.lock_chain` |
| `lock_commitment` | `K.no_zero_mint` |
| `register_chain` | `N.register_chain` |

`fee_ceiling` bounds the realized fee plus the security fee by `feeMax`. `authorized` rests on the
node's check of the wire signature, `N.wire_sig`.

## Inputs of the concrete endpoint

[`Specie.Block.ConcreteBlock.validBlock_from_field_events_at_concrete_pow`](../Specie/Block/ConcreteBlock.lean)
instantiates the proof-of-work, bridge-transition and signature predicates, and concludes `ValidBlock`
together with the bridge and ring invariants and the registration envelope. It takes:

| Interface | Inputs |
|---|---|
| Circuit and native context | `C` (including `ModPremises`), `N`, `V`, `I : BridgeInv`, `BE : BridgeEvidence`, `F : ProtocolFormulas`, `coins`, `inv : RingInv` |
| Signature and layout evidence | `ME`, `MC`, `MP`, `MS`, `MF`, `MK`, `Bk`, `G`, `SL`, `WL`, `hchidx`, `sig_perm_blocks`, `signed`, `no_forgery`, `NI` |
| Model identifications and pins | `same_hash`, `same_txMessage`, `tree_is_merkle`, `hsegs2`, `hcap`, `hamax`, `hmaxio`, `hfloor`, `hdom`, `hlast`, `hda : DomainAgrees`, `hregfee`, `hmaxcb`, `hmint`, `hffee` |
| Collision and history conditions | `no_leaf_field`, `no_commit_field`, `no_out_commit_field`, `no_zero_commit`, `no_zero_release`, `no_zero_output`, `no_zero_coinbase`, `no_zero_mint`, `Mat`, `hsalt`, `hst`, `RA`, `NE`, `RE`, `NM`, `HC` |

`Mat` is `MaturedMaterialized`, `HC` is the canonical historical-coin invariant, and the collision
exclusions are scoped hypotheses. The model parameters `Q`, `H`, `BV` and `base`, and the inputs
`ctx`, `st`, `hdr` and `body`, stand for the production objects; no theorem here relates
`NativeChecks` or `ValidParent` to the node's code.

## Differences from production

- `ValidBlock.release_amounts` checks both gross caps, the price at the inclusion height and the net
  floor.
- `bridge_count` bounds locks, registrations and releases together, and `bridge_position` requires
  the bridge transactions to form a suffix.
- `AcceptsNow`, the bound on a block's timestamp against network time, is a separate predicate and
  not part of `ValidBlock`.
