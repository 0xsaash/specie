# Formal and differential body-decoder assurance covers the legacy net-release decoder, not the batch decoder the fold runs

**Severity**: Info
**Impact**: The Lean/Aeneas "Rust decoder correspondence" and the twin differential test vouch for a block-body decoder the prover never runs. A disagreement between the node's body parse and the fold's real parse (`deserialize_producer_body_batch_v2`) would get past both checks, and anyone reading the attestation as covering production would be wrong.
**Validation Status**: Plausible
**Location**: `formal/wire/README.md`, `formal/wire/wire_rec_patch.py`, `formal/wire/twin_differential.rs`, `formal/Specie/Block/BodyWireDecode.lean`, `formal/verus/tx_wire/tx_wire_verus.rs`; production decoder `prover/validity/src/tx_wire.rs:833-872` (`deserialize_producer_body_batch_v2`), used by `prover/fold/specie-fold/src/prove.rs:274-276` and `fold_core.rs:371-372, 775-776`
**Found by agent:** sub-property-auditor, batch = security-properties.md "Block body interpretation agreement" children (lines 53-56)
**Violates security property:** `security-properties.md#block-body-interpretation-agreement/exact-canonical-body-parse` (line 53). This is a verification gap in the mirror components the scope names ("components that claim to mirror one side (the Lean `formal/` model ...)").
**In scope of audit?** Yes

## Description
`formal/wire/README.md` says the track "proves that the Rust block-body decoder, `tx_wire::deserialize_producer_body_with_releases_and_witnesses_v2` ... agrees with the Lean model's decoder `decodeBody`". `twin_differential.rs` calls the same function "the production decoder". The fold does not use it. Every fold path parses the body with `deserialize_producer_body_batch_v2`:

- `prove.rs:274-276` (`parse_block_body`)
- `fold_core.rs:371-372` (`build_real_bridge_aggregate`)
- `fold_core.rs:775-776` (release self-certification screen)

The two decoders accept different grammars:

| Rule | legacy `..._with_releases_and_witnesses_v2` (formal target) | production `..._batch_v2` (fold) / C++ `DeserializeBlockBody`, `DeserializeProducerBody` |
|---|---|---|
| Coinbase count | not checked: `n_cb` 0..255 accepted (`tx_wire.rs:771-777`) | `1 <= n_cb <= MAXCB` (`tx_wire.rs:839-840`; `transaction.cpp:628`; `producer_body.hpp:100`) |
| Release record | `net` amount, `net <= A_MAX - F_FEE` (`parse_releases`, `tx_wire.rs:683-701`) | `gross` amount, `gross <= MAX_RELEASE_AMOUNT` (`tx_wire.rs:860-868`; `transaction.cpp:708`) |
| Witness section | one witness per release (`witnesses.len() == releases.len()`), no `b_cnt`, up to `MAX_BRIDGE_PROOFS` witnesses (`tx_wire.rs:728-744, 797`) | `1..=MAX_RELEASE_BATCHES` batches, each with `b_cnt in [1, 32]`, and `sum(b_cnt) == n_rel` (`deserialize_batch_witnesses`, `tx_wire.rs:528-568`; `transaction.cpp:714-755`) |

The Lean model follows the legacy grammar. `BodyWireDecode.lean` derives "the release/witness count pairing" `d.releases.length = d.witnesses.length` (lines 214-221, 580). Its item count `(if d.coinbase.isEmpty then 0 else 1) + ...` (line 261) allows an empty coinbase. The Verus harness (`tx_wire_verus.rs`) proves canonicity and injectivity for `parse_releases` and `parse_release_witnesses` (the legacy tail parsers). It does not cover `deserialize_releases_gross` or `deserialize_batch_witnesses`. Even for the legacy decoder, the README says the tail grammar is "identified with the model's by assumption, not verified".

## Attack Scenario and Steps
No direct exploit. This is an assurance gap. Here is a scenario it would hide:
1. A later change makes `deserialize_producer_body_batch_v2` and the C++ `ReadBridgeInSections` disagree, for example on the `b_cnt` partition, the gross bound or the witness count bound.
2. Bodies the node accepts then fail to parse in the fold (a completeness halt), or the two sides assign releases to different batches.
3. `ci/check_wire_attestation.sh`, the Kani twin harnesses and `twin_differential.sh` all still pass, because none of them runs the batch decoder.

**Attack Requirements and Assumptions:**
- Requires a future divergence in the production batch decoder. Today's code agrees (see the run log for this batch).
- No attacker capability beyond normal block production.

## Impact on Users
None today. The risk is false assurance: reviewers and release processes that treat the "Rust decoder correspondence" attestation as covering the prover's body parse are relying on a decoder that is not on the proving path.

## Technical Details / Code Analysis
`formal/wire/README.md` lines 1-6:
```
This track proves that the Rust block-body decoder,
`tx_wire::deserialize_producer_body_with_releases_and_witnesses_v2` in
`prover/validity/src/tx_wire.rs`, agrees with the Lean model's decoder `decodeBody`
```
`formal/wire/twin_differential.rs` lines 1-2:
```
// Differential test: the recursive twin `producer_body_v2_rec` against the production decoder
// `deserialize_producer_body_with_releases_and_witnesses_v2`, on whole block bodies.
```
`prover/fold/specie-fold/src/prove.rs` lines 274-276 (the decoder the fold actually runs):
```rust
        let (_coinbase_total, coinbase, matured_slots, txs, releases, batch_witnesses) =
            specie_prover::tx_wire::deserialize_producer_body_batch_v2(body)
                .ok_or(BodyParseError::WireDecode)?;
```
`prover/validity/src/tx_wire.rs` lines 769-778 (legacy decoder, no coinbase-count bound):
```rust
    let emission = c.u64().ok()?;
    if emission > (crate::state_machine::MAXCB as u64) * A_MAX { return None; }
    let n_cb = c.u8().ok()? as usize;
    let mut coinbase = Vec::with_capacity(n_cb);
    for _ in 0..n_cb {
```
A grep over `prover/`, `relayer/`, `wallet/` and `miner/` finds `deserialize_producer_body_with_releases_and_witnesses_v2` called only from `formal/wire/twin_differential.rs` and the legacy wrappers inside `tx_wire.rs`. No production caller exists.

## Reproduction
None (no toolchain in this container). To confirm: run `formal/wire/twin_differential.sh` on a batch-format body (two releases under one batch with `b_cnt = 2`). The legacy decoder rejects it because it parses `b_cnt` as `proof_len`, or the witness count does not equal the release count. `deserialize_producer_body_batch_v2` and the C++ `DeserializeProducerBody` accept it. This shows the attested decoder and the production decoder accept different sets.

## Recommendations
Point the twin, the Kani harnesses, the Aeneas translation and the Lean `decodeBody` at `deserialize_producer_body_batch_v2`, with the gross release record and `b_cnt` partition grammar. Add a differential that compares it with the node's `DeserializeProducerBody`/`DeserializeBlockBody` on the same corpus. Remove the legacy `*_with_releases*` and `parse_release_witnesses` decoders, or mark them clearly as non-production.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
