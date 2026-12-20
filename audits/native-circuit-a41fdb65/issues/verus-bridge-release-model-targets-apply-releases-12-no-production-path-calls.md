# Verus `bridge_release` model and its diff test cover `apply_releases_12`, which no production node or fold path calls, while the README names production callers

**Severity**: Info
**Impact**: No verdict disagreement is shown. The Verus "verified model" and differential test cited for release application (`rule:bridgein`, `rule:releaseheight`, `rule:transition`) establish properties of a Rust reference function that neither the node nor the prover runs. The prover applies releases with its own inline debit and nullifier code, and the node uses C++. Their README says production callers (`tx_wire`, `screen`) enforce the model's preconditions. Neither calls it. A drift in the fold's real release application would get past this evidence.
**Validation Status**: Plausible
**Location**: `formal/verus/bridge_release/README.md:1-20` and `formal/verus/README.md:25,43`; `prover/validity/src/bridge_release.rs:38-91` (`apply_releases_12`); `prover/fold/specie-fold/src/vk.rs:227-283` (`verify_and_apply_wrap_release`, the only non-test caller, itself uncalled); `prover/fold/specie-fold/src/screen.rs:13` (import only); production release application in `prover/fold/specie-fold/src/prove.rs:670,1345` (`reg.debit(&rel.chain_id, rel.gross)`)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#mirror-and-reference-faithfulness/agreement-evidence-establishes-what-it-is-cited-for/evidence-targets-the-production-artifact` (line 199)
**Violates security property:** `security-properties.md#mirror-and-reference-faithfulness/agreement-evidence-establishes-what-it-is-cited-for/evidence-targets-the-production-artifact` (line 199): "verification and model results are established for the production node and circuit code, not ... only the Rust reference". This is a verification gap.
**In scope of audit?** Yes. The scope covers "components that claim to mirror one side (the Lean `formal/` model, ...)" and the evidence cited for agreement.

## Description

`formal/verus/bridge_release/README.md` presents a verified model of "`prover/validity/src/bridge_release.rs::apply_releases_12` (`rule:bridgein`, `rule:releaseheight`, `rule:transition`)". It proves ramp no-op, exact acceptance, atomic rollback and reserve conservation. It links the model to "production" through SHA-256 pins (they currently match: `bridge_release.rs` `3b4905b8…`, `state_machine.rs` `afa64d4c…`) and through `diff_tests::diff_12_bridge_release`, which runs the real `apply_releases_12`. It then says:

> Production `apply_releases_12` ... calls `slot.1.checked_add(r.amount).expect(...)` ... Panic-freedom of production `apply_releases_12` therefore depends on callers (`tx_wire`, `screen`) enforcing those bounds first.

A grep of the non-test tree gives these callers of `apply_releases_12`:
- `prover/fold/specie-fold/src/vk.rs:276`, inside `verify_and_apply_wrap_release`. That function has no non-test callers: `screen.rs:13` imports it but never calls it. Only `tests/burn_wrap_shape.rs` uses it. It also implements the retired flat fee (`net = r.amount - F_FEE`, `vk.rs:273`).
- `bridge_release.rs:120,152`: the KAT generator (`kat_json_12`), which writes `conformance/bridge_release_kats.json`.
- `node/test/equivalence/diff_consensus/rust_shim`: test-only.

Neither `tx_wire` nor `screen` calls it. The production fold applies releases inline (`prove.rs:670`, `prove.rs:1345`: `reg.debit(&rel.chain_id, rel.gross)`) and through the bridge-block AIR. The node applies them in C++ (`chainstate/bridge_state.cpp`). So the Verus result and `diff_12` cover a Rust reference function only. The README states the opposite.

This is a separate artifact from the already-filed legacy-twin issues (Lean release-accept gate, body decoder, fold weld). It is the same pattern.

## Attack Scenario and Steps

There is no direct attack. The concern is change control:
1. A maintainer changes the fold's inline release application in `prove.rs` (for example debit order, per-chain aggregation or nullifier-insert ordering), or the bridge-block AIR's equivalent.
2. The Verus suite and `diff_12_bridge_release` still pass, because `apply_releases_12` is unchanged.
3. Reviewers relying on the README's "production apply_releases_12" and "callers (`tx_wire`, `screen`)" believe release-application atomicity and conservation are verified for the prover. They are not.

**Attack Requirements and Assumptions:**
- No attacker capability. Assurance gap only.

## Impact on Users

None today. The verified properties (atomic rollback, conservation, exact acceptance) are not established for the code that decides which release blocks the fold accepts. The only native/circuit agreement evidence for release application is the C++ vectors (`check_bridge_release_kats.cpp` against `bridge_release_kats.json`, which `apply_releases_12` generates) and whatever fold tests exist.

## Technical Details / Code Analysis

`prover/fold/specie-fold/src/vk.rs:227-283` (abridged):
```rust
pub fn verify_and_apply_wrap_release( ... ) -> Result<(), WrapReleaseError> {
    ...
    let net = r.amount - specie_prover::state_machine::F_FEE;
    let post_ramp_h = specie_prover::state_machine::AGG_LAG + 1;
    specie_prover::bridge_release::apply_releases_12(c, registry, nullifier, &[ ... ], post_ramp_h)
        .map_err(|_| WrapReleaseError::Apply)?;
```
`prover/fold/specie-fold/src/screen.rs:13`: `use crate::vk::{..., verify_and_apply_wrap_release, ...};`. There is no call in `screen.rs`.

`prover/fold/specie-fold/src/prove.rs:670`: `reg.debit(&rel.chain_id, rel.gross).ok()?;`. `prove.rs:1345`: `self.reg.debit(&r.chain_id, r.gross).ok()?;`. These are production release application, independent of `apply_releases_12`.

## Reproduction

Static: `grep -rn apply_releases_12 --include=*.rs prover node | grep -v /tests/` lists only `vk.rs:276`, `bridge_release.rs` (its definition and the KAT generator) and the `diff_consensus` shim. `grep -n verify_and_apply_wrap_release prover/fold/specie-fold/src/screen.rs` finds only the import. To confirm dynamically: delete `verify_and_apply_wrap_release` and its import, then build `specie-fold --lib --bin specie-proverd` without tests. It should compile.

## Recommendations

- Correct the README: say that `apply_releases_12` is a reference and KAT-generator function, not on the node or fold path.
- Either point the Verus model and differential at the production release application (`prove.rs` debit and nullifier path), or remove `verify_and_apply_wrap_release` and the import so the dead legacy route cannot be mistaken for production.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
