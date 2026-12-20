# Normative verifier profile says the release D_release dummy table has 2 rows (legacy single-burn); the code derives D_release from a 32-row table

**Severity**: Info
**Impact**: The normative verifier profile gives the wrong derivation for PI[49:57] of the release wrapper. An independent verifier, or a registrant building a release wrapper from the profile, that recomputes D_release from the profile's `dummy_table` gets a value no node accepts. No node/circuit verdict disagreement follows today, because node and fold both compute D_release from code and pin the literal `d_release` values.
**Validation Status**: Plausible
**Location**: `docs/spec/verifier-profile.json:113-117` (`release.dummy_table`); code `prover/fold/specie-fold/src/pipeline.rs:563-575` (`batch_release_preproc_commitment`, `BATCH_BURN_ROWS`), `prover/validity/src/bridge_verify.rs:109` (`BATCH_BURN_ROWS = 32`), legacy `prover/fold/specie-fold/src/pipeline.rs:430-446` (`BURN_ROWS = 2`, `derive_release_preproc_commitment`); regeneration `docs/spec/tools/refresh_verifier_profile.py:172-174` (rewrites `degree_bits`, `wrapper_public_inputs`, `d_release`, but not `dummy_table`); spec `docs/spec/specie-data-structures-spec.tex:692-705`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#release-pi-vector-layout-agreement`
**Violates security property:** `security-properties.md#release-pi-vector-layout-agreement` ("the release statement and wrapper public-input count and layout are the same in the native release verifier, the aggregate's in-circuit release verification and the normative artifacts that designate them"). PI[49:57] is the D_release suffix of that layout. This is a verification gap in a normative artifact, with no current verdict split.
**In scope of audit?** Yes. The scope lists "generated constants and verifier profiles, where drift can hide or cause a disagreement". Failure mode: "Normative artifacts disagree with code on a value that changes verification".

## Description
The 57-element release wrapper vector is 49 statement elements followed by the 8-element D_release suffix. D_release is the PCS commitment of an all-zero, one-column preprocessed table. Both verifiers pin PI[49:57] to it:
- natively in `vk::verify_batch_burn_wrap` (`vk.rs:205-220`);
- in-circuit in `bridge_block_uniform_circuit` (`pipeline.rs:878-881`).

Both call `batch_release_preproc_commitment()`, which commits a `BATCH_BURN_ROWS = 32`-row zero column.

The normative profile `docs/spec/verifier-profile.json` describes that table as:

```json
"dummy_table": {
  "rows": 2,
  "columns": 1,
  "entries": "all zero"
},
```

Two rows is `BURN_ROWS = 2` from the retired single-burn lane (`release_preproc_commitment`, `pipeline.rs:430-446`), not the batch lane. The spec text agrees with the code, not the JSON: "an all-zero column of the inner trace's height" (`specie-data-structures-spec.tex:692`). The batch inner trace height is 32.

`refresh_verifier_profile.py` rewrites the literal `d_release`, `degree_bits` and `wrapper_public_inputs` from the exporter but never writes `dummy_table`. The stale description therefore survives the pending rebake.

## Attack Scenario and Steps
There is no attack on the node. The failure is in artifact consumers:
1. A second verifier implementation, or a registrant tool, reads the profile and derives D_release from `dummy_table` (2 rows × 1 column, zeros) instead of copying the literal `d_release`.
2. It gets the legacy 2-row commitment, which differs from the pinned 32-row value.
3. Its verifier, or the wrapper the registrant builds, disagrees with every node on PI[49:57]. Either the tool rejects all valid release proofs, or the registrant's releases are condemned (`PiUnbound`) on every node.

**Attack Requirements and Assumptions:**
- A consumer has to derive D_release from the description rather than use the literal value. In-repo code never reads `dummy_table`; a `grep` finds no consumer.
- The literal `d_release` in the same file is the authoritative value. The node checks it at startup against the linked library (`CheckReleaseProfilePin`).

## Impact on Users
No node or circuit verdict changes today. The normative description of how PI[49:57] is derived is wrong. This is the same kind of legacy single-burn residue as `issues/plausible/conformance-release-envelope-dims-stale-legacy-84-215-vs-source-57.md`, but in a different artifact and field that the regeneration tooling also does not refresh.

## Technical Details / Code Analysis
`prover/fold/specie-fold/src/pipeline.rs:563-575`:
```rust
pub const BATCH_BURN_ROWS: usize = specie_prover::bridge_verify::BATCH_BURN_ROWS;

pub fn batch_release_preproc_commitment() -> [KoalaBear; 8] {
    ...
        let domain = <Pcs2 as Pcs<Challenge2, Challenger2>>::natural_domain_for_degree(pcs, BATCH_BURN_ROWS);
        let dummy = RowMajorMatrix::new(vec![KoalaBear::zero(); BATCH_BURN_ROWS], 1);
```
`prover/validity/src/bridge_verify.rs:109`: `pub const BATCH_BURN_ROWS: usize = 32;`

Legacy `prover/fold/specie-fold/src/pipeline.rs:430, 442-443`: `pub const BURN_ROWS: usize = 2;` … `natural_domain_for_degree(pcs, BURN_ROWS)`.

Exporter `prover/fold/specie-fold/src/bin/export_verifier_profile.rs:45-50` emits `d_release` from `batch_release_preproc_commitment()`. `refresh_verifier_profile.py:172-174` copies only `degree_bits`, `wrapper_public_inputs` and `d_release` into `release`; `dummy_table` is hand-maintained.

## Reproduction
None (no toolchain). To confirm: compute the commitment of a 2-row zero column under `make_config2()` in production FRI mode and show it differs from `verifier-profile.json` `d_release`. Computing the 32-row commitment should reproduce the pinned values.

## Recommendations
Set `dummy_table.rows` to 32 (`BATCH_BURN_ROWS`), or drop the field. Have `refresh_verifier_profile.py` emit it from the exporter (add `BATCH_BURN_ROWS` to the exporter's JSON line) so it cannot drift again.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
