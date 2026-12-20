# Normative conformance export and generated constants give release envelope dimensions 84 PIs / width 215 (legacy single-burn); the source generator and the spec give 57 PIs / width 936

**Severity**: Low
**Impact**: The normative artifacts that say what release statement a registrant's verifier must have (`release_num_pis`, `release_trace_width`) describe the retired single-burn layout. The code and spec use a different layout. A registrant, relayer or second implementation that builds to the normative export produces release proofs every node rejects, and the export fails its own regeneration gate. No node/circuit verdict disagreement follows today, because no production code reads these values.
**Validation Status**: Plausible
**Location**: `conformance/consensus_constants.json:143-150`; `conformance/registration_kats.json:6`; `node/src/consensus/consensus_constants.h:96-97` (generated); `docs/spec/generated/profile-consts.tex:6-7`; generator `prover/validity/src/bin/gen_conformance.rs:204-205, 276-277` and `prover/validity/src/bridge_register.rs:199-206`; source values `prover/validity/src/bridge_verify.rs:140-153, 58-63, 377-384`; spec `docs/spec/specie-data-structures-spec.tex:901-904, 935`; manifest `docs/spec/spec-artifacts.json:237`; only consumer `node/test/unit/consensus/bridge_register_gate_tests.cpp:90-91`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#mirror-and-reference-faithfulness/conformance-vectors-and-generated-constants`
**Violates security property:** `security-properties.md#mirror-and-reference-faithfulness/conformance-vectors-and-generated-constants` ("conformance vectors, generated constants and spec tables have a single source of truth consistent with node, circuit and documentation")
**In scope of audit?** Yes. The scope lists "`conformance/` vectors, generated constants and verifier profiles, where drift can hide or cause a disagreement". Failure mode: "Release public-input count or layout differs between normative artifacts (conformance KATs, spec-artifact manifest, generated macros), the verifier profile and the code (statement vs wrapper count)".

## Description
The registration envelope is described by two numbers: `release_trace_width` and `release_num_pis`. `docs/spec/spec-artifacts.json:237` declares them **normative** in `conformance/registration_kats.json`: "supported_envelope_versions, release_trace_width and release_num_pis normative".

The in-tree generator writes them from the batch release statement:
- `gen_conformance.rs:276-277`: `erw = bridge_verify::BATCH_WIDTH`, `ern = bridge_verify::BATCH_WRAP_NUM_PIS`.
- `bridge_register.rs:204-205` uses the same two constants for `registration_kats.json`.

Their values in the current source:
- `bridge_verify.rs:58-63`: `BATCH_NUM_PIS = 4*N2 + 1 = 49` and `BATCH_WRAP_NUM_PIS = BATCH_NUM_PIS + 8 = 57` (`N2 = 12`, `poseidon2_w24.rs:23`).
- `bridge_verify.rs:140-153`: `BATCH_WIDTH = BB_F_NF + PB2 = 721 + 215 = 936`.

The committed artifacts carry different numbers:
- `conformance/consensus_constants.json`: `"release_trace_width": 215, "release_num_pis": 84`.
- `conformance/registration_kats.json:6`: `{ "release_trace_width": 215, "release_num_pis": 84, ... }`.
- Generated from those: `consensus_constants.h:96-97` `ENV_RELEASE_TRACE_WIDTH = 215`, `ENV_RELEASE_NUM_PIS = 84`, and `profile-consts.tex` `\valReleaseTraceWidth{215}`, `\valReleaseNumPis{84}`.

84 and 215 match the retired single-burn layout: `NUM_PIS = 7 * N2 = 84` (`bridge_verify.rs:384`) and one permutation block, `PB2 = 215`.

The spec text uses 57. `specie-data-structures-spec.tex:901` says the wrapper PI count is "$57$", and line 935 says each batch release proof exposes "the $57$ public inputs of Def. release". The production verifier also uses 57: `verify_batch_burn_wrap` requires `PI count == BATCH_WRAP_NUM_PIS`, and `verifier-profile.json:111` has `"wrapper_public_inputs": 57`.

The one check that reads the exported values compares the JSON with the header generated from that same JSON (`bridge_register_gate_tests.cpp:90-91`), so it cannot see the drift. `gen_spec_artifacts.py:136` only checks that `registration_kats.json` and `consensus_constants.json` agree with each other. Both are stale together, so that check passes too (guide §8: values checked against each other, with no member tied to the authoritative source).

## Attack Scenario and Steps
This is a reference-drift finding, not an exploit:
1. A bridge registrant or an independent implementation reads the normative export and builds a release statement with 84 public inputs and trace width 215.
2. Every node's release screen (`verify_batch_burn_wrap`) requires 57 PIs and rejects the proofs with `BadReleaseProof`. The aggregate's in-circuit verifier is fixed at the 57-PI shape.
3. Node and circuit reject alike, so there is no disagreement. The harm is that the normative artifact points implementers at a statement both sides reject. The agreement evidence these artifacts are cited for (the KAT consumers and the spec macros) does not reflect the code.

**Attack Requirements and Assumptions:**
- None for the drift. It is present in the committed tree.
- `ci/conformance.sh` step 1 regenerates and diffs the export. Run on this tree, it should fail. The committed export therefore predates the source. It may be swept up by the pending rebake, but these values are not among the recursion-profile values (23/59/62) recorded as known.

## Impact on Users
Integrators following the normative export build releases that never verify. The spec table macros, if used, would publish the wrong dimensions. The C++ `ENV_*` constants exist only for a self-comparing test, so this drift has no current effect on any verdict.

## Technical Details / Code Analysis
`prover/validity/src/bridge_verify.rs:58-63`:
```rust
pub const BATCH_PI_COUNT: usize = 4 * N2;
pub const BATCH_NUM_PIS: usize = 4 * N2 + 1;
pub const BATCH_WRAP_NUM_PIS: usize = BATCH_NUM_PIS + 8;
```
`prover/validity/src/bin/gen_conformance.rs:276-277`:
```rust
        erw = specie_prover::bridge_verify::BATCH_WIDTH as u32,
        ern = specie_prover::bridge_verify::BATCH_WRAP_NUM_PIS as u32,
```
`conformance/consensus_constants.json` (committed):
```json
"envelope_conformance": { "supported_envelope_versions": [1],
  "release_trace_width": 215, "release_num_pis": 84, ... }
```
`node/test/unit/consensus/bridge_register_gate_tests.cpp:90-91` (the only consumer) compares the JSON with `specie::consensus::ENV_RELEASE_*`, which is generated from the same JSON.

## Reproduction
None run (no cargo in this container). To confirm, run `ci/conformance.sh` or `ci/constants_equivalence.sh` on the tree: step 1 should report `consensus_constants.json` and `registration_kats.json` as stale with 936/57. Alternatively, evaluate the constant expressions above by hand, as done here.

## Recommendations
- Regenerate the export, then `consensus_constants.h` and `profile-consts.tex`.
- Make the consumer test compare against `bridge_verify::BATCH_WRAP_NUM_PIS` / `BATCH_WIDTH` (through the Rust test), or against the spec's 57, rather than against the generated header.
- Use `\valReleaseNumPis` in the spec text in place of the literal 57, so `spec_lint` ties the prose to the export.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
