# Bridge-proof size limits are hand-maintained in four places outside `consensus_constants.json`; the release VK cap has no C++-to-prover tie

**Severity**: Info
**Impact**: Two consensus parse limits, the release proof cap (512 KiB) and the release VK cap (256 KiB), have no single source of truth. The proof cap is held together by a regex source guard. The VK cap's C++ copy and the prover's `tx_wire` copy are not compared by anything. If they drift, a body the node accepts would fail the prover's parse: a completeness gap, or the reverse. No drift exists today: all copies are `1 << 19` and `1 << 18`.
**Validation Status**: Plausible
**Location**: `node/src/tx/transaction.hpp:168-170`; `node/src/tx/transaction.cpp:729-740`; `node/src/tx/release_batch.hpp:38-46`; `prover/validity/src/tx_wire.rs:710-713, 545-550, 623-628, 734-737`; `prover/fold/specie-fold/src/vk.rs:130-134`; `relayer/src/wire.rs:15-18, 160-165`; `ci/prover_checks/test_source_guards.py:296-313`; `docs/spec/tools/gen_spec_artifacts.py:146-147`; `conformance/consensus_constants.json` (no entry)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#mirror-and-reference-faithfulness/conformance-vectors-and-generated-constants`
**Violates security property:** `security-properties.md#mirror-and-reference-faithfulness/conformance-vectors-and-generated-constants` ("generated constants and spec tables have a single source of truth consistent with node, circuit and documentation (including bridge-proof limits ...)"). This is hint-quality fragility, not a current mismatch.
**In scope of audit?** Yes. Body size limits feed both sides' parsers (scope: "block body encoding"; "generated constants").

## Description
Copies of the limits:
| Copy | Proof cap | VK cap | Used for |
|---|---|---|---|
| C++ `transaction.hpp:169-170` | `1u << 19` | `1u << 18` | `ReadBridgeInSections` (node body parse, `transaction.cpp:729, 738`), `release_batch.cpp` |
| Rust `tx_wire.rs:711-713` | `1 << 19` | `1 << 18` | prover body parse `deserialize_producer_body_batch_v2`, `deserialize_batch_witnesses` |
| Fold `vk.rs:131-134` | `1 << 19` (`MAX_WRAP_PROOF_BYTES`) | `1 << 18` (`MAX_WRAP_VK_BYTES`) | node-linked release screen `deserialize_wrap_proof`, VK decode |
| Relayer `wire.rs:15-18` | `1 << 19` | `1 << 18` | relayer encoding |
| Spec `profile-consts.tex` | 524288 | 262144 | generated from the `tx_wire.rs` literal by regex |

Ties that exist:
- **Proof cap.** `test_source_guards.py:296-310` regex-extracts the shift from C++, `vk.rs`, `tx_wire.rs` and the relayer and requires one value.
- **C++ VK cap, indirectly.** `release_batch.hpp:46` `static_assert(MAX_RELEASE_BATCH_WIRE_BYTES == 791548u)`. That sum includes `MAX_RELEASE_PROOF_BYTES + MAX_RELEASE_VK_BYTES`, so with the proof cap fixed the C++ VK cap is pinned to `2^18`. This ties C++ to a relayer-spec literal, not to the prover.
- **Relayer VK cap.** `relayer/src/wire.rs:162-163` asserts `MAX_RELEASE_VK_BYTES == tx_wire::MAX_RELEASE_VK_BYTES` (a relayer test).
- **Missing.** Nothing compares `tx_wire::MAX_RELEASE_VK_BYTES` or `vk::MAX_WRAP_VK_BYTES` with the C++ VK cap. The source guard's `expected_wire_cap` uses a literal `(1 << 18)` and checks only the fuzz script.

Neither limit is in `conformance/consensus_constants.json`, which the conformance README calls the source of "consensus numeric values". So `ci/constants_equivalence.sh` does not cover them, and `parse_boundary_kats.json` has no proof or VK size boundary vector shared by both parsers. The C++ boundary test (`parse_boundary_kat_tests.cpp:245-249`) uses the C++ constant, so it is self-referential.

Drift consequences (guide §8, which copy is authoritative):
- If `tx_wire` VK cap < C++ VK cap: the node parses and accepts a body whose VK length falls between the two, provided `vk.rs` admits it. The prover's `deserialize_producer_body_batch_v2` returns `WireDecode`, and the fold cannot prove a node-valid block. That is a completeness gap that halts coverage.
- If `tx_wire` VK cap > C++ VK cap: harmless. The node rejects at parse first.
- A drift in `vk.rs` alone gives a native `BadReleaseProof`, consistent with no proof, so no disagreement.

## Attack Scenario and Steps
Only after a one-sided edit (for example, raising `tx_wire::MAX_RELEASE_VK_BYTES` or lowering it relative to C++):
1. A registrant designates a release VK of length L between the two caps. Registrants choose verifying keys.
2. A release block carrying it passes native parse and the release screen.
3. The prover rejects the body at parse. With `-aggproof` enforced, coverage stalls at that block.

**Attack Requirements and Assumptions:**
- A maintainer drift. Today all copies are equal.

## Impact on Users
None today. The tree's main consensus-constant equivalence gate does not cover these limits.

## Technical Details / Code Analysis
`node/src/tx/transaction.hpp:168-170`:
```cpp
// Matches prover/fold/specie-fold/src/vk.rs MAX_WRAP_PROOF_BYTES (512 KiB).
inline constexpr size_t MAX_RELEASE_PROOF_BYTES = 1u << 19;
inline constexpr size_t MAX_RELEASE_VK_BYTES = 1u << 18;
```
`prover/validity/src/tx_wire.rs:710-713`:
```rust
/// Hard cap on a release proof's declared length (512 KiB, matching MAX_WRAP_PROOF_BYTES).
pub const MAX_RELEASE_PROOF_BYTES: usize = 1 << 19;
/// Hard cap on a release verifying key's declared length, checked before reading it.
pub const MAX_RELEASE_VK_BYTES: usize = 1 << 18;
```

## Reproduction
None. To confirm the missing tie, change `tx_wire::MAX_RELEASE_VK_BYTES` to `1 << 17` and run `ci/prover_checks/test_source_guards.py`, `ci/constants_equivalence.sh` and the C++ unit tests. Expect them all to pass. Only the relayer's own test fails, and only if the relayer is rebuilt.

## Recommendations
Export `max_release_proof_bytes` and `max_release_vk_bytes` in `consensus_constants.json` from `tx_wire.rs`. Generate the C++ values into `consensus_constants.h`, `static_assert` the C++ and `vk.rs` copies against them, and add boundary vectors (cap, cap+1) to `parse_boundary_kats.json`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
