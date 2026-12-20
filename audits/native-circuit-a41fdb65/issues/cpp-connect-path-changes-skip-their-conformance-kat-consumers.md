# A change to the C++ connect path (chainstate, ledger, tx) does not run the conformance KAT suites that test those same files

**Severity**: Info
**Impact**: No verdict disagreement is shown. A change to C++ connect-path code can pass its documented per-change gate without running the conformance known-answer suites for that file. Examples: `executionRoot` op order in `block_transition.cpp`, header and PoW hashing in `chainstate/block.hpp` and `blake3_pow`, ASERT in `chainstate/pow.cpp`, the payload body root in `ledger/payload_root.cpp`, and the tx digest used by the execution and registry vectors. The only per-change evidence tying the C++ node to the vectors shared with the Rust reference and the circuit is therefore skipped for exactly the changes it guards.
**Validation Status**: Plausible
**Location**: `ci/test_map.txt:15,19,21` (routing for `node/src/chainstate/`, `node/src/ledger/`, `node/src/tx/`); `ci/change_plan.py:155-176` (pure prefix routing); `docs/changes.md:5-9,17-20` ("A change is done when its command passes"); consumers that are not selected: `node/test/unit/consensus/block_transition_tests.cpp:448-477`, `header_kat_tests.cpp:56-60`, `asert_kat_tests.cpp:11-13`, `payload_body_vector_tests.cpp:55-59`, `execution_kat_tests.cpp:57`, `registry_kat_tests.cpp`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#mirror-and-reference-faithfulness/agreement-evidence-establishes-what-it-is-cited-for/agreement-evidence-is-current-and-gating` (line 198)
**Violates security property:** `security-properties.md#mirror-and-reference-faithfulness/agreement-evidence-establishes-what-it-is-cited-for/agreement-evidence-is-current-and-gating` (line 198): the evidence must "run as a gate on every consensus source change on both the C++ and Rust sides". This is a verification gap.
**In scope of audit?** Yes. The scope covers "`conformance/` vectors ... where drift can hide or cause a disagreement".

## Description

The repository's per-change procedure is `ci/change.sh` (`docs/changes.md`: "A change is done when its command passes"). It runs fixed lint checks and then the tests that `ci/test_map.txt` assigns to the changed paths. Routing is by first matching path prefix only (`ci/change_plan.py:155-176`). It does no include or dependency analysis.

The C++ consumers of the shared conformance vectors that test connect-path code live in `node/test/unit/consensus/`. The connect-path source directories route elsewhere:

| Changed source | Routed to (`ci/test_map.txt`) | Conformance consumer of that source (not selected) |
|---|---|---|
| `node/src/chainstate/block_transition.cpp` (`BuildBlockOps`, `executionRoot` op sequence) | `unit:chainstate unit:node` (line 15) | `unit/consensus/block_transition_tests.cpp:448` `build_block_ops_sequence_matches_the_conformance_vector` (`conformance/execution_kats.json`) |
| `node/src/chainstate/block.hpp`, `blake3_pow.{hpp,cpp}` | `unit:chainstate unit:node` | `unit/consensus/header_kat_tests.cpp` (`conformance/header_kats.json`: header bytes, id, PoW digest, target, non-canonical rejection) |
| `node/src/chainstate/pow.{hpp,cpp}` (ASERT, compact target) | `unit:chainstate unit:node` | `unit/consensus/asert_kat_tests.cpp` (`conformance/difficulty_kats.json`) |
| `node/src/ledger/payload_root.cpp` | `unit:ledger unit:crypto unit:chainstate` (line 19) | `unit/consensus/payload_body_vector_tests.cpp` (`conformance/payload_kats.json` body vector) |
| `node/src/tx/transaction.cpp` | `unit:tx unit:mempool unit:chainstate` (line 21) | `unit/consensus/execution_kat_tests.cpp`, `registry_kat_tests.cpp` (they use `tx/transaction.hpp`; `tx_kats` itself is consumed in `unit/tx`, which is selected) |

Some vectors do run on these paths: `state_kats` (in `unit/ledger/coin_state_tests.cpp`), `tx_kats` (in `unit/tx` and `unit/chainstate/reorg_sim_tests.cpp`) and `producer_body_kats` (in `unit/node`). But the execution, header, difficulty and payload-body vectors are selected only by changes under `node/src/consensus/` (`unit:consensus`), or by `node/consensus/` and `conformance/` (which fall back to the fast gates). None of the prover-side agreement evidence runs on a C++ connect-path change either: `ci/conformance.sh`, the `consensus_differential` corpus and `check-differential` all sit in `ci/prover-gate.sh`, which `unit:*` targets do not reach. Neither does `spec_lint`, the always-run check (`ci/spec_lint.sh` runs spec and profile tools, not vector consumers). The public GitHub workflow runs only source and format checks.

The Rust side is better routed. A rule change in `prover/validity/` runs `prover-fast`, and `conformance.sh` step 1 forces the regenerated export to be committed. The committed `conformance/` change then falls back to the fast gates, which run the C++ consumers. The gap is one-sided: C++ connect-path edits.

## Attack Scenario and Steps

There is no direct attack. The concern is the change-control path:
1. A maintainer edits `BuildBlockOps` in `node/src/chainstate/block_transition.cpp`, for example the position of the matured-coinbase inserts or of release ops (the area of the already-filed P5 placement issue), or edits ASERT rounding in `chainstate/pow.cpp`.
2. `ci/change.sh` selects `unit:chainstate unit:node`. Those suites pass because none of them replays `execution_kats.json` or `difficulty_kats.json` against the edited code.
3. The change is "done" by the documented definition. Its `executionRoot` or target now differs from the Rust reference and from the root the circuit folds. Every block's header root then disagrees with what an honest prover can attest (a completeness split), or the reverse.
4. The divergence surfaces only at the next full-tier or release gate, if one runs before deployment.

**Attack Requirements and Assumptions:**
- No attacker capability. The gap is in assurance, not in a verdict check. It matters only if a C++ connect-path regression lands between full-gate runs.

## Impact on Users

None today. Users who read "a change is done when `ci/change.sh` passes" as meaning the cross-implementation vectors were replayed against the changed C++ code are wrong for these files. A C++-only regression in `executionRoot`, header hashing, difficulty or the payload root would be caught only by a later full gate.

## Technical Details / Code Analysis

`ci/test_map.txt:15-21`:
```
node/src/chainstate/                    unit:chainstate unit:node
node/src/node/frontier_                 ...
node/src/node/                          unit:chainstate unit:node
node/src/consensus/                     unit:consensus unit:consensus_bridge unit:chainstate
node/src/ledger/                        unit:ledger unit:crypto unit:chainstate
node/src/mempool/                       ...
node/src/tx/                            unit:tx unit:mempool unit:chainstate
```

`ci/change_plan.py:155-156`: routing is the first matching prefix, nothing more:
```python
for path in changed:
    targets = next((t for prefix, t in rules if path.startswith(prefix)), ['cmd:fallback'])
```
`unit_suites(arg)` expands `unit:<dir>` to the Boost suites in `node/test/unit/<dir>/*.cpp` only.

`node/test/unit/consensus/block_transition_tests.cpp:14,448-450` tests the chainstate source against the shared vector:
```cpp
#include <chainstate/block_transition.hpp>
...
BOOST_AUTO_TEST_CASE(build_block_ops_sequence_matches_the_conformance_vector) {
  std::ifstream f("conformance/execution_kats.json");
```
`node/test/unit/consensus/header_kat_tests.cpp:10-11,59` includes `chainstate/block.hpp` and `chainstate/blake3_pow.hpp` and reads `conformance/header_kats.json`. `asert_kat_tests.cpp:11` includes `chainstate/pow.hpp`. `payload_body_vector_tests.cpp:14,58` includes `ledger/payload_root.hpp` and reads `conformance/payload_kats.json`.

`ci/change_plan.py --check` (`check()`) only verifies that each map line selects some suite and that every covered file matches some line. It does not verify that a source's own vector consumers are selected.

## Reproduction

None run (no git history or toolchain here). To confirm: in a checkout, commit a one-line change to `node/src/chainstate/block_transition.cpp`, run `python3 ci/change_plan.py main --explain`, and check that the plan lists `unit` suites from `chainstate` and `node` only, with no `block_transition`, `header_kat`, `asert_kat` or `payload_body_vector` suite. As a fault injection, swap two op kinds in `BuildBlockOps` and run `bash ci/change.sh main`. It should pass, while `ctest -R specie_unit_tests` with `--run_test=block_transition` fails.

## Recommendations

- Route `node/src/chainstate/`, `node/src/ledger/` and `node/src/tx/` to `unit:consensus` as well, or move each vector consumer into the unit directory of the source it tests.
- Make `change_plan.py --check` verify that every C++ source included by a conformance consumer is routed to that consumer's suite. A source-to-test include scan is enough.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
