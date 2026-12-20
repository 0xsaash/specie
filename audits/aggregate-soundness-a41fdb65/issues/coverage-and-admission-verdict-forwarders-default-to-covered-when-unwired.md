# The coverage gate and admission verdict forwarders return "covered" / MATCH when nothing is wired, so their fail-closed behaviour depends on Startup wiring order

**Severity**: Info
**Impact**: No production path reaches these defaults today. If a future code path (a new entry point, a test harness promoted to a tool, or a reordered `Startup`) reached `ChainstateManager` before the gate or sink was wired, blocks above `AGG_LAG` would activate with no verified aggregate, and nothing downstream would re-check coverage. This is a verification gap and fragility finding, not a live acceptance path.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/chainstate_manager.cpp:739-744` (`PassesCoverageGate`), `:858-861` (`ReconsiderCoverage`), `:1272-1279` (`AdmissionVerdictFor`); `node/src/chainstate/coin_state_commit_sink_graft.cpp:531-535` (`CoinStateCommitSink::VerifyRootsForAdmission`); `node/src/chainstate/state_commit_sink.hpp:57-61` (interface default); `node/src/node/node_context.cpp:553-561` (gate lambda), `node/src/node/node_context.hpp:847` (`m_aggproof_enforce{false}` default); `node/specs/CSM-STATE-MACHINE.md` §8 (lines 639-649)
**Found by agent:** sub-property-auditor, batch = `security-properties.md` l.162-165 (Node acceptance gating on verified aggregates: cursor monotonicity / gate–fork-choice agreement / single fail-closed verdict authority / verdict and latch invalidation)
**Violates security property:** `security-properties.md#verifier-input-handling-and-node-acceptance/node-acceptance-gating-on-verified-aggregates/single-fail-closed-verdict-authority` ("every memoizer or forwarder in front of it returns rejection rather than a match or covered verdict when no verifier is wired or no entry exists, outside the spec's ramp")
**In scope of audit?** Yes, as an Info verification gap. The coverage gate is the node's only enforcement of Rule-aggproof at activation.

## Description

Both node-side verdict chains that gate activation have a single classifier that derives the verdict from facts:

- coverage: `NodeContext::AggproofVerdict` + `ClassifyAggCoverage` (`node_context.cpp:4202-4307`), where a missing verifier (`NullVerifier` → `VERIFIER_UNAVAILABLE = -1`) or no stored aggregate correctly classifies as `TransientUnavailable` / `Pending` (not covered);
- admission: `NodeContext::VerifyBlockRootsForAdmission` (`node_context.cpp:3881-3934`).

The classifiers fail closed. Every layer *in front of* them fails open when its downstream is not wired.

Coverage chain:

```cpp
// node/src/chainstate/chainstate_manager.cpp:739-744
bool ChainstateManager::PassesCoverageGate(const ::CBlockIndex& pindex) const {
  AssertLockHeld(::cs_main);
  if (!coverage_gate_) return true;                         // no gate wired -> covered
  if (m_coverage_latched.count(&pindex) != 0) return true;
  return coverage_gate_(pindex);
}
```

```cpp
// node/src/node/node_context.cpp:553-561 (the installed gate)
  m_chainstate->SetCoverageGate([this](const ::CBlockIndex& index) NO_THREAD_SAFETY_ANALYSIS {
    if (!m_aggproof_enforce)                                // default false (node_context.hpp:847)
      return true;
    const AggVerdict v = AggproofVerdict(&index, true);
    const bool covered = AggCovered(v);
    ...
```

`ReconsiderCoverage` (`chainstate_manager.cpp:861`) also returns early when `!coverage_gate_`. `PassesCoverageGate` is the only coverage check used by `ConnectTip` (773), `TryAddBlockIndexCandidate` (879) and `FindMostWorkCandidate` (1302). Nothing after `ConnectTip` re-checks coverage. If the gate is missing, the block activates.

Admission chain (the spec documents these defaults; `CSM-STATE-MACHINE.md` §8, lines 642-645):

```cpp
// node/src/chainstate/chainstate_manager.cpp:1272-1279
  if (!m_commit_sink) return V::MATCH;                      // no sink -> MATCH
  if (m_admission_matched.count(pindex)) return V::MATCH;
  const V v = m_commit_sink->VerifyRootsForAdmission(*const_cast<::CBlockIndex*>(pindex));
```

```cpp
// node/src/chainstate/coin_state_commit_sink_graft.cpp:531-535
AdmissionVerdict CoinStateCommitSink::VerifyRootsForAdmission(const ::CBlockIndex& index) {
  if (m_verify_admission)
    return m_verify_admission(index);
  return AdmissionVerdict::MATCH;                           // unwired -> MATCH
}
```

```cpp
// node/src/chainstate/state_commit_sink.hpp:57-61
  // Checks the block's parent-relative roots without committing; default admits.
  virtual AdmissionVerdict VerifyRootsForAdmission(const ::CBlockIndex& index) {
    (void)index;
    return AdmissionVerdict::MATCH;
  }
```

Why this is unreachable today (each step checked):

1. `coverage_gate_` is installed unconditionally in `NodeContext::Startup` (`node_context.cpp:553`), four lines after `m_chainstate` is constructed (549) and before recovery, `SeedCandidatesAfterRecovery` (662), `SetCommitSink` (781) and the first `ActivateBestChain` (841). No other code constructs a `ChainstateManager` for a production node.
2. `m_aggproof_enforce` is set by `init.cpp:355-363` before `Startup` (538). `-aggproof=0` is refused on every non-regtest network. The only other `NodeContext` creator in production sources, `node_run_main.cpp:71`, is hard-wired to regtest.
3. The admission verifier is wired in `Startup` (`node_context.cpp:499`) before `SetCommitSink` (781). `m_commit_sink` is set before the first `ActivateBestChain` (841), the only caller of `FindMostWorkCandidate`.
4. For admission, defence in depth exists. Every connect re-derives payloadRoot, ringRoot, executionRoot and baseFee in `DeriveCheckedEffects` (`node_context.cpp:3843-3879`) through `OnConnect`, so a fail-open admission verdict could only change selection, not acceptance. For coverage, there is no second check.

So the property's "every memoizer or forwarder ... returns rejection ... when no verifier is wired" is not true of the code. It holds in effect only because of the wiring order in `Startup`, and neither a test nor an assertion locks that order in. `CSM-STATE-MACHINE.md` §8 says of the one-authority rule: "⚠ Not enforced by a test or CI gate."

## Attack Scenario and Steps

There is no attacker-reachable path today. The concrete regression shape is:

1. A change adds a code path that drives `ChainstateManager` activation (for example a reindex or import tool, an early `ActivateBestChain` during recovery, or a new binary built on `NodeContext`) before `SetCoverageGate`, or a refactor makes the gate conditional (for example on `m_aggproof_enforce`).
2. On that path `PassesCoverageGate` returns `true` for every block, and `ConnectTip` activates blocks above `AGG_LAG` with no verified aggregate.
3. Those blocks are latched in `m_coverage_latched` (`chainstate_manager.cpp:810`), so they also stay "covered" after the gate is installed for the rest of the process. After a restart the `SeedCandidatesAfterRecovery` latch seed carries them forward again (see the already-filed `coverage-latch-restored-at-restart-without-reverification`).

**Attack Requirements and Assumptions:**
- A code change on the wiring path. An external peer cannot trigger the default today.
- The finding is fragility: safe-by-construction would mean the forwarders reject when unwired.

## Impact on Users

None in the current build. If the wiring precondition were broken, a node would activate, serve and fold on blocks that no verified aggregate covers. The property paragraph forbids exactly that ("counted as coverage and used as the next fold's predecessor").

## Technical Details / Code Analysis

The fail-open defaults sit at four layers:

| layer | site | unwired / no-entry result |
|---|---|---|
| coverage forwarder | `PassesCoverageGate` (chainstate_manager.cpp:741) | covered |
| coverage gate lambda | node_context.cpp:554 (`!m_aggproof_enforce`) | covered (regtest-only by init) |
| admission memoizer | `AdmissionVerdictFor` (chainstate_manager.cpp:1275) | MATCH |
| admission forwarder | `CoinStateCommitSink::VerifyRootsForAdmission` (coin_state_commit_sink_graft.cpp:534) | MATCH |
| admission interface default | `IStateCommitSink::VerifyRootsForAdmission` (state_commit_sink.hpp:60) | MATCH |

The classifiers below them fail closed: `NullVerifier::Verify` returns `VERIFIER_UNAVAILABLE` (aggregate_verifier.hpp:55-66), which `ClassifyAggCoverage` maps to `TransientUnavailable` (node_context.cpp:4211-4212). `VerifyBlockRootsForAdmission` returns `DEFER`/`TORN` on missing bodies (3887-3888). So the fail-open behaviour exists only in the plumbing.

Contrast the C-ABI and daemon verifier forwarders, which fail closed when unwired. `ProverClient::Verify` returns `VERIFIER_UNAVAILABLE` when `!m_ok`, on a transport error, a non-zero op status, a wrong-length verdict or an out-of-range verdict (prover_client.cpp:744-801). `FoldVerifier::Verify` returns `VK_UNAVAILABLE` on an empty VK (aggregate_verifier_fold.cpp:34-37). The coverage and admission plumbing should match that posture.

## Reproduction

None executed (no toolchain in this container). Confirming tests:
- Unit: construct a `ChainstateManager` with a commit sink and no `SetCoverageGate`, feed headers and bodies to height `AGG_LAG + 2`, call `ActivateBestChain(nullptr)`, and observe the tip at `AGG_LAG + 2`. This shows that an unwired gate admits uncovered blocks.
- Lock-in test for the fix: the same setup should leave the tip at `AGG_LAG`.

## Recommendations

- Make `PassesCoverageGate` return `false` when `coverage_gate_` is unset (or `assert(coverage_gate_)` the way `ConnectTip` asserts `m_commit_sink`). Have `ReconsiderCoverage` do nothing harmful in that state, as it does today.
- Return `DEFER` (not `MATCH`) from `AdmissionVerdictFor` with no sink, from `CoinStateCommitSink::VerifyRootsForAdmission` when unwired, and from the interface default. Update `CSM-STATE-MACHINE.md` §8 to match.
- Keep `-aggproof=0` as an explicit regtest-only installed gate, as it is now, rather than relying on a missing gate.
- Add the unit test above so the wiring order is locked in.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
