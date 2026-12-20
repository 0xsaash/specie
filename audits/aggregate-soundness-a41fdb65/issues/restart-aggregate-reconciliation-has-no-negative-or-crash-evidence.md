# Restart reconciliation of the aggregate store and coverage cursor has no negative test, no crash-injection point and no place in the durable-write contract

**Severity**: Info
**Impact**: No false aggregate is accepted today. But the only thing that keeps a restarted node from adopting an unverified or failing stored aggregate as `m_agg_active` is one un-negative-tested loop in `NodeContext::Startup`. That code sits outside every crash test, manifest and startup-order spec. A regression there (for example, adopting the newest stored file without checking `rc`) would pass CI and would let restart turn store presence into verified coverage.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp:782-800` (startup cursor restore), `:4507-4600` (`VerifyStoreAggImpl`), `:4637-4662` (`CommitAggregate`); `node/src/chainstate/aggregate_store.cpp:36-81` (`AggregateStore::Write`); `node/test/unit/chainstate/aggproof_retain_tests.cpp:932-968` (`restart_restores_agg_active_from_disk`); `node/test/integration/crash_matrix_test.cpp` (no aggregate crash points); `ci/durable_write_ops.manifest`; `node/specs/NODE-ORCHESTRATION.md` §2; `node/specs/DURABLE-WRITE-ORDERING.md`
**Found by agent:** sub-property-auditor, batch = `security-properties.md` l.166 (Crash-consistent restart reconciliation)
**Violates security property:** `security-properties.md#verifier-input-handling-and-node-acceptance/node-acceptance-gating-on-verified-aggregates/crash-consistent-restart-reconciliation` ("restores no validity, coverage or verdict status that it has not re-established"). This is a verification gap only.
**In scope of audit?** Yes, as an Info verification gap. Test code is cited only because a negative test would be the evidence that the check exists. The separate defects where unverified stored aggregates are counted, served or folded are already filed as `coverage-latch-restored-at-restart-without-reverification`, `aggregate-serving-selects-by-store-presence-not-verification` and `producer-stores-and-folds-on-unverified-aggregates`. They are not re-filed here.

## Description

After a restart, the aggregate-side coverage state is re-established in one place only:

```cpp
// node/src/node/node_context.cpp:781-800
  m_chainstate->SetCommitSink(m_sink.get());
  if (m_agg_store && m_chainstate) {
    std::vector<uint8_t> agg;
    const ::CBlockIndex* idx = m_chainstate->ActiveTip();
    for (int steps = 0; idx && steps < kServeWalkLimit; idx = idx->pprev, ++steps) {
      if (!m_agg_store->Read(idx->GetBlockHash(), agg))
        continue;
      const int32_t rc = VerifyAggregateForAncestor(idx, agg);
      if (rc == 0) {
        m_agg_verified_ancestors.insert(idx);
        m_agg_active = idx;
        LOG_INFO("aggproof: restored agg_active from disk at height {} (verified)", idx->nHeight);
        break;
      }
      LOG_WARN("aggproof: stored aggregate at height {} did NOT verify on restart (rc={}) — trying an "
               "older one", idx->nHeight, rc);
    }
  }
```

Read statically, this is correct. It re-verifies against header-derived inputs (`VerifyAggregateForAncestor`, `node_context.cpp:4384-4400`) under the verifier that `init.cpp:499-512` installs before `Startup` (`init.cpp:538`). It also adopts only `rc == 0`. That satisfies `PROOF-HANDLING-SPEC` §1 ("A cursor restored from disk MUST be verified before it is trusted"). But nothing in the target shows the check works or would catch a regression:

1. **No negative test.** The only restart test of this path, `aggproof_retain_tests.cpp:932` `restart_restores_agg_active_from_disk`, installs `AcceptingVerifier` on both runs. No test stores a non-verifying or truncated aggregate (for example the producer's unverified `CommitAggregate` bytes) and then asserts that restart does not adopt it. So a mutant that sets `m_agg_active = idx` before checking `rc`, or drops the `rc == 0` test, passes the suite.
2. **No crash point.** `crash_inject` defines 15 points (`c1_*`, `c2_*`, `c5_*`, `d4_*`, `engine_commit_*`, `markfailed_*`, `bridge_persist_*`, `recover_repaired`). None is in `AggregateStore::Write`, in the producer's `CommitAggregate`-to-produce-time-verify window (`producer_driver.cpp` `DriveToTarget` → `NodeContext::CommitAggregate` → later `ProduceBundleUpTo` verify), or in `VerifyStoreAggImpl` between `m_agg_store->Write` and `m_agg_verified_ancestors.insert` / `NoteAggregateAdopted`. `crash_matrix_test` exercises only coin state, block DB, failed marks and bridge.
3. **Not in the durable-write contract.** `DURABLE-WRITE-ORDERING.md` says "startup reconciles the other stores to it before serving", but its table and `ci/durable_write_ops.manifest` list only the block DB, coin state, bridge and tx-location writers. `AggregateStore::Write`, `CommitAggregate`, `VerifyStoreAggImpl` and the history-store writers are absent. The step list in `NODE-ORCHESTRATION.md` §2 ends at "wire the commit sink" and never mentions the cursor restore, bridge reconciliation, history worker start or frontier drive. Those steps run at `node_context.cpp:595-616` and `782-859`. The ordering that makes restart safe exists only in code (cursor restore after the block-index rebuild, P2P/RPC/producer after `Startup` returns).

## Attack Scenario and Steps

There is no attack on the current code. The concern is regression risk. Concretely:

1. A node running `-prove` folds block H. `DriveToTarget` calls `CommitAggregate(H)`, which writes unverified bytes to the store. The process is killed before `ProduceBundleUpTo` verifies the top height. Equivalently, the produce-time verify fails and the bytes stay (already filed).
2. On restart, the walk at `:785` reaches H first. Today `rc != 0` skips it. With a regression in this loop, H's unverified aggregate would become `m_agg_active` and enter `m_agg_verified_ancestors`. `AggproofVerdict` would then count it as coverage without re-verifying (`node_context.cpp:4252-4259` and the `CoverageForBranch` short-cut at `:4237-4242`).

No current test would fail.

**Attack Requirements and Assumptions:**
- No attacker action is needed to create the precondition (a crash or a failed produce-time verify is enough). Exploitation requires a regression in the restore loop, so this is a verification gap.

## Impact on Users

None today. If this loop regresses, a restarted node could count an aggregate that never verified as coverage. It would also relay that aggregate, which the main property forbids.

## Technical Details / Code Analysis

- `AggregateStore::Write` (`aggregate_store.cpp:36-81`) writes a temp file, `FileCommit`s it, renames it and `DirectoryCommit`s. So a crash leaves either the old file or the whole new file, never a torn one. The store holds no binding to the tip and does not need one, because every gate read re-verifies or relies on the session-scoped `m_agg_verified_ancestors` (`node_context.cpp:4237-4300`).
- `VerifyStoreAggImpl` (`node_context.cpp:4573-4600`) writes durably before it adopts in RAM, which satisfies `FOLD-PRODUCER-STATE-MACHINE` I5. A crash between the two leaves a stored, verified aggregate that the restart walk re-verifies.
- `UpdateForReorg` (`node_context.cpp:5113-5126`) re-derives `m_agg_active` only from `m_agg_verified_ancestors` when the startup re-activation (`:839-854`) moves the tip.

All of this holds by reading. None of it is pinned by a test that fails when it breaks.

## Reproduction

None. The following would confirm or rule out the gap:
- Add a unit test next to `aggproof_retain_tests.cpp:932`. Store bytes at tip T under `AcceptingVerifier`, restart with a verifier that rejects T's bytes and accepts T-1's, then assert `AggActiveHeightForTest() == T-1` and that `AggproofVerdict` for T+LAG re-verifies. Mutation check: deleting `if (rc == 0)` must make the test fail.
- Add crash points `agg_store_pre_rename` / `agg_store_post_rename` in `AggregateStore::Write`, and `producer_commit_pre_verify` between `env.Commit` and the produce-time verify. Add a `crash_matrix_test` case that kills at each point and asserts that after restart `m_agg_active` is either unset or names a block whose aggregate verifies.

## Recommendations

Add the negative restart test and the aggregate crash points above. Register the aggregate-store and history-store writers in `ci/durable_write_ops.manifest` and in `DURABLE-WRITE-ORDERING.md`. Extend `NODE-ORCHESTRATION.md` §2 with the post-wiring steps (cursor restore by re-verification, bridge reconcile against `bridgeRoot`, history and frontier reconciliation before serving, P2P/RPC/producer only after `Startup` returns), so the safe ordering is a stated contract.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
