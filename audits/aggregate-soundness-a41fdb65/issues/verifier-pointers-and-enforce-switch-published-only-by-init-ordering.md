# Aggregate, release and history verifier pointers and the rule:aggproof enforcement switch are plain, unannotated members with public setters; only `init.cpp` call order makes worker threads see them correctly

**Severity**: Info
**Impact**: No exploit today, because every setter runs on the main thread before `NodeContext::Startup()` creates the first worker thread. The node does not enforce or document that invariant. A later call after `Startup()` would be a data race read by workers off the lock: the msghand peer-aggregate verify, the producer top-verify, the release-verify worker, history and light-serve RPC workers. Example callers: a VK or daemon rotation, a test seam promoted to RPC, or an embedding that installs the verifier after starting. A worker could then run `Verify` through a torn or stale pointer. It could also use the old verifier after `m_agg_verified_ancestors` was cleared and re-flag blocks under it. And it could read `m_aggproof_enforce` while the coverage gate treats every block as covered.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.hpp:299` (`SetAggproofEnforce`), `:459-467` (verifier setters), `:838-847` (members); `node/src/node/node_context.cpp:434-436` (null-verifier fill in `Startup`), `:474-484` (release verifier copied into `BlockCommit`), `:553-561` (gate reads `m_aggproof_enforce`), `:597-615` (history worker start), `:864-911` (release worker `get_verifier` reads the raw pointer; worker start), `:3979-4016` (setters), `:4073-4078` (`EnableMockVerifier`), `:4380-4382` (`VerifyAggregateWithInputs` reads `m_agg_verifier` off-lock), `:4900-4922` (producer off-lock verify, then flag insert), `:4790-4795` (producer thread start); `node/src/node/init.cpp:363, 424-436, 499-536, 538, 591, 609`
**Found by agent:** sub-property-auditor, batch = security-properties.md → Node aggregate verification under pinned keys and parameters / Check-use identity across copies / Concurrent-access consistency / Verifier-state publication ordering
**Violates security property:** `security-properties.md#check-use-identity-across-copies/concurrent-access-consistency/verifier-state-publication-ordering` (line ~155). This is a fragility, not a live violation. The sub-property holds today only through `init.cpp` call ordering, which no code, annotation or spec states.
**In scope of audit?** Yes. The sub-property names the "enforcement switch" and the "verifier-installed marker" and requires that they be "published only after, and read with ordering against, the verifier ... they guard".

## Description

`NodeContext` holds the process's verifier selection and the rule:aggproof enforcement switch as plain members:

```cpp
// node/src/node/node_context.hpp:838-847
  std::unique_ptr<specie::consensus::fold::AggregateVerifier> m_null_verifier;
  std::unique_ptr<specie::consensus::fold::AggregateVerifier> m_owned_verifier;
  specie::consensus::fold::AggregateVerifier* m_agg_verifier{nullptr};
  std::unique_ptr<specie::consensus::fold::ReleaseVerifier> m_owned_release_verifier;
  specie::consensus::fold::ReleaseVerifier* m_release_verifier{nullptr};
  std::unique_ptr<specie::consensus::fold::HistoryReceiptVerifier> m_owned_history_verifier;
  specie::consensus::fold::HistoryReceiptVerifier* m_history_verifier{nullptr};
  bool m_require_release_verify{false};
  // spec: rule:aggproof
  bool m_aggproof_enforce{false};
```

None of these is `std::atomic` or `GUARDED_BY(::cs_main)`. The setters are public and do nothing to order their writes against readers:

```cpp
// node/src/node/node_context.hpp:299
  void SetAggproofEnforce(bool v) { m_aggproof_enforce = v; }

// node/src/node/node_context.cpp:3979-3985
void NodeContext::SetAggregateVerifier(specie::consensus::fold::AggregateVerifier* v) {
  {
    LOCK(::cs_main);
    m_agg_verified_ancestors.clear();
  }
  m_agg_verifier = v ? v : (m_owned_verifier ? m_owned_verifier.get() : m_null_verifier.get());
}
```

`SetOwnedAggregateVerifier`, `SetOwnedReleaseVerifier` and `SetOwnedHistoryReceiptVerifier` (3987-4010) are no safer. They also *destroy the previous owned object* (`m_owned_verifier = std::move(v)`) before the raw pointer is redirected.

Readers run on threads other than the one that writes:
- `VerifyAggregateWithInputs` (4380-4382) dereferences `m_agg_verifier` without `cs_main`. It is called from the msghand thread (`VerifyStoreAggImpl`) and from the producer thread (`ProduceBundleUpTo` 4914, deliberately off-lock).
- The release-admission worker's `env.get_verifier` lambda (node_context.cpp ~873) returns the raw `m_release_verifier` to the dedicated worker thread for phase B.
- The coverage gate lambda (553-561) reads `m_aggproof_enforce` and returns `true` (covered) when it is false. It runs under `cs_main`, but the write in `SetAggproofEnforce` takes no lock.
- `GetHistoryReceiptVerifier()` (hpp:466) is read by RPC and light-serve handlers on libevent worker threads.

Today these writes reach the readers correctly for one reason. In `AppInitMain`, every setter runs on the main thread before `Startup()` (init.cpp:363 `SetAggproofEnforce`, 499/503 aggregate verifier, 508 release verifier, 512 history verifier, 526/532 mocks; `Startup()` at 538). Every reader thread is created after that point:
- the history worker (node_context.cpp:615) and the release-admission worker (911) inside `Startup`;
- the producer thread via `KickProducerToTip` (after 558);
- P2P (591) and RPC/light-serve (609).

`std::thread` construction synchronises-with the new thread, so each worker observes the final values. The only thread alive earlier is the log-rate-limit scheduler (init.cpp:318), which touches none of these members. I verified the post-`Startup` reachability by grep. Production code calls `SetAggregateVerifier`, `SetReleaseVerifier`, `SetHistoryReceiptVerifier`, `SetAggproofEnforce` and `EnableMockVerifier` only from `init.cpp`. The mocks are refused off regtest (4073-4075).

Nothing enforces or records that ordering:
- No `AssertLockNotHeld`, "not started" flag or `assert(!m_release_admission && !m_history_worker && !m_producer_thread.joinable())` guards the setters.
- The members carry no `GUARDED_BY`, so Clang thread-safety analysis cannot flag a later misuse. The assurance check covers only `cs_main`-annotated state (failure mode l.367).
- `node/specs/NODE-ORCHESTRATION.md` O3 and the Startup steps say nothing about when verifiers may be installed. The `SetAggregateVerifier` body suggests the authors expected runtime swaps: it clears the verified-ancestor cache under `cs_main` but swaps the pointer *after* releasing the lock. The clear-then-swap order is wrong for a runtime swap. A verification in flight under the old pointer can complete after the clear and re-insert its block into `m_agg_verified_ancestors` (the producer path does exactly that at 4920-4923). The flag is then attributed to the new verifier.

The related issue `native-circuit/issues/plausible/agg-verifier-swap-keeps-coverage-cursors-and-latches.md`, from a different audit, covers the swap keeping the coverage cursors and latches. This issue covers the *publication* side, which that one does not: there is no happens-before between a post-start write of the pointer or enforcement switch and the off-lock readers, and the old owned object is freed while readers may hold it.

## Attack Scenario and Steps

There is no peer-triggered path today. The failure needs a code change or embedding that calls a setter after `Startup()`. Candidates include a VK rotation, re-installing a `VerifierClient` after daemon recovery, an RPC debug toggle, or an embedder following the public API. Then:
1. The msghand thread is inside `VerifyAggregateWithInputs` with the old `m_agg_verifier`, or the producer is in its off-lock top-verify.
2. The main or RPC thread calls `SetOwnedAggregateVerifier(new_v)`. `m_owned_verifier = std::move(v)` destroys the old owned verifier while thread 1 is still calling through its pointer (use-after-free). Or, for a non-owned swap, thread 1 completes under the old verifier after `m_agg_verified_ancestors.clear()` and re-flags its block.
3. With `SetAggproofEnforce(false)` called at runtime on a value-bearing node, nothing re-checks the `-aggproof` value-bearing refusal (init.cpp:355-362), and the gate returns covered for every block.

**Attack Requirements and Assumptions:**
- Requires a code path that calls a setter after `Startup()`. None exists in the current tree, so this is a fragility.
- It is realistic as future evolution: the clear-under-lock-then-swap shape of `SetAggregateVerifier` already anticipates runtime use, and the setters are public.

## Impact on Users

None today. If the invariant is broken, a node could count coverage, relay aggregates, or connect blocks above the lag floor on a verdict from a verifier it no longer uses, or from no verifier at all (enforcement off). Light clients and bridge consumers fed by that node would see aggregates it never verified under its current pins. This is the outcome the aggregate-soundness property forbids.

## Technical Details / Code Analysis

Writer sites and their ordering relative to thread creation (`node/src/node/init.cpp`):

```
363   state.node->SetAggproofEnforce(aggproof_enforce);
428   SelectAndAssertReleaseFriMode(prove_fri, ...)        // Rust FRI mode frozen (SeqCst CAS)
499   state.node->SetOwnedAggregateVerifier(MakeVerifierClient(daemon_client));   // -prove
503   state.node->SetOwnedAggregateVerifier(MakeFoldVerifier(RingDepth()));       // verify-only
508   state.node->SetOwnedReleaseVerifier(MakeFoldReleaseVerifier());
512   state.node->SetOwnedHistoryReceiptVerifier(MakeFoldHistoryReceiptVerifier());
526/532 EnableMockVerifier()                              // regtest only
538   state.node->Startup()        // creates history worker (cpp:615) and release worker (cpp:911)
~558  KickProducerToTip()          // creates producer thread (cpp:4794)
591   peer_stack->Start()          // msghand, net threads
609   StartNodeRpcServer()         // libevent workers incl. light-serve
```

Off-lock readers:

```cpp
// node/src/node/node_context.cpp:4380-4382
int32_t NodeContext::VerifyAggregateWithInputs(const AggVerifyInputs& in, std::span<const uint8_t> agg) {
  return m_agg_verifier->Verify(in.rules_version, in.header, in.height, in.cum_work, in.groot, in.gid, agg);
}

// node/src/node/node_context.cpp:4914-4923 (producer thread)
    const bool top_verified = have_top && VerifyAggregateWithInputs(top_in, top_agg) == 0;
    LOCK(::cs_main);
    if (top_verified) {
      if (const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(top_folded_id)) {
        m_agg_verified_ancestors.insert(idx);
        NoteAggregateAdopted(idx);
      }
    }
```

The insert at 4920 has no "verifier unchanged since the verify started" check. Under a runtime swap, that is the interleaving that re-flags under the old verifier after `SetAggregateVerifier` has cleared the set.

## Reproduction

None. Static reading only: no compiler or toolchain is available in this environment. Confirming or refuting tests:
- **Today's safety:** build `specied` with `-fsanitize=thread`. Run `node/test/functional` aggproof tests with `-prove` (producer plus msghand verify) and concurrent P2P `AGGPROOF` delivery. Expect no TSan report on `m_agg_verifier`, `m_release_verifier` or `m_aggproof_enforce`.
- **Fragility:** add a test seam that calls `SetOwnedAggregateVerifier(MakeFoldVerifier(depth))` (or `SetAggproofEnforce(false)`) from an RPC thread while a peer floods `AGGPROOF` messages. Under TSan, expect a data-race report on `m_agg_verifier` and a heap-use-after-free on the old `FoldVerifier`/`VerifierClient` object. A deterministic interleaving harness can block `MockAggregateVerifier::Verify` on a latch, call `SetAggregateVerifier(rejecting_mock)`, release the latch, and assert that `m_agg_verified_ancestors` now contains the block although the installed verifier rejects it.

## Recommendations

- Make the selection immutable after start. Add a `m_started` flag set at the top of `Startup()`, and have every verifier and enforcement setter `assert(!m_started)`, or return an error. Document in `NODE-ORCHESTRATION.md` that verifiers and `-aggproof` are fixed before step 1.
- If runtime swaps are ever wanted, publish an immutable `std::shared_ptr<const VerifierSet>` (aggregate, release and history verifiers plus the enforcement bit) through `std::atomic<std::shared_ptr<...>>`. Each worker takes a snapshot for the whole verification. Clear `m_agg_verified_ancestors` (and the cursors and latch, per the related native-circuit issue) *after* the swap, under `cs_main`. Tag each verified-flag insert with the snapshot's generation, and drop it if the generation changed.
- Annotate the members `GUARDED_BY` a dedicated mutex, or mark them `const` after construction, so thread-safety analysis covers them.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
