# Swapping the aggregate verifier drops the verified-ancestor cache but keeps the coverage cursors and latches built under the old verifier

**Severity**: Info
**Impact**: No exploit today. The verifier is installed only before `Startup()`, while both cursors are still empty. If the node ever installs a different aggregate verifier after startup (a VK rotation, a daemon reconnect that installs a new `VerifierClient`, a test seam reused in production), aggregates the new verifier would reject could keep counting as `rule:aggproof` coverage.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp:3979-3990` (`SetAggregateVerifier`, `SetOwnedAggregateVerifier`), `:4116-4124` (`CoverageForBranch`), `:4217-4240` (`AggproofVerdict` cursor shortcut), `:4088-4114` (`NoteAggregateAdopted`); `node/src/chainstate/chainstate_manager.cpp:739-744` (`PassesCoverageGate` latch), `:810` (latch on connect); `node/src/node/init.cpp:499-538` (install order)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#aggregate-public-input-binding-agreement/only-verified-aggregates-count-as-coverage`
**Violates security property:** `security-properties.md#aggregate-public-input-binding-agreement/only-verified-aggregates-count-as-coverage`. This is a fragility, not a live violation. The sub-property holds today only because of call ordering in `init.cpp`.
**In scope of audit?** Yes

## Description

The node keeps three caches of the fact that an aggregate verified under the installed `AggregateVerifier`:

1. `m_agg_verified_ancestors`: the set of `CBlockIndex*` whose stored aggregate verified.
2. `m_agg_active` and `m_agg_acquiring`: coverage cursors. `CoverageForBranch` reads them, and `AggproofVerdict` checks them first, before any per-ancestor lookup.
3. `ChainstateManager::m_coverage_latched`: blocks that passed the coverage gate once. They pass it again without calling the gate.

`SetAggregateVerifier` clears only (1):

```cpp
// node/src/node/node_context.cpp:3979-3985
void NodeContext::SetAggregateVerifier(specie::consensus::fold::AggregateVerifier* v) {
  {
    LOCK(::cs_main);
    m_agg_verified_ancestors.clear();
  }
  m_agg_verifier = v ? v : (m_owned_verifier ? m_owned_verifier.get() : m_null_verifier.get());
}
```

Clearing the set shows the intent: a verifier change invalidates earlier verification. The cursors, though, take precedence in the verdict:

```cpp
// node/src/node/node_context.cpp:4237-4242
  if (CoverageForBranch(block) >= floor_h) {
    v.a_height = CoverageForBranch(block);
    v.present = true;
    v.rc = 0;
    return v;
  }
```

`CoverageForBranch` (lines 4116-4124) returns the cursor height whenever the cursor is on the block's branch. It does not consult `m_agg_verified_ancestors` and does not re-verify. After a swap, an aggregate that the new verifier rejects (for example one bound to an old VK or old `rulesVersion`) keeps counting as coverage for every block up to `cursor + AGG_LAG` on its branch. Blocks already in `m_coverage_latched` likewise skip the gate.

Today this cannot happen. `SetAggregateVerifier` is reached only from `SetOwnedAggregateVerifier` (`init.cpp:499`, `:503`) and `EnableMockVerifier` (`init.cpp:526`, `:532`, regtest-only). All of these run before `state.node->Startup()` at `init.cpp:538`. At that point the cursors are null and the startup restore loop (`node_context.cpp:783-800`) has not yet run. The restore loop verifies with whichever verifier is installed when it runs.

## Attack Scenario and Steps

There is no attack on the current code. The fragile case needs a post-startup verifier change:
1. The node runs with verifier V1 and adopts aggregate A at height H (the cursor `m_agg_active = A`).
2. An operator action or future code path installs verifier V2, for example after a VK rebake for a new `rulesVersion` or a daemon re-handshake. V2 rejects A's bytes.
3. `m_agg_verified_ancestors` is cleared, but `m_agg_active` still points at A. `AggproofVerdict` returns Covered for every block at height up to `H + AGG_LAG` on that branch, and V2 never re-verifies A.

**Attack Requirements and Assumptions:**
- A post-startup call to `SetAggregateVerifier`. No such call exists today.
- The adversary supplied an aggregate that V1 accepts and V2 rejects.

## Impact on Users

None today. If a hot verifier swap is ever added, a node could count up to `AGG_LAG` blocks as covered under a verifier that would reject their coverage. Peers that started fresh under V2 would withhold those blocks, so connection would depend on node history.

## Technical Details / Code Analysis

Every other path that could put bytes behind a cursor revalidates or clears it:
- `CommitAggregate` (`node_context.cpp:4637-4663`) erases the flag and resets any cursor equal to the overwritten index, under `cs_main` and before the write.
- `EraseProvablyBadAggregateAt` (`:4623-4635`) runs only after a positive reject of those same bytes. A cached-verified ancestor never reaches it, because `AggproofVerdict` checks the cache first.
- The reorg path (`:5113-5125`) re-seats `m_agg_active` only onto `m_agg_acquiring` or onto an index still in `m_agg_verified_ancestors`.

`SetAggregateVerifier` is the one invalidation point that touches the set but not the cursors or latches.

## Reproduction

None (no toolchain in this container). To confirm: in `node_context_tests`, adopt an aggregate under a stub verifier that returns 0. Then call `SetAggregateVerifier` with a stub that returns 4, and call `AggproofVerdict` on a descendant at `H + AGG_LAG`. Expected today: `rc == 0` (Covered) with no verifier call.

## Recommendations

In `SetAggregateVerifier`, clear `m_agg_active` and `m_agg_acquiring`, call `RefreshAggEpisode()`, and bump `m_agg_store_epoch`, or assert that it is never called after `Startup()`. If hot swaps are ever wanted, decide explicitly whether `m_coverage_latched` should survive a verifier change.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
