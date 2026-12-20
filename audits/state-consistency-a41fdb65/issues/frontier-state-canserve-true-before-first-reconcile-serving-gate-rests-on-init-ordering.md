# The membership follower reports itself servable before its startup reconcile has run, so "serves nothing while unreconciled" depends only on init ordering

**Severity**: Info
**Impact**: No wrong membership proof is reachable in the shipped node today. The follower's own serving gate (`FrontierState::CanServe`) returns true for a replica that has never been reconciled against the recovered chain. The guarantee rests on two facts outside the type: `NodeContext::Startup` drives the follower once before returning, and the RPC server (the only consumer) starts after `Startup`. Any earlier consumer, or a reordering of init, would serve membership proofs and a `healthy:true` root from a trailing coin state at an unchecked height, possibly on an abandoned branch.
**Validation Status**: Plausible
**Location**: `node/src/node/frontier_state.hpp` (`CanServe` line 72, `OnTipAdvanced` 87-90, `EnsureReconciled` 201-218, flags 283-284); `node/src/node/frontier_follower.cpp` (constructor 87-110, `ServeMembership` 189-206, `GetStatus` 208-230); `node/src/node/node_context.cpp` (`Startup`: follower constructed 563-594, first drive 856-857; `DriveFrontier` 4780-4788); `node/src/node/init.cpp` (`Startup` 538, RPC server start after 591); `node/src/rpc/node_rpc.cpp` (`getfrontierinfo` 3230-3241, `getmembershipproof` 3478-3486)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#startup-recovery/per-store-reconciliation` (label C: trailing-state-instances-reopen)
**Violates security property:** `security-properties.md#startup-recovery/per-store-reconciliation/trailing-state-instances-reopen` ("... and serves nothing while unreconciled"). This is a verification gap: the property holds today, but only because of how init is ordered, not because of the gate named for it.
**In scope of audit?** Yes. The property paragraph lists "any caches or indexes served to light clients" as derived state, and the sub-property requires every trailing instance to serve nothing until it has reconciled. Crashes and restarts are in the adversary model.

## Description

`FrontierState` tracks reconciliation with three flags:

```cpp
// node/src/node/frontier_state.hpp:71-72
  // True when healthy and not blocked on a deferred startup reconciliation.
  bool CanServe() const { return m_health == Health::Ok && !m_reconcile_deferred; }
...
// node/src/node/frontier_state.hpp:282-284
  Health m_health{Health::Ok};
  bool m_reconciled{false};
  bool m_reconcile_deferred{false};
```

`CanServe()` checks `m_reconcile_deferred` but not `m_reconciled`. A freshly constructed `FrontierState` has `m_health == Ok`, `m_reconciled == false` and `m_reconcile_deferred == false`, so `CanServe()` is **true** before `EnsureReconciled()` has ever run. The comment ("not blocked on a deferred startup reconciliation") describes the deferred state, not the not-yet-attempted state.

The follower's start position is read from the sidecar `frontier_height` file. That file is written *after* the engine checkpoint and its write failures are ignored (`frontier_follower.cpp` `WriteCheckpoint`), so after a crash it can lag the engine, and it can name a block on a branch that a downtime reorg or the startup failed-tip rollback has since abandoned. `Reconcile()` is the step that ties `(m_height, m_cur_hash, engine root)` to the recovered active chain, through the header `stateRoot` at that height and the active block hash. Until it runs, nothing ties them.

The serving entry points consult only `CanServe()`:

```cpp
// node/src/node/frontier_follower.cpp:193-196
  if (m_unavailable || !m_state || !m_state->CanServe())
    return ProofOutcome::Stalled;
  height_out = m_state->Height();
  ...  m_state->Prove(commitment48, out);
// node/src/node/frontier_follower.cpp:213
  s.healthy = !m_unavailable && m_state->CanServe();   // then reports m_trailing->Root()
```

`FrontierState::Prove` uses the same `CanServe()` gate.

So the only thing that keeps an unreconciled replica from being served is that `EnsureReconciled()` runs before any consumer can call in:
1. `NodeContext::Startup` constructs the follower (`node_context.cpp:592-593`) and later calls `DriveFrontier(nullptr)` (856-857). That calls `OnConnect()` → `DriveGuarded` → `OnTipAdvanced()`, whose first action is `EnsureReconciled()` (`frontier_state.hpp:88-90`). If startup re-activation moved the tip, `UpdateForReorg` → `DriveFrontier(fork)` → `OnReorg` reconciles first as well.
2. The only consumers are the RPCs `getmembershipproof` and `getfrontierinfo` (`node_rpc.cpp:3478-3486`, `3230-3241`). A grep for `Frontier()` and `m_frontier->` finds no other caller. The RPC server starts in `init.cpp` after `Startup` returns (538 vs. the `StartNodeRpcServer` call after 591).

The sibling stores enforce "not ready until reconciled" inside the type. `HistoryService` refuses to serve until `m_has_tip` is set by a successful `Recover` drive. `HistoryAccumulator` gates on `m_ready`, which starts false. The membership follower is the only light-client-serving store whose own gate starts open.

## Attack Scenario and Steps

There is no attack on the current code. The concrete failure that would follow from one ordering change (for example, starting RPC or a P2P light-serve handler before `Startup` completes, or constructing a follower for a new consumer outside `Startup`):
1. The node runs with `-servemembership`. The follower checkpoints at height `f` on branch A, and the node stops.
2. During downtime nothing changes, but at restart the startup failed-tip rollback (or a heavier branch re-adopted from disk) moves the active chain to branch B, which forks below `f`.
3. Before the first `DriveFrontier`, a consumer calls `ServeMembership`. `CanServe()` is true, so the node returns a proof from branch A's state at height `f`, labelled with `height_out = f`. The RPC then pairs it with `BlockHashAtHeightHex(f)`, which is branch B's block. `getfrontierinfo` meanwhile reports `healthy:true` with branch A's root.

**Attack Requirements and Assumptions:**
- No attacker control is needed beyond a crash or restart. The trigger is a code-ordering change, so this is a robustness and verification gap, not a live exploit.
- Light clients are told to verify proofs against an aggregate's attested root (`frontier_state.hpp` header comment), so a careful client would reject the mismatched proof. The node itself would still be serving state no replay of the active chain produces.

## Impact on Users

None today. The value of fixing it is that the sub-property becomes a local invariant of the follower rather than a property of init order. As written, a refactor of init or a new serving path would silently start serving unreconciled membership data and a false `healthy:true` status.

## Technical Details / Code Analysis

The startup flow for the follower (default configuration with `-servemembership`):

```cpp
// node/src/node/node_context.cpp:592-593   (inside Startup, under cs_main, before index rebuild)
    m_frontier =
        std::make_unique<FrontierFollower>(m_datadir / "frontierstate", specie::consensus::AGG_LAG, std::move(reads));
...
// node/src/node/node_context.cpp:856-857   (after bridge reconcile and startup activation)
  if (m_frontier)
    DriveFrontier(nullptr);
```

```cpp
// node/src/node/frontier_state.hpp:201-218
  bool EnsureReconciled() {
    if (m_reconciled)
      return true;
    switch (Reconcile()) {
    case Reconciled::Done:     m_reconciled = true;  m_reconcile_deferred = false; return true;
    case Reconciled::Defer:    m_reconcile_deferred = true;  return false;
    case Reconciled::NeedRebuild: m_needs_rebuild = true; m_reconcile_deferred = false;
                                  m_health = Health::Stalled; return false;
    }
    return false;
  }
```

Between line 593 and line 857, and for any caller that reaches the follower before its first drive, the state is `{Ok, reconciled=false, deferred=false}` and `CanServe()` returns true. The constructor also sets `m_unavailable` only on `FailedOpen()`, so a store that opened cleanly but sits on the wrong branch or height looks healthy.

`FrontierFollower::Rebuild()` creates a new `FrontierState` and immediately calls `OnTipAdvanced()` under `m_mtx`, so no window opens there. The gap exists only between construction and the first drive.

## Reproduction

None (no build tools in this container). A unit test in `node/test/unit/node/frontier_follower_tests.cpp` would show it: construct a `FrontierFollower` over a store checkpointed at height `f` on a branch that the injected `ChainReads` no longer contains, then call `ServeMembership` (or `GetStatus`) without calling `OnConnect`. Today it returns `Ok` / `healthy:true`. After the fix it should return `Stalled` / `healthy:false`.

## Recommendations

Make the gate local. Have `CanServe()` require `m_reconciled` (`return m_health == Health::Ok && m_reconciled && !m_reconcile_deferred;`). Optionally, have `FrontierFollower::GetStatus` report `healthy:false` until the first drive. Add the unit test above.

## Validation Information
