# clearanchoralert can dismiss anchor conflicts the operator never saw: a check-then-act race without a height, and every conflict at a height with one

**Severity**: Low
**Impact**: An operator acknowledging one investigated anchor conflict can silently and durably erase a different, newer conflict. Without a height this happens through a race with a concurrent `submitanchor`. With a height it happens for any other conflict latched at the same height, even though the runbook says passing the height prevents clearing "a newer one". The conflict latch then no longer reflects the recorded anchor evidence.
**Validation Status**: Plausible
**Location**: `node/src/rpc/node_rpc.cpp` `clearanchoralert` lines 3083-3111 (size check 3091, clear 3096); `node/src/node/node_context.cpp` `GetAnchorConflicts` 1450-1453, `ClearAnchorConflict` 1455-1482, `RecordAnchorConflict` 1387-1408; `docs/security/anchor-conflict-runbook.md` Step 2a item 3 (line 49-51)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Consumption of the anchoring finality floor" (items A-D)
**Violates security property:** `security-properties.md#consumption-of-the-anchoring-finality-floor/operator-submitted-anchoring-inputs-take-the-validated-path` ("`clearanchoralert` dismisses only the named alert without altering ... the conflict record")
**In scope of audit?** Yes. Operator RPCs are events the derived state must stay consistent across, and the sub-property explicitly requires `clearanchoralert` to dismiss only the named alert.

## Description
**Variant 1 (no height: check-then-act race).** The handler refuses to clear without a height when more than one conflict is latched, but it takes the count in a separate lock acquisition from the clear:
```cpp
// node/src/rpc/node_rpc.cpp 3085-3096
        std::optional<uint64_t> only_h;
        if (!req.params[0].isNull()) {
          ...
          only_h = static_cast<uint64_t>(raw_h);
        } else if (node.GetAnchorConflicts().size() > 1) {     // lock #1 (m_anchor_conflict_mu)
          throw JSONRPCError(... "multiple anchor conflicts are latched; pass height ...");
        }
        const auto oc = node.ClearAnchorConflict(only_h);       // lock #2
```
`ClearAnchorConflict(std::nullopt)` removes every entry (`if (!only_if_height || c.height == *only_if_height) removed_any = true;`, node_context.cpp 1462-1465) and durably writes the empty remainder, which erases the `AC` key (block_db.cpp 457-458). The HTTP RPC server runs 16 worker threads by default (`DEFAULT_HTTP_THREADS`, bitcoin_shell/httpserver.h 34), so a `submitanchor` from the sidecar can run `RecordAnchorConflict` between the two acquisitions. The new conflict, which the operator never saw, is then erased together with the investigated one. The RPC returns `cleared: true, remaining: 0`.

**Variant 2 (with a height: same-height newer conflicts).** `ClearAnchorConflict(H)` removes every latched entry with `height == H`, whatever its `anchored_id` and `btc_txid`. The runbook tells the operator to "pass the conflict height to confirm you are clearing the one you investigated, not a newer one", but a newer conflict at the same height with a different anchored id (for example, a genuine competing-branch anchor arriving after a nuisance anchor at H was investigated) is cleared too. The operator cannot name the entry they actually investigated: the RPC takes no `anchored_id`/`btc_txid`.

In both variants the sidecar has already treated the erased conflict's submission as terminal (`IsAnchorSubmitTerminal`, anchor_sync.cpp 173), so it will not be re-latched.

## Attack Scenario and Steps
1. An attacker publishes a nuisance anchor with a wrong id at height H. It is latched, and the operator starts the runbook investigation.
2. While the operator investigates, another conflicting anchor reaches the node: at H with a different id (variant 2), or at any height racing the acknowledgement (variant 1). This could be a genuine competing-branch anchor or a second attacker anchor timed to the operator's routine.
3. The operator runs `clearanchoralert H` (or `clearanchoralert` with no height after seeing a single conflict).
4. Both conflicts are durably erased. `finality_contested` becomes false although an uninvestigated, Bitcoin-confirmed conflict exists.

**Attack Requirements and Assumptions:**
- Publishing Bitcoin transactions is permissionless. Variant 2 needs no timing beyond "before the operator acknowledges". Variant 1 needs the new conflict to land within a narrow window and is mostly accidental.
- The latch is alert state. Fork choice and the floor are not touched (verified: `ClearAnchorConflict` mutates only `m_anchor_conflicts` and the `AC` record, and no fork-choice code reads conflicts).

## Impact on Users
An operator or downstream consumer can lose the only signal that the node may be stranded on a minority fork, because of the action they took to acknowledge a different alert.

## Technical Details / Code Analysis
`ClearAnchorConflict` (node_context.cpp 1455-1482) computes `remaining` from the list under `m_anchor_conflict_mu`, writes it durably first, then replaces RAM. Durability ordering is correct, and only the selection predicate is too broad. `GetAnchorConflicts` (1450-1453) copies the list under the same mutex but releases it before `ClearAnchorConflict` re-acquires it.

## Reproduction
None yet. Variant 2 is deterministic: latch `(H, idA, txA)` and `(H, idB, txB)` via `RecordAnchorConflictIfStillConflicting`, call `ClearAnchorConflict(H)`, and observe that both are removed. Variant 1 needs an interleaving harness: a test seam that pauses between the size check and `ClearAnchorConflict`, during which a second conflict is recorded.

## Recommendations
Move the "more than one conflict" check inside `ClearAnchorConflict` under the same lock acquisition, for example with an `expected_count` or by refusing a height-less clear when `size() != 1`. Let the operator name the exact entry (`height` plus `anchored_id` or `btc_txid`), clear only matching entries, and correct the runbook wording.

## Validation Information
