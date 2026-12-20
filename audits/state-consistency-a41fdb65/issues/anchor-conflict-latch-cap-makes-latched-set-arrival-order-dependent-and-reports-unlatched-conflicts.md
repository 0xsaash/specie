# The 256-entry anchor-conflict cap makes the latched set depend on arrival order, and conflicts dropped at the cap are still reported as latched

**Severity**: Low
**Impact**: Once 256 conflicts are latched, any further conflict is silently not recorded, but `submitanchor` still answers `"conflict"`, which the sidecar treats as terminal. Which conflicts end up latched then depends on the order anchors arrived, not on the set of evidence. Anyone who can publish Bitcoin transactions can fill the latch with junk anchors (one transaction can carry many anchor outputs), so that a later genuine conflict is never latched and is not latched even after the operator clears the junk.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` `RecordAnchorConflict` lines 1387-1408 (cap at 1388/1394-1395), `RecordAnchorConflictIfStillConflicting` lines 1410-1441 (returns true at 1439-1440 whether or not anything was latched); `node/src/rpc/node_rpc.cpp` `submitanchor` 2620-2636, 2697; `node/src/storage/block_db.cpp` `kMaxPersistedConflicts` 383, `WriteAnchorConflicts` 456-482; `node/src/anchor/anchor_sync.cpp` `IsAnchorSubmitTerminal` 171-175
**Found by agent:** sub-property-auditor, batch = security-properties.md "Consumption of the anchoring finality floor" (items A-D)
**Violates security property:** `security-properties.md#consumption-of-the-anchoring-finality-floor/anchor-outcome-independent-of-evidence-order` (also `#consumption-of-the-anchoring-finality-floor/floor-raise-preconditions`: "anchor conflicts are durably latched")
**In scope of audit?** Yes. The property paragraph lists anchor-conflict latches as state that must not depend on unrecorded arrival timing, and the sub-property requires the latches to be "the specified function of the set, not of output order, batch order or arrival order". Earlier runs (`inflight-fold-floor-persistence-raise-ws-gate`, `finality-floor-isolation-serialization-light-client`) recorded the cap as alarm suppression and did not file it. This run files it against the order-independence sub-property, which they were not dispatched on.

## Description
`RecordAnchorConflict` de-duplicates on `(height, anchored_id, btc_txid)` and then silently returns once 256 entries are latched:
```cpp
// node/src/node/node_context.cpp 1387-1396
void NodeContext::RecordAnchorConflict(const AnchorConflict& c) {
  static constexpr size_t kMaxConflicts = 256;
  std::lock_guard<std::mutex> acl(m_anchor_conflict_mu);
  for (const auto& existing : m_anchor_conflicts) {
    if (existing.height == c.height && existing.anchored_id == c.anchored_id && existing.btc_txid == c.btc_txid)
      return;
  }
  if (m_anchor_conflicts.size() >= kMaxConflicts)
    return;
  m_anchor_conflicts.push_back(c);
```
The caller cannot tell whether anything was latched:
```cpp
// node/src/node/node_context.cpp 1433-1440
  AnchorConflict c;
  ...
  RecordAnchorConflict(c);
  return true;
```
`submitanchor` then sets `first_conflict`, logs "ANCHOR CONFLICT" (rate-limited) and returns `status: "conflict"` (node_rpc.cpp 2622-2636, 2697). The sidecar classifies `"conflict"` as terminal (anchor_sync.cpp 173) and never re-submits.

So for a set S of conflicting anchors with |S| > 256, the latched subset is the first 256 by arrival order. Conflicts arriving after the cap are lost for good: they are not in RAM, not in the `AC` record, and not queued for retry, so clearing junk entries later does not bring them back. The latch is not "the specified function of the set". Restart preserves this (the persisted cap equals the RAM cap), so it is not a restart divergence. It is a divergence between nodes and between arrival orders.

Anchors are permissionless. `AnchorState::Observe` classifies any 6-deep anchor whose id differs from the node's block at a validated height as `Conflict` (anchor_watcher.cpp 61-89), so a random id at any height ≤ tip qualifies. `DecodeAnchorsFromBtcTx` returns every matching output of a transaction, so one Bitcoin transaction with 256 OP_RETURN anchor outputs (about 14 KB; relayed by default since Bitcoin Core 30's datacarrier change, or mined directly) fills the latch through a single `submitanchor` call.

## Attack Scenario and Steps
1. The attacker publishes a Bitcoin transaction with 256 outputs `OP_RETURN <SPCA|1|H_i|random id_i>` for 256 distinct heights H_i ≤ the current Specie tip, and waits for 6 confirmations.
2. Every honest node's sidecar submits it. Each node latches 256 junk conflicts, and the warning "ANCHOR CONFLICT ... finality is CONTESTED" appears.
3. Later a genuine conflict appears: a real competing branch is anchored, for example after a partition. Its `submitanchor` returns `"conflict"`, but nothing is latched. The sidecar marks it terminal.
4. The operator follows the runbook, sees junk ids that match no known chain, and clears each height with `clearanchoralert <H_i>` (Step 2a). Once the junk is cleared, the latch is empty and the genuine conflict, which was the actual signal that the node may be on a minority fork, has disappeared.
5. Nodes whose sidecars saw the genuine anchor before the junk transaction latch it and keep it. The latched sets differ by arrival order.

**Attack Requirements and Assumptions:**
- The ability to publish one Bitcoin transaction and pay its fee. No Specie or node access is needed.
- Alert state only: conflicts never change fork choice or the floor. The loss is the operator's signal for the minority-fork case, which the runbook relies on.

## Impact on Users
Operators and cautious consumers that gate on `finality_contested` / `anchor_conflicts` can be blinded to a genuine finality conflict. Different nodes hold different latch sets for the same evidence.

## Technical Details / Code Analysis
See the snippets above. `WriteAnchorConflicts` also truncates with `std::min(list.size(), kMaxPersistedConflicts)` (block_db.cpp 459). That is consistent with the RAM cap today, but it would silently diverge from RAM if the two constants ever differ.

## Reproduction
None yet. Unit-level: call `RecordAnchorConflictIfStillConflicting` 257 times with distinct `anchored_id` at validated heights (SPV depth satisfied). Observe that the 257th returns true while `GetAnchorConflicts().size() == 256` and the 257th entry is absent. Functional: one regtest Bitcoin transaction with 257 anchor outputs submitted via `submitanchor` returns `"conflict"` with 256 latched.

## Recommendations
Do not drop silently. Either make the latch unbounded by distinct `(height, anchored_id)` (collapse duplicates by height and id, ignoring txid, which bounds junk per height), or keep a capped list plus a durable "overflowed" flag and per-height counters so the alert can never be fully cleared while dropped conflicts exist. Return a distinct result from `RecordAnchorConflictIfStillConflicting` when the latch is full, map it to a non-terminal RPC status, and log it unconditionally.

## Validation Information
