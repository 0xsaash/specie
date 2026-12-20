# The shim's m_best_header copy is not refreshed after invalidateblock/reconsiderblock that leave the tip unchanged, so it can name a FAILED block

**Severity**: Info
**Impact**: After an operator invalidates the best header's branch while the active tip does not move (or reconsiders a branch that becomes the best header without becoming the tip), net_processing keeps building getheaders locators from, and judging staleness against, a block the live manager no longer treats as best. The node can then mis-sync headers until some other event refreshes the copy.
**Validation Status**: Plausible
**Location**: `node/src/p2p/shim/validation_shim.cpp` (refresh sites 79, 149, 156, 183, 227); `node/src/node/peer_stack.cpp:113-118`; `node/src/node/node_context.cpp` (`InvalidateBlock` 2423-2440, `ReconsiderBlock` 2442-2452); `node/src/p2p/net_processing.cpp` (uses at 1395-1397, 1846, 2086, 2209, 3259, 3707, 4828-4853, 5062)
**Found by agent:** sub-property-auditor, batch = security-properties.md#vendored-bitcoin-shell-integration (B)
**Violates security property:** `security-properties.md#vendored-bitcoin-shell-integration/shim-views-track-the-live-manager`; related to `#active-tip-and-best-header-selection/best-header-tracking`
**In scope of audit?** Yes

## Description
The vendored `net_processing.cpp` reads `m_chainman.m_best_header`, which is the shim `ChainstateManager`'s own `CBlockIndex*` field, not a call into the live manager. The shim copies `m_live->GetBestHeader()` into this field only in these places:
- the shim constructor;
- `ProcessNewBlockHeaders`;
- `ProcessNewBlock`;
- the peer-stack signal sink's `OnUpdatedBlockTip`, which fires only when the tip changes.

net_processing also sets the field itself if it is null (4828-4829).

The live manager's `InvalidateBlock` and `ReconsiderBlock` call `RecalculateBestHeader` (verified in this run), so the live best header is always correct. But `NodeContext::InvalidateBlock` and `NodeContext::ReconsiderBlock` (the RPC entry points) do not refresh the shim copy. If the tip does not move, no `UpdatedBlockTip` signal fires, and the shim's `m_best_header` keeps pointing at:
- after invalidate: a block that is now `BLOCK_FAILED_*` (the invalidated off-chain best header or its descendant);
- after reconsider: the pre-reconsider best header, which is lower work than the live one.

## Attack Scenario and Steps
1. The node has tip T on branch X. A peer has delivered a higher-work header-only branch Y (headers accepted, bodies not yet downloaded, or withheld for coverage). Live and shim best header are both Y's tip, H_Y.
2. The operator runs `invalidateblock <Y-block>`. The tip stays T (Y was never active), so `UpdatedBlockTip` does not fire. The live best header becomes T (or another valid header). The shim's `m_best_header` stays H_Y, which is FAILED.
3. net_processing keeps sending `getheaders` with `GetLocator(H_Y)` (3259, 3707) and computes `CanDirectFetch`/staleness against H_Y's time (1395-1397, 5062). It also treats headers that are ancestors of H_Y as already known (2209).
4. This persists until the next `ProcessNewBlockHeaders`/`ProcessNewBlock` call or tip change refreshes the copy. On a quiet network, or with a node whose peers send nothing new, this can last a long time.

The reverse case: `reconsiderblock` on a higher-work header branch whose bodies are missing leaves the shim best header at the old lower value. The node then does not request headers or blocks for the reconsidered branch until the next header message.

**Attack Requirements and Assumptions:**
- Requires operator RPC use (`invalidateblock`/`reconsiderblock`) on a branch that is not active. No remote attacker can trigger it alone. A remote peer only supplies the competing headers.
- Effects are limited to the p2p sync heuristics. Consensus state and fork choice are not affected, because the live manager's own best header and candidates are correct.

## Impact on Users
Header and block sync can stall or request the wrong branch after operator intervention. Operators who invalidate a bad branch, a common incident-response action, may see the node keep asking peers for that branch's descendants.

## Technical Details / Code Analysis
`node/src/node/peer_stack.cpp:113-118` (the only signal-based refresh, tied to a tip change):
```cpp
  void OnUpdatedBlockTip(const ::CBlockIndex& new_tip,
                         const ::CBlockIndex* fork,
                         bool is_initial_download) override NO_THREAD_SAFETY_ANALYSIS {
    chainman.m_best_header = const_cast<::CBlockIndex*>(live_mgr.GetBestHeader());
    signals.UpdatedBlockTip(&new_tip, fork, is_initial_download);
  }
```
`node/src/node/node_context.cpp:2423-2440` (the RPC invalidate path has no shim refresh; `UpdateForReorg` runs only on a tip change):
```cpp
bool NodeContext::InvalidateBlock(const uint256& hash) {
  LOCK(::cs_main);
  ...
  const bool activated = m_chainstate->ActivateBestChain(nullptr, old_tip);
  const ::CBlockIndex* new_tip = m_chainstate->GetTip();
  if (new_tip != old_tip)
    UpdateForReorg(old_tip, new_tip);
  return activated && !HadFatalError();
}
```
`ReconsiderBlock` (2442-2452) has the same shape. net_processing then dereferences the stale pointer at `node/src/p2p/net_processing.cpp:3259`:
```cpp
                if (MaybeSendGetHeaders(pfrom, GetLocator(m_chainman.m_best_header), peer)) {
```
The pointer stays valid memory, because index entries are never freed while the node runs, so this is not a use-after-free. It is semantically stale.

## Reproduction
None. To confirm: a regtest functional test with two nodes. Node B mines a longer branch, and node A receives B's headers only (for example by blocking block download with `-aggproof` withholding, or by sending only `headers`). On A, call `invalidateblock` on the first block of B's branch. Then check, through a debug RPC or `getpeerinfo`/log lines at `net_processing.cpp:3261` ("more getheaders ... from peer"), that A's next getheaders locator still starts at B's invalidated tip. With the fix, the locator starts at A's tip.

## Recommendations
In `NodeContext::InvalidateBlock` and `NodeContext::ReconsiderBlock`, and in any other live mutator that calls `RecalculateBestHeader` (floor raise, coverage reconsider), refresh the shim copy unconditionally after the operation. A cleaner option is to make the shim's `m_best_header` a function that reads `m_live->GetBestHeader()` under `cs_main`, which removes the copy entirely.

## Validation Information

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
