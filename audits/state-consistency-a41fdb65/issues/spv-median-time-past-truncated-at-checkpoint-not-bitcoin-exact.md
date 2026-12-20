# SPV median-time-past for the first ten headers after the checkpoint uses fewer than 11 timestamps, so acceptance there is not Bitcoin-exact and depends on the checkpoint chosen

**Severity**: Info
**Impact**: For the first ten Bitcoin headers above the SPV checkpoint, the node computes median-time-past over the checkpoint and its descendants only, not over Bitcoin's 11 previous blocks. A valid Bitcoin header whose timestamp is above Bitcoin's real MTP but at or below this truncated median is rejected as `BadTime`. Every later header then fails with `NoParent`, so the node's SPV view stops following the most-work Bitcoin chain. Which nodes are affected depends on the configured checkpoint (node-local configuration).
**Validation Status**: Plausible
**Location**: `node/src/anchor/spv_chain.cpp` `SpvHeaderChain::MedianTimePast` lines 69-81, `AddHeader` line 107; checkpoint defaults `node/src/chainstate/chainparams.cpp` 154-156; `node/src/node/init.cpp` 375-417
**Found by agent:** sub-property-auditor, batch = security-properties.md "Consumption of the anchoring finality floor" (items A-D)
**Violates security property:** `security-properties.md#consumption-of-the-anchoring-finality-floor/anchor-evidence-admits-one-interpretation` (header acceptance accepts exactly the evidence the spec defines); also `#consumption-of-the-anchoring-finality-floor/bitcoin-spv-view-consistency-across-restart` ("follows the most-work Bitcoin chain")
**In scope of audit?** Yes, as a verification gap. The SPV view is an external-input-derived state named in the property paragraph. Whether the shipped checkpoint is affected depends on real Bitcoin timestamps at heights 977761-977770, which could not be checked here (no network).

## Description
`def:btcanchor` requires anchors to be verified "against the greatest-work valid Bitcoin-mainnet header chain (enforcing ... median-time-past ...)". Bitcoin's rule is `block.time > MTP(pindexPrev)`, where the MTP is the median of the 11 timestamps ending at `pindexPrev`.

The node's implementation stops at the checkpoint:
```cpp
// node/src/anchor/spv_chain.cpp 69-81
int64_t SpvHeaderChain::MedianTimePast(const Node& n) const {
  std::array<int64_t, 11> times{};
  size_t count = 0;
  const Node* cur = &n;
  while (cur && count < times.size()) {
    times[count++] = static_cast<int64_t>(cur->header.time);
    if (cur->height == m_checkpoint_height)
      break;
    cur = Find(cur->parent);
  }
  std::sort(times.begin(), times.begin() + static_cast<std::ptrdiff_t>(count));
  return times[count / 2];
}
```
For parent = checkpoint, `count == 1`, so the first header must have `time > checkpoint.time`. Bitcoin only requires it to exceed the median of the checkpoint's 11-block window. Bitcoin timestamps are not monotonic, and a block with a timestamp earlier than its parent's is not rare. If header checkpoint+1 has such a timestamp, `AddHeader` returns `BadTime` (line 107). Everything above it then returns `NoParent`, the SPV tip never advances, no anchor can reach depth, and `submitbtcheaders` stalls permanently. Similar truncation applies (with up to k+1 samples) for parents at checkpoint+k, k < 10. There the truncated median can be higher or lower than Bitcoin's.

The test suite confirms the behaviour (`node/test/unit/anchor/spv_chain_tests.cpp:289-291`: "Timestamp <= MTP (checkpoint time = 1000000) is rejected as BadTime"). It is deterministic for a given checkpoint, so it does not cause a restart divergence. It does make the SPV view depend on which checkpoint the node was configured with, and on an affected checkpoint it diverges from the most-work valid Bitcoin chain.

The accept direction (truncated MTP lower than Bitcoin's) would need an attacker to mine, with real mainnet proof of work, a fork from the checkpoint that outweighs the real chain. That is impractical, so only the reject direction is practically relevant.

## Attack Scenario and Steps
No adversary is needed. The outcome is fixed by the historical Bitcoin timestamps after the chosen checkpoint:
1. A node uses a checkpoint C (the release default at 977760, or an operator override) where Bitcoin block C+1 has `time <= C.time`, or a similar condition holds within the first 10 blocks.
2. The sidecar feeds headers. Header C+1 is rejected, and the node's SPV chain never advances.
3. Nodes with a different checkpoint follow Bitcoin normally. The floors that the two groups can raise from the same anchors diverge.

**Attack Requirements and Assumptions:**
- None. This is a deterministic, checkpoint-dependent defect. Whether the shipped default is affected is unknown.

## Impact on Users
On an affected checkpoint, Bitcoin anchoring silently never works (floor stuck), or works on some nodes and not others depending on configuration.

## Technical Details / Code Analysis
See above. The retarget computation is not affected, because the checkpoint is on a retarget boundary and `Ancestor(child_height - interval)` is always present. Only MTP needs history from before the checkpoint.

## Reproduction
None (no compiler). Static check: decode the shipped checkpoint time (1795756640, 2026-11-27 05:17:20 UTC) and compare it with the timestamps of Bitcoin blocks 977761-977770 and the 11-block MTP windows. Unit test: build a chain from a checkpoint whose child has `time = checkpoint.time - 1` but above an 11-block MTP computed from supplied pre-checkpoint timestamps, and observe `BadTime`.

## Recommendations
Ship (and accept from operators) the 10 headers before the checkpoint, or the checkpoint's 11-block MTP value, as part of the trust root, and compute MTP over the full 11-block window. At minimum, validate at configuration time that the checkpoint's successors are acceptable, and fail loudly when header C+1 is rejected as `BadTime`.

## Validation Information
