# SPV header reload uses (height, hash) key order instead of arrival order, so the tip among equal-work Bitcoin branches can change across restart

**Severity**: Info
**Impact**: After a restart, the node's Bitcoin SPV active chain can follow a different one of two equal-work competing Bitcoin tips than it followed before the restart, so the SPV view is not a deterministic function of the recorded headers in the order recorded; current consumers (anchor depth, floor backing) are affected only for anchors in the contested top block.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp:1509-1530` (`RestorePersistedBtcSpvLocked`), `node/src/node/node_context.cpp:1559-1595` (`SubmitBtcHeaders`), `node/src/storage/block_db.cpp:45-51,571-594` (`BtcSpvHeaderKey`, `ReadBtcSpvHeaders`), `node/src/anchor/spv_chain.cpp:103-135` (`SpvHeaderChain::AddHeader`)
**Found by agent:** sub-property-auditor, batch = security-properties.md#determinism-and-replay-equivalence
**Violates security property:** `security-properties.md#determinism-and-replay-equivalence/recorded-external-inputs-determine-non-chain-state`
**In scope of audit?** Yes

## Description
The property paragraph says state that depends on external inputs (the Bitcoin SPV header chain) must be a deterministic function of the active chain and the external inputs the node has durably recorded, *in the order it recorded them*, and must be identical across restart.

`SpvHeaderChain::AddHeader` selects the tip with a strict comparison, `if (new_work > TipWork()) SetTip(hash);` (`spv_chain.cpp:130`). Between two headers with equal cumulative work, the tip is therefore the one that arrived first.

`SubmitBtcHeaders` persists every accepted header (tip or side branch) under the key `'S' || height_be64 || hash32` (`block_db.cpp:45-51`). The arrival order is not recorded. On restart, `RestorePersistedBtcSpvLocked` replays `ReadBtcSpvHeaders`, which iterates the keys in LevelDB order: height first, then the raw hash bytes. When two equal-work headers share a height, the one with the smaller hash is replayed first and becomes the tip. That can be the opposite of the tip the node followed before the restart.

The replay also re-runs the wall-clock future-drift check (`AddHeader(*hdr, now)` with `max_future_drift = kMaxFutureBlockTimeSeconds`). If the system clock moved backwards, a header accepted before the restart can be rejected after it, and so can all its descendants (`NoParent`).

## Attack Scenario and Steps
1. Bitcoin has a natural one-block fork: blocks X and Y at height h with the same `bits`, so the two branches have equal work. Alternatively, an untrusted anchoring sidecar or data source feeds both siblings.
2. The node receives X first through `submitbtcheaders`, follows X, and persists both X and Y.
3. The node restarts before any height-(h+1) header arrives. The reload replays Y before X when `hash(Y) < hash(X)` bytewise. The SPV tip is now Y.
4. `BtcAnchorDepth`/`IsBuried` for a Bitcoin block on X now return "not on the active chain", where before the restart they returned depth 1. `UpdateFloorBackingLocked` evaluates against the new tip.

**Attack Requirements and Assumptions:**
- Needs an equal-work Bitcoin fork at the SPV tip at the moment of restart (natural, or relayed by the untrusted sidecar, but it requires real Bitcoin PoW), plus a restart inside that window.
- The difference only affects Bitcoin blocks at or above the fork point, that is, the contested top block. Anchor acceptance needs a minimum burial depth above 1, so no anchor decision is likely to flip. The difference disappears when the next Bitcoin header extends either branch.

## Impact on Users
No practical impact today. This is a determinism gap: the SPV view the node acts on after a restart is not reproducible from the recorded headers. Any future consumer that uses the SPV tip itself (for example, conflict detection against the tip, or depth-1 decisions) would inherit it.

## Technical Details / Code Analysis
`node/src/anchor/spv_chain.cpp:126-131`:
```cpp
  n.chain_work = parent->chain_work + GetBlockProof(h.bits);
  const arith_uint256 new_work = n.chain_work;
  m_index.emplace(hash, std::move(n));

  if (new_work > TipWork())
    SetTip(hash);
```
`node/src/storage/block_db.cpp:45-51` (persist key: height, then hash; no sequence number):
```cpp
std::string BtcSpvHeaderKey(uint64_t height, std::span<const uint8_t> hash32) {
  std::string k(1, 'S');
  for (int i = 7; i >= 0; --i)
    k.push_back(static_cast<char>((height >> (8 * i)) & 0xff));
  k.append(reinterpret_cast<const char*>(hash32.data()), hash32.size());
  return k;
}
```
`node/src/node/node_context.cpp:1515-1525` (replay in key order with the current wall clock):
```cpp
  const int64_t now = GetTime<std::chrono::seconds>().count();
  size_t replayed = 0;
  for (const auto& rec : persisted) {
    if (rec.height <= m_btc_spv->CheckpointHeight())
      continue;
    const auto hdr = specie::spv::BtcHeaderFromBytes(rec.header);
    if (!hdr)
      continue;
    if (m_btc_spv->AddHeader(*hdr, now) == specie::spv::SpvHeaderChain::Accept::Accepted)
      ++replayed;
  }
```

## Reproduction
None. To confirm: in a unit test, configure an SPV chain on regtest-style parameters (`no_retargeting`), submit two sibling headers X then Y at the same height with equal bits, where `hash(Y) < hash(X)`. Record `TipHash()`, destroy the `NodeContext`, reopen it on the same datadir, and compare. The tip is expected to change from X to Y.

## Recommendations
Make the tie-break independent of replay order. Either persist the SPV tip hash (or an arrival sequence number) and restore it, or use a deterministic tie-break in `AddHeader` (for example, on equal work, prefer the lower hash) so live and replayed selection agree. Replay persisted headers without the wall-clock drift check, since they were already accepted.

## Validation Information
