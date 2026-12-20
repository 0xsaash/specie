# Persisted Bitcoin SPV headers are not bound to the checkpoint they were accepted under, so a changed checkpoint silently drops them on restart

**Severity**: Info
**Impact**: When a node restarts with a different Bitcoin SPV checkpoint (an operator `-btcanchorcheckpoint` change or a release whose default checkpoint changed), it silently discards some or all of the SPV headers it had durably accepted. The SPV view and the floor-backing status then differ from those the node held before the restart, which is node-local configuration changing state the property requires to be a function of recorded inputs.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp:1509-1530` (`RestorePersistedBtcSpvLocked`), `node/src/node/node_context.cpp:1484-1507` (`UpdateFloorBackingLocked`), `node/src/node/init.cpp:375-417` (checkpoint selection), `node/src/storage/block_db.cpp:45-51,571-595` (`BtcSpvHeaderKey`, `ReadBtcSpvHeaders`), `node/src/anchor/spv_chain.cpp:35-56,69-81,94-133,175-196` (constructor, `MedianTimePast`, `AddHeader`, `OnActiveChain`/`Depth`)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#consumption-of-the-anchoring-finality-floor/bitcoin-spv-view-consistency-across-restart/replay-under-recorded-acceptance-conditions`
**Violates security property:** `security-properties.md#consumption-of-the-anchoring-finality-floor/bitcoin-spv-view-consistency-across-restart/replay-under-recorded-acceptance-conditions`
**In scope of audit?** Yes. The property names the Bitcoin SPV header chain as state that must be a deterministic function of durably recorded inputs, identical across restart, and independent of node-local configuration.

## Description
`SubmitBtcHeaders` stores each accepted header under `'S' || height_be64 || hash32`. The height is the one the tracker computed from the checkpoint height in use at the time (`HeightOf`). No record says which checkpoint (hash and height) the headers were accepted under, and the floor record (`FinalityFloorRecord`: height, identity, btc block height/hash/txid) does not record it either.

At startup, `init.cpp` builds the tracker from whichever checkpoint is configured now: the operator's `-btcanchorcheckpoint`/`-btcanchorcheckpointheight`, or the release default in `chainparams.cpp:154-156`. `RestorePersistedBtcSpvLocked` then replays every record against that tracker:

```cpp
// node/src/node/node_context.cpp:1515-1525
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

Every non-`Accepted` outcome is skipped without a log line, and nothing compares the replayed set with the stored set. With a different checkpoint, three things can happen:
1. **Higher checkpoint on the same chain.** Records at or below the new height are skipped. The stored header at the new height is not loaded, because the checkpoint itself replaces it. Records above it link and replay. Any Bitcoin block below the new checkpoint, including the floor's backing anchor block, is no longer in the tracker.
2. **Checkpoint not on the stored chain, or a wrong `-btcanchorcheckpointheight`.** The first record above the checkpoint returns `NoParent`, and so does everything after it. The whole persisted view is dropped, and the only trace is that the "restored N header(s)" log line is missing.
3. **Different median-time-past window.** `MedianTimePast` stops at the checkpoint (`spv_chain.cpp:69-81`). Moving the checkpoint changes the window for the first headers above it. A header Bitcoin allows (time above MTP-11 but below its parent's time) can then fail `BadTime` on replay and orphan all its descendants. This is the mechanism of the existing `spv-median-time-past-truncated-at-checkpoint-not-bitcoin-exact` issue, here triggered by a configuration change rather than at first acceptance.

The SPV view feeds two consumers:
- `UpdateFloorBackingLocked`, which marks the floor unbacked when `Depth(m_floor_btc_block_hash)` is absent once the SPV tip is high enough. That raises the `FINALITY FLOOR UNBACKED` warning in `getfinalityinfo` and `BuildWarnings`.
- `submitanchor`'s depth (`BtcAnchorDepth`), which gates future floor raises and conflict latches.

The floor value and the latched conflicts are restored from their own records, so decisions already acted on do not change.

## Attack Scenario and Steps
This is an operator/environment event, not an adversary action:
1. A testnet node uses the release default checkpoint C1 at Bitcoin height 977760. It accepts and persists headers up to 977760+5000 and raises its floor on an anchor in the Bitcoin block at 977760+4000.
2. The operator restarts with `-btcanchorcheckpoint=<C2> -btcanchorcheckpointheight=981792`, where C2 is the persisted header at that height (a later retarget boundary on the same chain), for example to speed up a sidecar resync. Alternatively, a new release ships a later default checkpoint.
3. On restart, records up to 981792 are skipped. The floor's backing block at 981760 is no longer tracked. Once the SPV tip is at least 981760+5, `UpdateFloorBackingLocked` sets `m_floor_unbacked = true`, and the node raises a false `FINALITY FLOOR UNBACKED` warning.
4. If C2's height does not match its header, or C2 is not on the stored chain, every persisted header is dropped. Later `submitbtcheaders` batches that extend the old tip get `NoParent`, and floor raises return AwaitingSync until the sidecar re-feeds from C2.

**Attack Requirements and Assumptions:**
- The checkpoint must differ between two runs on the same datadir. This takes an operator flag change or a binary upgrade. The default checkpoint is fixed per binary.
- No remote attacker can cause this. The adversary model treats operator procedures as events that state must stay consistent across.

## Impact on Users
- A spurious "floor unbacked" warning appears, or a real one is cleared, depending on configuration rather than on Bitcoin.
- Floor raises and conflict latches are delayed until headers are re-fed.
- No floor is lowered and no Specie chain state diverges, hence Info.
- The silent drop also hides real corruption: a store whose headers no longer link replays as "nothing to restore".

## Technical Details / Code Analysis
- Key format: `block_db.cpp:45-51` stores no checkpoint id. `ReadBtcSpvHeaders` (571-595) returns records in (height, hash) order.
- The tracker root is set only from configuration (`spv_chain.cpp:35-56`, `init.cpp:375-417`). `-btcanchorcheckpoint` is accepted on value-bearing networks subject only to the 2^64-work and positive-height checks (`init.cpp:392-399`). Nothing checks it against what the datadir was built with.
- `OnActiveChain` returns false below the checkpoint (`spv_chain.cpp:175-181`), so `Depth` is `nullopt` for any block below a raised checkpoint. `UpdateFloorBackingLocked` (1484-1507) then flags the floor unbacked.

## Reproduction
None (no toolchain in this container). A unit test in the style of the existing SPV restore tests would confirm it:
1. Start a `NodeContext` with checkpoint C1 and submit 3×2016 headers.
2. Raise a floor backed by a block at C1+2016+10.
3. Restart with checkpoint C2 = C1+2·2016 (the persisted header at that height), and assert that `BtcAnchorTipHeight()` and `IsFloorUnbacked()` match the values before the restart. Both are expected to differ.
4. Repeat with C2 off-chain and assert the tip falls back to C2 with no error.

## Recommendations
- Persist the checkpoint hash and height with the SPV header set (for example an `SC` key written in the same batch as the first headers).
- At startup, if the configured checkpoint differs, either refuse with an explicit message or re-root only if the new checkpoint is a persisted header on the stored active chain, and record the change.
- Count and log records that fail to replay. Treat a non-empty store that replays to zero headers as a fault rather than a fresh start.

## Validation Information
[This section is to be filled in only by the issue-validator agent]
