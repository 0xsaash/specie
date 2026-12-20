# Sub-property Audit Run: SPV best-chain selection and Bitcoin reorganization effects

**Batch**: `security-properties.md#consumption-of-the-anchoring-finality-floor/bitcoin-spv-view-consistency-across-restart`, the two unticked children

**Items audited**:
- A (Deterministic Bitcoin best-chain selection): the argument closes except for one gap.
  - Holds: most-work selection, the active-vector invariant through Bitcoin reorgs, decision-time depth for raises and latches (re-read under `cs_main` in the same acquisition as the decision), and replay of unequal-work views.
  - Gap: the tie rule is first-seen (strict `>` in `SpvHeaderChain::AddHeader`). It therefore depends on arrival order and feed source when live, and on (height, hash) key order on replay. Same root cause as the existing `spv-header-reload-order-changes-equal-work-tip-across-restart`, so not re-filed.
- B (Bitcoin reorganization effects on anchoring state): partly closes.
  - Holds: a Bitcoin reorg never lowers the floor (the only setter is a max, and the SPV path only sets a status flag) and never drops a latch (no SPV path touches `m_anchor_conflicts`).
  - Holds by delegation: the node holds no pending anchors, so re-evaluation is the sidecar's resubmission (out of scope).
  - Two new Info gaps filed, both on "recorded evidence sufficient to reproduce":
    - The floor's backing cannot be re-established after a Bitcoin reorg moves the anchor into another block (`AlreadyFinal` path).
    - The conflict latch records no Bitcoin block, depth or min-confs, so it cannot be re-evaluated after a Bitcoin reorg.
  - Existing issues cover min-confs not being persisted and the bare startup record.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Most-work selection over the known header set`. Holds. Each accepted header compares its cumulative work with the tip work, and the tip switches only on strictly greater work. Because work is monotone along a branch and a header is admitted only on top of a known parent, the tip is always the maximum-work node (ties excepted).
- Inside A: `Active-vector (m_active) equals the ancestor path of the tip after any Bitcoin reorg`. Holds (SetTip induction, argued below).
- Inside A: `Deterministic tie rule (independent of arrival order, feed source, replay order)`. Does not hold. Existing issue.
- Inside A: `Depth for raise and latch evaluated at decision time against the current SPV view`. Holds.
- Inside A: `SPV view mutations serialized with decisions and with restore`. Holds: `SubmitBtcHeaders`, restore and the raise and latch checks all run under `cs_main`, and restore (Startup, init.cpp:538) precedes RPC start (init.cpp:609).
- Inside B: `Bitcoin reorg never lowers the floor`. Holds.
- Inside B: `Bitcoin reorg never drops or alters a latch`. Holds.
- Inside B: `Pending anchors re-evaluated after Bitcoin reorg`. Node holds none. Delegated to the sidecar (out of scope) plus resubmission (existing issue `submitanchor-collapses-multi-anchor-tx-…`).
- Inside B: `Floor backing re-established from equivalent evidence after a Bitcoin reorg`. Does not hold (new Info).
- Inside B: `Latch records the Bitcoin evidence it was decided on`. Does not hold (new Info).
- Inside B: `Floor record carries its evaluation parameters`. Does not hold for min_confs and for the startup bare record (existing issues).

**Context loaded**:
- Code:
  - `node/src/anchor/spv_chain.cpp` (all).
  - `anchor_watcher.cpp` (`AnchorState::Observe`), `anchor_verify.cpp` (`NodeVerifyAnchors`), `anchor_sync.cpp` (`Poll`, `IsAnchorSubmitTerminal`), `tool/anchord.cpp` feed and submit loop.
  - `node/src/node/node_context.cpp`: Startup 667-777, 1260-1655 (raise, latch, clear, backing, restore, `SubmitBtcHeaders`, depth accessors).
  - `chainstate_manager.hpp:136-139` (`SetFinalityFloor` is a max).
  - `storage/block_db.hpp` (`AnchorConflictRecord`).
  - `rpc/node_rpc.cpp`: `submitanchor` 2540-2719, `getfinalityinfo` 3015-3050, `BuildWarnings` 3551-3575.
  - `node/init.cpp`: Startup and RPC ordering.
  - Test `node_context_tests.cpp` 2259-2304.
- Spec: `specie-data-structures-spec.tex` def:btcanchor and rule:btcfinality (1597-1648); `docs/security/SECURITY-PROPERTIES.md` 120-135; `SPEC-COMPANION.md` 388-396; `docs/security/anchor-conflict-runbook.md`; `RESTART-RECOVERY.md` floor row.
- Failure modes: 225-252 (floor record parameters, deferred anchors, SPV reproducibility, tie rule, competing-branch persistence, Bitcoin reorg effects).
- Prior run consulted: `anchoring-spv-evidence-order-operator-inputs.md`.
- Prior issues consulted: `spv-header-reload-order-…`, `spv-persisted-headers-not-bound-to-checkpoint-…`, `floor-btc-backing-min-confs-not-persisted-…`, `startup-checkpoint-floor-raise-persists-bare-record-…`, `submitanchor-collapses-multi-anchor-tx-…`.

## Argument summary

### A: Deterministic Bitcoin best-chain selection
Claim, strongest reading: at every instant, the SPV view is the most-work chain over the set of headers the node has accepted, with a tie rule that is a function of that set alone, not of the order or source the headers came from. This holds live and on replay. Every raise or latch reads depth from that view at the moment of the decision.

1. **Admission.** `AddHeader` (spv_chain.cpp 94-133) admits a header only if:
   - it is not a duplicate and its parent is known;
   - version ≥ min, time > MTP(parent), and time ≤ now + drift;
   - bits == `ExpectedBits(parent)`, which depends only on the ancestry;
   - PoW is valid.

   Cumulative work = parent work + `GetBlockProof(bits)`, which is strictly positive for any accepted bits. Work is therefore strictly increasing along any branch.
2. **Most-work tip.**
   - Invariant: `m_tip` has maximal cumulative work among indexed nodes. Base case: the checkpoint alone.
   - Step: a new node N can exceed the current maximum only through its own work, since no other node's work changes. The tip switches iff work(N) > TipWork (line 130).
   - So the tip is a maximum-work node, and among equal-maximum nodes it is the one admitted first.
3. **Active vector through a Bitcoin reorg.** `SetTip` (135-147) resizes `m_active` to the new tip's offset, then walks parents overwriting `m_active[idx]` until it meets an entry that already holds that hash, or reaches the checkpoint.
   - Before the call, `m_active` is the old tip's path. Below the fork point the new path shares entries, so the walk stops there.
   - Above the fork, every slot is overwritten. Slots added by growing start as zero, which never equals a real hash, so they cannot cause an early stop. Truncation removes slots above the new tip.
   - Afterwards `m_active` is exactly the new tip's ancestor path. `OnActiveChain`/`Depth` (175-196) index into it, so `Depth(x) = TipHeight − h(x) + 1` iff x is on the most-work path. A heavier but shorter branch truncates correctly.
   - This also covers the spec's "h_btc,tip − h_btc,anchor + 1" (def:btcanchor).
4. **Decision-time depth.**
   - `RaiseFinalityFloorForBtcAnchorEx` (node_context.cpp 1334-1377) reads `m_btc_spv->Depth(btc_block_hash)` under `cs_main`, in the same acquisition as the Specie active-chain, settled-chain, successor-work and record-write steps (`RaiseFinalityFloorLocked`).
   - `RecordAnchorConflictIfStillConflicting` (1410-1441) does the same for latches.
   - The SPV view is mutated only in `SubmitBtcHeaders` and restore, both under `cs_main`.
   - The earlier `BtcAnchorDepth` read in `submitanchor` (separate lock) only classifies the result. A stale classification can only defer an action (NotDeepEnough means no action). It cannot cause one, because every action re-reads depth.
   - The Merkle check is against `hdr->merkleRoot`. The raise and latch use `hdr->Hash()`, which commits all 80 bytes, so the header checked and the header on the chain are the same.
   - Holds, as rule:btcfinality requires ("rechecked atomically with respect to chain changes").
5. **Replay.**
   - Every accepted header, including side branches, is persisted under `S‖BE64(h)‖hash` in the same `cs_main` hold. Persist failure is log-only (existing issue).
   - Restore runs in Startup before the RPC server starts (init.cpp 538 vs 609), so no live header interleaves with the replay.
   - Key order puts parents before children, so every record links. The contextual checks (MTP, bits) are functions of the ancestry, so the replayed index equals the live index, except where the wall clock or checkpoint changed (existing issues).
   - By step 2, the replayed tip equals the live tip whenever the maximum work is unique.
6. **Gap: the tie rule.**
   - When two nodes have equal maximum work, the live tip is the first one admitted. Arrival order depends on the feed: the sidecar's own first-seen tracker, Esplora vs bitcoind, or an operator's `submitbtcheaders`.
   - The replayed tip is the one with the lower (height, hash) key. Equal work at different heights is possible across a retarget boundary.
   - So two honest nodes, or one node across a restart, can hold different SPV tips over identical header sets. This affects depth only for blocks above the fork point.
   - Consequence today: with min_confs ≥ 6 off regtest, a raise or latch decision differs only if an equal-work tie persists ≥ 6 blocks deep. That needs sustained Bitcoin hashpower parity, which is impractical. The backing status can differ for a contested top block.
   - The spec says only "greatest-work"; the tie requirement comes from the property paragraph.
   - Same root cause as `spv-header-reload-order-changes-equal-work-tip-across-restart` (whose recommendation already proposes a deterministic hash tie-break), so not re-filed.
   - Test that would confirm: feed two equal-work siblings to two `SpvHeaderChain` instances in opposite orders and compare `Tip()`, then compare each with a fresh instance replayed in key order.
7. **Feed-source content.** The node follows the most-work header set it was given. A supplier that withholds a heavier branch can keep a node on a lighter Bitcoin branch. That is an SPV eclipse, inherent in the design and acknowledged by the spec ("whose earlier history the node cannot establish"). The node's state is still a deterministic function of what it recorded, and a raise still needs id == the active id at H. Not a state-consistency gap.

### B: Bitcoin reorganization effects on anchoring state
Claim, strongest reading: when the Bitcoin best chain switches away from, or un-buries, an anchor's block:
- (i) the floor never decreases;
- (ii) no latch is removed or altered;
- (iii) anchors not yet acted on are re-evaluated against the new chain;
- (iv) the durable records suffice to reproduce every floor and latch the node acted on, and to re-check their Bitcoin backing against the new chain, identically across restart.

1. **(i) Floor.**
   - The only floor setters are `RaiseFinalityFloorLocked` (record first, then `SetFinalityFloor`) and Startup's `floor0 = max(persisted, ws)`. `ChainstateManager::SetFinalityFloor` is itself `if (height > m_finality_floor)`.
   - The SPV path (`SubmitBtcHeaders` → `UpdateFloorBackingLocked`) touches only `m_floor_unbacked`.
   - Spec: "An anchor does not ... automatically lower an established floor after a Bitcoin reorganization" (SECURITY-PROPERTIES.md 128-130; rule:btcfinality "does not lower F"). Holds.
   - Unit test `node_context_tests` 2259-2304 checks `FinalityFloor()==2` after a heavier Bitcoin branch.
2. **(ii) Latches.** `m_anchor_conflicts` has three writers: Startup restore (701-703), `RecordAnchorConflict` (1396) and `ClearAnchorConflict` (1480). None runs on the SPV path. Holds. (The cap and persist faults are existing issues.)
3. **(iii) Pending anchors.**
   - The node keeps no anchor queue. `NodeVerifyAnchors` builds a throwaway `AnchorState` per call.
   - Anchors classified NotDeepEnough, AwaitingSpecieDepth or NotYetValidated are re-evaluated only if resubmitted. Every resubmission re-derives depth from the current SPV view, so a reorged-out block yields "not on the verified chain" (submitanchor 2588-2595) and can never act.
   - The sidecar drops pending entries whose block left its chain and re-ingests the transaction from the new block within its rescan window (anchor_sync.cpp 125-140, 32-60). That is sidecar state, out of scope.
   - The node's floor therefore depends on resubmission; the multi-anchor collapse is already filed. Holds by delegation, as far as node state goes.
4. **(iv) Recorded evidence.**
   - Floor record = {H, id_H, BTC height, BTC hash, txid}. Missing: min_confs (existing Info) and, on the startup checkpoint path, everything (existing Info).
   - **New gap 1:** after a Bitcoin reorg replaces block X, a re-mined anchor (or another matching anchor at H) in block Y is answered `AlreadyFinal`, both in `Observe` (H ≤ floor) and in `RaiseFinalityFloorLocked` (height ≤ cur). The backing is never updated, so the floor stays "unbacked" with a stale record until a higher raise. Filed as Info.
   - **New gap 2:** `AnchorConflictRecord` = {H, our_id, anchored_id, txid}. The BTC block hash and min_confs that gated the latch are dropped. After a Bitcoin reorg removes the conflicting anchor, nothing re-checks the latch, which the floor does get. The runbook's premise ("buried ≥6 … on your node's own chain") then cannot be verified. Filed as Info.
   - Determinism across restart: the latch is restored verbatim, and `m_floor_unbacked` is recomputed from the replayed view. These are equal across restart, subject to the existing SPV-replay issues.
5. **Observation (not filed).** `UpdateFloorBackingLocked` returns early when `TipHeight < hx + need − 1` and leaves `m_floor_unbacked` at its previous value.
   - `BtcFloorBackingStatus` checks the same condition first and reports "awaiting-spv-catchup". But `IsFloorUnbacked()`, the `getfinalityinfo.floor_unbacked` field and the warnings read the stale flag.
   - The flag starts false after a restart, so in this state its value differs across restart.
   - Reaching this state needs the SPV tip height to drop below the floor backing's height + need − 1. That requires a heavier but shorter Bitcoin branch (across a retarget) or a partial replay (existing issues). Recorded only.

## Issues filed
- `/workspace/audits/state-consistency/issues/plausible/floor-backing-never-reestablished-after-bitcoin-reorg-moves-anchor.md` (Info, B)
- `/workspace/audits/state-consistency/issues/plausible/anchor-conflict-latch-records-no-bitcoin-block-cannot-be-reevaluated-after-bitcoin-reorg.md` (Info, B)

Existing issues cited (same root cause, not re-filed): `spv-header-reload-order-changes-equal-work-tip-across-restart` (A tie rule), `floor-btc-backing-min-confs-not-persisted-backing-status-differs-across-restart` and `startup-checkpoint-floor-raise-persists-bare-record-dropping-backing-metadata-ram-keeps` (B, floor record parameters), `submitanchor-collapses-multi-anchor-tx-to-one-terminal-status-dropping-deferred-anchors` (B, re-evaluation through resubmission), `spv-header-persist-failure-only-logged-ram-chain-ahead-of-durable-record`, `spv-persisted-headers-not-bound-to-checkpoint-silently-dropped-when-checkpoint-changes`.

## Unanchored findings
None.

## Out-of-batch findings
- Stale `m_floor_unbacked` under the early return in `UpdateFloorBackingLocked` (B.5). Status only.
- A latch recorded for H > floor (the id mismatch is checked before the successor-depth gate) is never re-checked after a Specie reorganization that makes `anchored_id` the active block at H. This concerns Specie reorgs, not Bitcoin reorgs; suggest it as an item under "Floor raise preconditions" or the latch subtree.

## Out-of-scope observations
- Sidecar: a retried anchor whose Bitcoin block was reorged out is resubmitted with the old header. The node throws "not on the verified chain", and the sidecar treats the throw as retryable (`o.threw`), so the entry occupies the retry list until it is evicted by the cap. Sidecar state is out of scope.

## Missing from targets
None for this batch.

## Items to add to enumeration lists (proposals only)
- **To `security-properties.md`**, under "Bitcoin reorganization effects on anchoring state":
  - `Floor backing refreshed from equivalent evidence — a verified anchor matching the active block at H ≤ F whose recorded backing is no longer buried replaces the recorded backing (durably), so the backing status reflects the evidence the node holds.`
  - `Latch evidence recorded and re-checkable — each conflict latch records the Bitcoin block and depth threshold it was decided on and reports its current Bitcoin backing without being removed.`
- **To `failure-modes.md`**:
  - `Monotone-guard early return skips metadata refresh: a "height ≤ current" short-circuit in a monotone update returns before refreshing evidence fields attached to the current value, so stale evidence persists after the evidence changes.`
  - `Status flag left stale on an early return: a recomputation that returns early for an "insufficient view" condition leaves the previous boolean in place, so consumers that read the flag directly disagree with consumers that re-derive status, and the flag differs across restart.`
- **To `code-locations.md`**:
  - `node/src/chainstate/chainstate_manager.hpp:136-139` `SetFinalityFloor` (max-only setter).
  - `node/src/anchor/anchor_watcher.cpp:61-90` `AnchorState::Observe` (H ≤ floor → AlreadyFinal/Conflict ordering).
  - `node/src/storage/block_db.hpp:116-121` `AnchorConflictRecord` fields.
- **To `spec-statements.md`**:
  - `docs/security/SECURITY-PROPERTIES.md` ~128-130: "An anchor does not switch the active branch, skip native block validation or automatically lower an established floor after a Bitcoin reorganization."
  - `docs/spec/SPEC-COMPANION.md` ~391-393: "a deep Bitcoin reorg can undermine agreement on accepted anchors without automatically lowering an already-established local floor".
  - Runbook "What it means": the alert denotes an anchor "buried ≥6 Bitcoin confirmations on your node's own PoW-verified Bitcoin chain".

## Ambiguities / uncertainties
- The spec defines no tie rule for equal-work Bitcoin tips. A's "independent of arrival order" is the audit's requirement, derived from the property paragraph.
- Whether "recorded evidence sufficient to reproduce every latch" requires the Bitcoin block, or only the latch's own content. I took the stronger reading, which needs the Bitcoin block, given the runbook's claim and the asymmetry with the floor. Both new issues are Info: they affect alerts and status only.
- No code was run (no compiler). Each issue names the unit-test extension that would confirm it.
