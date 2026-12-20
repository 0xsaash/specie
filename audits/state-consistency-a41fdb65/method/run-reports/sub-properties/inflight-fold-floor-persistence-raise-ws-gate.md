# Sub-property Audit Run: in-flight fold results; floor persistence, raise preconditions, weak-subjectivity gate

**Batch**: `security-properties.md#coverage-cursors-and-aggregate-storage/in-flight-fold-results-bound-to-their-target`, `#consumption-of-the-anchoring-finality-floor/floor-monotonicity-and-persistence`, `#consumption-of-the-anchoring-finality-floor/floor-raise-preconditions`, `#consumption-of-the-anchoring-finality-floor/weak-subjectivity-checkpoint-gate`

The operator put A in this batch with B–D. A shares no code with B–D, so I argued it separately.

```
Items audited:
- A (In-flight fold results bound to their target): argument closes. The store key is the header hash of the exact block_wire that was folded. Trailing advance and the cursor note re-check active-at-H by hash under cs_main. Adoption re-evaluates the branch under cs_main. A non-active result is stored hash-keyed but not counted (spec I7). Residual gaps belong to existing issue producer-commit-stores-unverified-aggregate-counted-as-coverage.
- B (Floor monotonicity and persistence): argument closes. The one runtime raise does a synced write before the RAM set. RAM only rises, and the durable record is written only above the RAM floor. Startup takes max(persisted, checkpoint), checks the identity of the persisted floor block against the recovered active chain, and refuses on a wrong-length or out-of-range record, all before the first activation.
- C (Floor raise preconditions): argument closes for the floor. Every acceptance condition is re-checked in one cs_main acquisition against CChain at decision time: SPV depth, H+k Specie depth, settled-chain, successor work, and id at H. Activation never releases cs_main. Conflicts never cause a reorg. The durability gaps in the latch are already filed (anchor-conflict-latch-held-in-ram-when-persist-fails-lost-on-restart, malformed-anchor-conflict-record-silently-dropped-at-startup, fatal-latch-not-consulted-by-anchor-spv-rpc-durable-writes). The 256-entry cap is recorded as an observation, not filed.
- D (Weak-subjectivity checkpoint gate): argument closes, but the code is dormant (nAnchorFloorHeight = 0 on every network). The gate is installed only at the configured height and before first activation. It compares against root_at(H0) recomputed from the candidate's own header ancestry (or from a header-rebuilt archive, accepted only when its last leaf is that candidate). The startup interaction with the persisted floor never lowers the floor. Existing Info issue weak-subjectivity-gate-maps-uncomputable-root-to-invalid applies.
Items deferred:
- (none)
Items skipped:
- (none)
```

**Items audited** (readback):
- A (In-flight fold results bound to their target): argument closes. See above; cites `node_producer_env.hpp:Assemble/Commit`, `producer_driver.cpp:DriveToTarget`, `node_context.cpp:CommitAggregate/NoteProducerCoveredIfActive/ProduceBundleUpTo/NoteAggregateAdopted`, and FOLD-PRODUCER §6 I5/I7.
- B (Floor monotonicity and persistence): argument closes. Cites `node_context.cpp:RaiseFinalityFloorLocked` (1270-1320) and `Startup` (667-779, first activation at 841); `block_db.cpp:Write/ReadFinalityFloorRecord/HasFinalityFloorKey` (390-454); `chainstate_manager.hpp:SetFinalityFloor`; RESTART-RECOVERY `#rr-finality-floor`; `#ds-btcfinality-floor-raise`.
- C (Floor raise preconditions): argument closes for the floor. Durability gaps in the conflict latch are covered by existing issues. Cites `RaiseFinalityFloorForBtcAnchorEx` (1334-1377), `RecordAnchorConflictIfStillConflicting` (1410-1441), the `submitanchor` handler (`node_rpc.cpp` ~2585-2660), `spv_chain.cpp:Depth`, `chainstate_manager.cpp:ActivateBestChain/ValidateReorg/GetBlockAtHeight`; `#ds-btc-anchor-acceptance`, `#ds-btcfinality-floor-raise`, `#ds-btcfinality-no-raise-preconditions`.
- D (Weak-subjectivity checkpoint gate): argument closes (dormant). Cites `Startup` 719-779, `FrontierRootOfAncestry` (1138-1187), `HistoryService::RootAtCount`, `HistoryAccumulator::Recover/AuthenticatedRootAt`, `ChainstateManager::ConnectTip` 778-783; `#csm-ws-checkpoint-miss`, `#code-anchor-checkpoint-gate-params`.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Fold result keyed by the folded block's own identity`. The key is derived from the folded block_wire, not from a height re-read. Closes.
- Inside A: `Post-fold effects gated on current activity`. Trailing-replica advance, the producer cursor note and adoption each re-check the block's place on the active chain, by hash, under cs_main, at the moment they act. Closes. (The trailing advance has a benign check-then-act window; see argument.)
- Inside A: `Non-active fold result is stored but not counted`. This follows spec I7. Coverage is the active-branch hash walk, so a stored side-branch aggregate counts only after a flip-back. Closes.
- Inside B: `Durable record never lowered`. Every write of the `AF` key is either a raise above the RAM floor or the startup checkpoint write when checkpoint > persisted. Closes.
- Inside B: `Persisted floor bound to the recovered chain`. The identity check at startup runs before the first activation. Closes.
- Inside C: `All acceptance checks in one lock acquisition with the raise`. Closes.
- Inside C: `Every detected, still-conflicting anchor is latched`. **Does not hold** at the 256-entry cap, and not when the persist fails (existing issue). The cap is not a replay divergence (see Out-of-scope observations).
- Inside D: `Gate compares against an authoritative root`. Closes.
- Inside D: `Startup check and floor install ordered before activation`. Closes.

**Context loaded**:
- failure-modes.md: "Finality floor consumed inconsistently" (all children, lines 220-252), "Fold producer inputs or results bound to the wrong block, branch or call" (216-218), paired records and log-only writes (96-103), corrupt record read as absent (113).
- spec-statements.md: `#rr-finality-floor`, `#ds-btc-anchor-acceptance`, `#ds-btcfinality-floor-raise`, `#ds-btcfinality-no-raise-preconditions`, `#ds-btcfinality-no-disconnect-below-floor`, `#csm-ws-checkpoint-miss`, `#code-finality-floor-*`, `#code-anchor-checkpoint-gate-params`, `#code-floor-raise-settled-chain-gates`, FOLD-PRODUCER §1a/§1b/§3/§4/§5/§6 (I1, I5, I7, I8)/§7b/§8a.
- Code: `node/src/node/node_context.cpp` (Startup 640-860, FrontierRootOfAncestry/FrontierRootAt, HeaderIdAtHeight, floor raise and conflict 1262-1520, SPV restore, ActiveBlockId, CommitAggregate, NoteAggregateAdopted, ProducerThreadLoop, ProduceBundleUpTo, NoteProducerCoveredIfActive); `node/node_producer_env.hpp` (whole file); `consensus/fold/producer_driver.cpp` (whole file); `consensus/fold/witness_emitter.cpp` (pinned-root check); `chainstate/chainstate_manager.{hpp,cpp}` (SetFinalityFloor, ActivateBestChain, ValidateReorg, TrySwitchToNewTip, GetBlockAtHeight, ConnectTip, DisconnectTip, RecalculateBestHeader); `storage/block_db.cpp` (floor record); `node/history_service.hpp`, `node/history_accumulator.hpp`; `anchor/anchor_watcher.cpp:AnchorState::Observe`; `anchor/spv_chain.cpp:Depth`; `rpc/node_rpc.cpp` submitanchor; `node/node_run_main.cpp` (test harness); `chainstate/chainparams.cpp`.
- Existing issues read as research: producer-commit-stores-unverified-aggregate-counted-as-coverage, adopted-aggregate-above-tip-or-on-side-branch-loses-coverage-on-restart, weak-subjectivity-gate-maps-uncomputable-root-to-invalid, anchor-conflict-latch-held-in-ram-when-persist-fails-lost-on-restart, malformed-anchor-conflict-record-silently-dropped-at-startup, fatal-latch-not-consulted-by-anchor-spv-rpc-durable-writes, duplicate-cblockheader-gethash-definitions-odr. Prior run log `finality-floor-isolation-serialization-light-client.md` (parent node).

## Argument summary

### A — In-flight fold results bound to their target

**Claim, made precise.** A fold for height H runs off-lock, for seconds to minutes. Suppose it completes after a reorg (or invalidation) has replaced the active block at H. Then (i) the result must be recorded only under the identity of the block that was actually folded, never under the block now at H. (ii) Nothing that treats it as coverage, advances producer state or adopts it as the active aggregate may act unless that block is on the active chain at the moment of acting. Adversary: a miner who reorganizes during the fold, or the environment (crash mid-fold).

**Ambiguity.** The sub-property says a late result is "committed only if that block is still eligible". FOLD-PRODUCER §6 I7 says a late `FOLD(H)` "MUST be committed (obeying I5), never discarded". I read "committed" in the sub-property as committed *to coverage/cursor/trailing/adoption*. The hash-keyed store write itself is required by I7 and is harmless, because coverage is a branch-relative walk. If the coordinator means the store write, the sub-property contradicts the spec.

**Steps.**
1. *Inputs pinned to one block.* `NodeProducerEnv::Assemble` reads `anchor = ActiveBlockId(H)` once. It reads parent hash, parent root, `prev_agg` (by parent hash), effects, ring witness, block wire and bridge witnesses **by `anchor`**, then re-checks `ActiveBlockId(H) == anchor`. `AssembleWitnessBundle` refuses (`BundleStale`) unless `trailing_view.Root() == parent_state_root` (`witness_emitter.cpp:385`). The bundle and `block_wire` therefore describe exactly the block `anchor`. This is the sibling "fold producer inputs" item; I re-checked it only as far as A needs.
2. *Result key equals the folded block.* `DriveToTarget` passes the same `block_wire` it folded to `env.Commit(H, block_wire, agg)` (`producer_driver.cpp:66-72`). `Commit` derives `id = hdr.GetHash()` from that wire (`node_producer_env.hpp:158-166`) and writes `CommitAggregate(id, agg)`. The key is a function of the folded bytes, not a fresh height read. A reorg between fold and commit cannot redirect the key. (This assumes the single-`GetHash` link resolution that existing issue duplicate-cblockheader-gethash-definitions-odr records as fragile. Not re-filed.)
3. *Store write is hash-keyed and does not imply coverage.* Producer coverage `Cov()` walks `ActiveBlockId(h+1)` and probes the store by that id (`node_producer_env.hpp:55-77`). A stored aggregate for an abandoned block is invisible until that block is active again (I7/§8a ADOPT). The consensus gate's coverage (`CoverageForBranch`/store scan) is likewise branch-relative (sibling items, already ticked).
4. *Effects re-check activity at the moment of acting.*
   - Trailing advance: `Commit` returns early unless `ActiveBlockId(H) == id`. It then calls `m_trailing.CatchUpTo(H)`. There is a check-then-act window: a reorg between the check and `CatchUpTo` makes `CatchUpTo` follow the *new* active chain to H. That is still a correct trailing position (CatchUpTo reverts off-chain blocks and root-checks each apply), and the next `Assemble` re-positions to H'-1 anyway. Benign.
   - Cursor: `NoteProducerCoveredIfActive(H, id)` re-checks `ActiveChain()[H] == id` under one `cs_main` acquisition before writing `m_producer_cursor_height`. That scalar is used only for mining waits and logs, and `ProduceBundleUpTo` overwrites it from the store-derived `Cov()`.
   - Adoption: `ProduceBundleUpTo` reads `top_folded_id = ActiveBlockId(new_cov)` and its bytes under `cs_main`, verifies them off-lock against `DeriveAggVerifyInputs(idx)` (the block's own header-derived inputs), and re-locks. It then calls `NoteAggregateAdopted(idx)`, which decides `m_agg_active` vs `m_agg_acquiring` by `OnSameBranch(A, tip)` **under the re-acquired lock** (`node_context.cpp:4088-4114`). A block made non-active during verification is therefore adopted as "acquiring", the same treatment a relayed side-branch aggregate gets. Never as the active aggregate.
   - Relay: only `ActiveBlockId(h)` ids for `h ∈ (old_cov, new_cov]` are relayed.
   - Activation: `ReconsiderCoverage` and `ActivateBestChain` run under `cs_main` and re-derive everything.
5. *Failure paths.* A store write failure returns false and is retried up to `max_reissue`, then `SystemError`. The cursor does not advance and no block is marked (I5/I6). A crash mid-fold stores nothing; restart re-derives `Cov()` from the store (§8). An invalidated block is disconnected by `InvalidateBlock`, so it is non-active and step 4 gates it out.
6. *Cov memo.* Keyed on (tip hash, gap epoch). Store additions only extend the walk. Erasures bump `m_agg_gap_epoch` (`node_context.cpp:4628-4629`), so the memo cannot overstate after an erase on an unchanged tip.

**Failure-mode cross-check.** "In-flight fold result committed against the wrong block after a reorg, or discarded where it should be kept": neither happens. The key comes from the folded wire, and I7 storage is honoured. "Presence counted as coverage" / unverified producer write overwriting a verified aggregate: real, but already filed as producer-commit-stores-unverified-aggregate-counted-as-coverage (Info). It applies equally to late results, because `CommitAggregate` overwrites a relayed, verified aggregate for the same block, and with in-flight results that is more likely (a peer relays an aggregate for X while our fold of X is running). Not re-filed.

**Verdict:** closes.

### B — Floor monotonicity and persistence

**Claim.** (1) The in-RAM floor never rises before a durable record at least that high exists, except where the value is re-derivable from compiled parameters. (2) Neither the RAM floor nor the durable record ever decreases. (3) At startup the floor is `max(persisted, checkpoint)`, installed before anything can disconnect. (4) A present but undecodable record refuses startup. Adversary: the environment (crash at any point, IO error, corruption).

**Steps.**
1. *Write sites enumerated* (grep, then read each). `AF` is written only by `WriteFinalityFloorRecord` (via `RaiseFinalityFloorLocked`, `node_context.cpp:1304`) and `WriteFinalityFloor` (startup checkpoint, :773). `m_finality_floor` is mutated only by `SetFinalityFloor` (`chainstate_manager.hpp:136-140`, `if (height > m_finality_floor)`), called at :772 and :1310. No erase of `AF` exists in non-test code.
2. *Persist before RAM at runtime.* `RaiseFinalityFloorLocked` builds the record and calls `WriteFinalityFloorRecord`, a synced LevelDB write (`db.Write(..., true)`, `block_db.cpp:408`). On failure it returns `StorageError` **before** `SetFinalityFloor` (:1304-1310). Matches RESTART-RECOVERY `#rr-finality-floor` ("persists before updating RAM") and `#ds-btcfinality-floor-raise`.
3. *Durable record never lowered.* `RaiseFinalityFloorLocked` writes only when `height > cur` (RAM floor, :1281-1283). RAM ≥ persisted always holds: startup sets RAM to `max(P, W) ≥ P`, and RPC and producer threads start only after `Startup` (`init.cpp` 524-600). So every write is strictly above the durable value. The startup write happens only when `floor0 > persisted_floor` (:773).
4. *Startup max with checkpoint.* `floor0 = max(persisted_floor, ws_floor)` (:771). Installed at :772, before `SetCommitSink` (:781) and the first `ActivateBestChain` (:841). No disconnect primitive runs earlier in `Startup`: grep over 416-930 finds no `DisconnectTip`, `ActivateBestChain` or `InvalidateBlock` before :841. Coin-state recovery moves the coin store, not the chain tip. The failed-tip rollback in `ActivateBestChain` therefore already sees the floor (`chainstate_manager.cpp:399-406`).
5. *Checkpoint write failure.* Only warns, but the value is recomputed from compiled `ConsensusParams` on every start. Restart-consistent for a fixed binary (see the observation on releases that change parameters).
6. *Malformed record.* `ReadFinalityFloorRecord` returns false for wrong length (≠ `kRichFloorBytes`) or `height > kMaxValidFloorHeight`. `Startup` refuses when the read fails and `HasFinalityFloorKey()` (`db.Exists`) is true (:669-674). A LevelDB IO error (non-NotFound status) throws `dbwrapper_error` from `Read`/`Exists`, which escapes `Startup`: fail closed, not "absent".
7. *Persisted floor bound to the recovered chain.* With identity present, `Startup` requires the active chain's block at `persisted_floor` to equal the recorded hash, and refuses if the tip is below it (:677-694). A record whose identity bytes are zero (checkpoint-written, legacy) skips this. Correct for the checkpoint record, whose height can legitimately exceed the tip.
8. *Crash points.* (a) Crash after the `AF` write and before the RAM set: restart loads the higher floor. The block at H was on the in-RAM active chain at raise time, and the RAM tip moves only after the commit is durable (`ConnectTip` sets the active tip after `COMMITTED`). So the floor block is on the durable committed chain, and the identity check passes. (b) Crash before the write: the floor was never relied on.

**Gaps.** None in the floor value. Minor items, recorded not filed: the startup checkpoint write replaces a richer record (identity and BTC backing) with a height-only one, so the *backing status* differs across restart. The previous run noted this too; it is dormant. `ReadFinalityFloorRecord` silently maps an out-of-range `btc_block_height` to 0 instead of refusing, which affects only backing metadata.

**Verdict:** closes.

### C — Floor raise preconditions

**Claim.** The floor is raised to H only if, atomically with respect to chain changes, all of these hold:
- the active chain's block at H has id `id_H` (natively validated, hence on CChain);
- the Bitcoin block containing the anchor is on the node's SPV best chain at depth ≥ min_confs (≥ 6 off regtest);
- the active tip is ≥ H + `ANCHOR_SPECIE_FINALIZATION_DEPTH`;
- there is no strictly heavier best header forking below H;
- successor work is ≥ ⌊k/2⌋ × work(H).

A conflicting anchor is durably latched and never moves the tip. Adversary: anyone publishing Bitcoin transactions, Bitcoin miners, the sidecar as untrusted supplier, and a Specie miner reorganizing concurrently.

**Steps.**
1. *Only runtime entry point.* `submitanchor` → `RaiseFinalityFloorForBtcAnchorEx`. `RaiseFinalityFloor` (non-BTC, self-attested) is reachable only from `node/node_run_main.cpp`, which `node/test/CMakeLists.txt:246` builds as a test harness. The anchor watcher lives in the sidecar tools only (`anchor/tool/*`).
2. *Off-lock pre-evaluation is advisory.* `submitanchor` evaluates `NodeVerifyAnchors` with separately read `Height()`, `FinalityFloor()` and `HeaderIdAtHeight` (each its own lock). Its verdict only selects which locked call to make.
3. *Locked re-check.* `RaiseFinalityFloorForBtcAnchorEx` takes `LOCK(cs_main)` once and, under it:
   - checks SPV `Depth(btc_block_hash) ≥ min_confs`. `Depth` is defined only on the SPV active chain: `TipHeight - height + 1`, counting the containing block as 1, per `#ds-btcfinality-confirmation-count-start`;
   - checks `tip_h - H ≥ k`;
   - runs the settled-chain check against `GetBestHeader()`. That pointer is the max-work non-failed header, maintained on header acceptance and by `RecalculateBestHeader`. A fork exactly at H is allowed, matching the spec's "forks below H";
   - checks successor work `tip.work − idx.work ≥ work(H) × (k/2)`;
   - then calls `RaiseFinalityFloorLocked`, which re-checks `H ≤ tip`, `H > floor` and `GetBlockAtHeight(H)` (`ActiveChain()[H]`, `chainstate_manager.cpp:733-737`) `== expected_id`.

   All of this is in one critical section, satisfying `#ds-btcfinality-floor-raise` ("rechecked atomically with respect to chain changes before the new floor is persisted").
4. *No intermediate chain view.* `ActivateBestChain`, `DisconnectToFork` and `ConnectFromFork` run entirely under `cs_main` (`AssertLockHeld`). No `REVERSE_LOCK` or `LEAVE_CRITICAL_SECTION` exists outside `bitcoin_shell` (grep). So the raise can never observe a mid-reorg tip from which a failed reorg would have to retreat below the new floor.
5. *Height arithmetic.* The attacker-chosen H (u64) is range-checked `≤ tip` before every `static_cast<int>`, and `AnchorState::Observe` guards the subtraction.
6. *Conflicts.* `RecordAnchorConflictIfStillConflicting` re-checks SPV depth, `H ≤ tip` and `ActiveChain()[H] != anchored_id` under `cs_main`, then calls `RecordAnchorConflict`. No call path from conflict handling reaches activation, invalidation or `SetFinalityFloor`. `m_anchor_conflicts` is read only by RPC/status code (`node_rpc.cpp:3020, 3091, 3559`). This matches `#ds-btcfinality-no-disconnect-below-floor` ("MUST NOT cause it to select a branch").
7. *Durable latch.* This is where the argument does not close, but each gap is already on file:
   - RAM-first write with a log-only persist: anchor-conflict-latch-held-in-ram-when-persist-fails-lost-on-restart.
   - Malformed list read as empty at startup: malformed-anchor-conflict-record-silently-dropped-at-startup.
   - Writes after the fatal latch: fatal-latch-not-consulted-by-anchor-spv-rpc-durable-writes.
   - New, not filed: at 256 entries `RecordAnchorConflict` returns silently (`node_context.cpp:1395-1396`). `RecordAnchorConflictIfStillConflicting` still returns true, so the RPC reports "conflict" while nothing is latched. The previous run judged this alarm suppression rather than replay divergence, and I agree: the latched set is still a deterministic function of what the node recorded, identical across restart (the persisted cap equals the RAM cap). See Out-of-scope observations.

**Failure-mode cross-check.** "Floor raised to a block not on the node's active chain (TOCTOU, re-read from a different tip, above the tip)": closed by steps 3-4. "Settled-chain preconditions evaluated against a stale view": evaluated in the same lock. "Anchor compared against the wrong Specie block (header-only, best-header, cached)": compared against `CChain[H]`. "Conflict that causes a reorg or floor change": none.

**Verdict:** closes for the floor. Latch durability is covered by existing issues.

### D — Weak-subjectivity checkpoint gate

**Status.** Dormant. `ConsensusParams::nAnchorFloorHeight` defaults to 0 and no network assigns it in `chainparams.cpp`; there is no CLI or config override (grep). I argued the code as it would run with a checkpoint configured.

**Claim.** If `(H0, R0)` is configured:
- (i) the gate is installed for exactly H0, before any activation;
- (ii) it compares R0 against `root_at(H0)` computed from the header ancestry of the block being connected, never from a store-loaded or other-branch archive or cache;
- (iii) an already-recovered chain spanning H0 is verified the same way at startup;
- (iv) the startup floor is `max(persisted, H0)`, so the checkpoint never lowers a higher persisted floor;
- (v) no branch whose block at H0 mismatches can become active, whether the tip starts below or above H0.

**Steps.**
1. *Install.* In `Startup` (719-768), H0 > 0 with an all-zero R0 refuses, and H0 > `HIST_MAX_HEIGHT` refuses. The gate lambda returns true for `nHeight != H0`, otherwise `FrontierRootOfAncestry(&idx, H0) == R0`. It is installed before the first `ActivateBestChain` (:841). `ConnectTip` calls it after the coverage gate and before `OnConnect` (`chainstate_manager.cpp:778-783`), matching `#csm-ws-checkpoint-miss` ("fires before the commit sink runs").
2. *Root source.* `FrontierRootOfAncestry(top, H)`, with `top = idx`, `target = idx->GetAncestor(H0) = idx`:
   - (a) It first tries `HistoryService::RootAtCount(H0+1, id(idx))`. That answers only if the service is ready (`m_has_tip`, not degraded), only if the archive's leaf at `H0` equals `hist_leaf(id(idx))`, and only via `AuthenticatedRootAt`, which requires `m_ready`. `m_ready` is set only after `Recover` (which rebuilds from header ids, `RebuildFromHeaders`, and reconciles the store to that) or after `OnConnect`/`OnReorg` appended ids read from a captured header ancestry. Leaves are block ids, and each id commits to its parent, so a matching last leaf fixes the whole prefix as idx's ancestry. It cannot be a store-loaded root.
   - (b) Otherwise it uses a cache keyed by the target block hash. A hash fixes both the height and the ancestry, so the key is unambiguous.
   - (c) Otherwise it replays `HistoryArchive` over `top->GetAncestor(h)` for `h = 0..H0`.

   All three are functions of idx's header ancestry.
3. *Startup verification.* When the recovered tip ≥ H0, `FrontierRootAt(H0)` (= `FrontierRootOfAncestry(ActiveTip, H0)`) must equal R0, or startup refuses. At that point the history service has not been driven (`m_has_tip == false`), so path 2(c) runs from the header ancestry.
4. *Floor interaction.* The persisted-floor identity check (B.7) runs first. Then `floor0 = max(P, H0)`, so a higher persisted floor survives. If the tip < H0, the floor is above the tip. `ValidateReorg`'s `oldTip ≥ floor` clause then exempts reorgs, and the gate is the defence at H0. Once the tip reaches H0 through a gated connect, every reorg forking below H0 is floor-refused, and a fork at or above H0 keeps the gated block. So no non-matching branch can become active.
5. *Polarity.* A mismatch returns `INVALID`, so the block is condemned. An uncomputable root (nullopt) also returns `INVALID`: existing Info issue weak-subjectivity-gate-maps-uncomputable-root-to-invalid. Not re-filed.

**Failure-mode cross-check.** "Checkpoint verified against a store-loaded or other-branch archive or cache, or gate installed for the wrong height": closed by steps 1-2.

**Verdict:** closes (dormant).

**Issues filed**: none. Every gap I found is either already filed (referenced above) or does not violate the main property (below).

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- Conflict-latch cap (`RecordAnchorConflict`, `node_context.cpp:1395-1396`). Once 256 conflicts are latched, new ones are silently dropped, but `RecordAnchorConflictIfStillConflicting` still returns true and `submitanchor` reports "conflict". Anchors are permissionless, so 256 junk anchors (random `id`, each buried ≥ 6 on Bitcoin) suppress a later genuine alert. This is alarm suppression (node-liveness / operator alerting), not replay divergence. Suggested fix: return a distinct result and surface "latch full".
- Race-lost conflicting anchor. Suppose `submitanchor` pre-evaluates an anchor as matching (Advanced), and a reorg then replaces the block at H before the locked re-check. `RaiseFinalityFloorLocked` returns `RacedOrIneligible` and the anchor is **not** re-evaluated as a conflict in the same lock, so neither a raise nor a latch happens. The RPC tells the supplier to retry, and a retry latches. Whether a latch exists therefore depends on the untrusted supplier's resubmission timing. This belongs to the "Deferred anchor outcome not durably recorded" failure mode under recorded-external-inputs, not to C as worded.
- After restart `m_floor_btc_min_confs` resets to the default (6, or 1 on regtest) because `FinalityFloorRecord` has no min_confs field. A floor raised with `min_confirmations > 6` can then report "backed" after restart where it reported "unbacked" before. The floor value itself is unaffected. Maps to `#determinism-and-replay-equivalence-of-derived-state/recorded-external-inputs-determine-non-chain-state` (already ticked by another run); suggest a targeted re-check there.
- The startup checkpoint write (`WriteFinalityFloor(floor0)`) drops the identity and BTC backing fields of a lower persisted record (dormant; backing status only). Also, if that write fails and a later release lowers or removes `nAnchorFloorHeight`, the next start comes up with the older, lower persisted floor. The warning text's assumption ("reapplied from the chain params on restart") holds only for a fixed binary. Dormant.
- `NodeProducerEnv::Cov()` reads `Height()`, `ActiveBlockId(tip)` and each `ActiveBlockId(h+1)` under separate `cs_main` acquisitions, so a single walk can straddle a reorg. Every consumer re-validates (Assemble by hash, adoption by verification and branch test), so this is harmless. It belongs to the store-derived-coverage sibling.

**Items to add to enumeration lists**:
- **To `security-properties.md`**: under `floor-raise-preconditions`, a child `Every detected conflict is latched or reported as not latched — a still-conflicting, Bitcoin-buried anchor either becomes a durable latch entry or the caller is told it was not recorded (cap, persist failure), never reported as latched while dropped.` (Only if the coordinator rules alert fidelity in scope.)
- **To `failure-modes.md`**: under "Finality floor consumed inconsistently", `Raise re-check failure not re-classified: an anchor pre-evaluated as matching whose locked re-check finds a different block at H is dropped as raced instead of being re-evaluated as a conflict in the same lock, so the latch depends on supplier retry timing.`
- **To `failure-modes.md`**: `Sub-property wording vs spec I7: a late fold result being stored for a non-active block is required behaviour; the hazard is only coverage, adoption or trailing advance acting on it without a current activity check.` (Guidance for future dispatches of A.)
- **To `code-locations.md`**: `node/src/consensus/fold/witness_emitter.cpp` `AssembleWitnessBundle()` lines 373-386, the pinned-root `BundleStale` check `trailing_view.Root() != parent_state_root`; `node/src/anchor/anchor_watcher.cpp` `AnchorState::Observe()` lines 61-91, the off-lock anchor state machine used by `NodeVerifyAnchors`; `node/src/anchor/spv_chain.cpp` `SpvHeaderChain::Depth()` lines 192-196; `node/src/history_service.hpp` `RootAtCount()` lines 148-162 (archive shortcut used by the checkpoint gate).
- **To `spec-statements.md`**: none needed; the relevant rules are already extracted.

**Missing from targets**: none.

**Ambiguities / uncertainties**:
- A's wording ("committed only ... if still eligible") versus FOLD-PRODUCER I7 ("MUST be committed, never discarded"). I resolved it as "effects gated, store write unconditional". The user may want to reword the sub-property.
- D is dormant: no shipped network sets `nAnchorFloorHeight`. The argument covers code that never runs in a shipped configuration today. Tests that would exercise it: a regtest ChainParams with `(H0, R0)` set, (1) a branch with the wrong block at H0 is refused while the tip is below H0; (2) restart with the tip above H0 on a mismatching chain refuses; (3) a persisted floor above H0 survives startup.
- Confirming tests for A: interleave a reorg (with `SetCommitPostCheckHookForTest` or a blocking fold stub) between `Fold` return and `Commit`. Assert that the store holds `agg` under the folded id, `Cov()` is unchanged on the new branch, `m_producer_cursor_height` did not advance, and `m_agg_active` is not the folded block.
- Confirming test for C: inject a reorg between `NodeVerifyAnchors` and `RaiseFinalityFloorForBtcAnchorEx` (an RPC-level hook). Assert no raise; the run log documents that no latch is created either.
