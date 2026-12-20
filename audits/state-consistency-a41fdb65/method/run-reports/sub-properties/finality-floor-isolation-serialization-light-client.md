# Sub-property Audit Run: finality floor, auxiliary-state isolation, commit-path serialization, light-client serving

**Batch**: security-properties.md — four top-level internal nodes: "Consumption of the anchoring finality floor", "Isolation of auxiliary and scratch state instances", "Commit-path serialization and consistent snapshots", "Light-client served state matches the active chain". I argued each parent claim and how its children compose. The children were read but are not labeled here.

Items audited:
- A (Consumption of the anchoring finality floor — monotonic, durable before relied on, consistent across restart, applied uniformly to every disconnect path): the argument closes for the floor value. There is exactly one live disconnect primitive (`ChainstateManager::DisconnectTip`), and every caller that can run in production is floor-gated with the same "the floor block is never disconnected" convention. The floor rises only, and only after a synced write. The persisted record is identity-checked against the recovered chain before the first activation. Gap at the neighbouring anchor-conflict latch: filed `anchor-conflict-latch-held-in-ram-when-persist-fails-lost-on-restart` (Low).
- B (Isolation of auxiliary and scratch state instances — follower, producer trailing state, template/projection scratch, mempool views never mutate live state and track the active chain): the argument closes. Bridge projection uses a deep value copy. Coin-state projection is not a clone: it applies on the live engine and reverts exactly under `cs_main`, with a preflight-checked revert, a `Reopen` fallback and a fatal latch. Both trailing replicas are root-checked against the header at their height, revert by hash, and fail closed (rebuild or Stalled) on any unidentifiable position. Each durable store has one owner. No issue filed; the wording mismatch is recorded below.
- C (Commit-path serialization and consistent snapshots — mutations serialized under one lock and lifecycle, background readers use immutable ancestry snapshots): the argument closes for mutation serialization and for the history, producer and release-admission background paths. Gap: `getmembershipproof` assembles a proof and its block hash under two separate lock acquisitions → filed `membership-proof-and-blockhash-read-under-separate-locks-mix-branches` (Low).
- D (Light-client served state matches the active chain — headers, receipts, membership proofs, aggregates, confirmation data derived from the active chain and authenticated, or refused): the argument closes for headers, header ranges, block hash/count, aggregates and history receipts (all read under one lock or keyed to one tip hash). Membership fails the active-chain binding during deep reorgs: same issue as C (Low).

Items deferred:
- (none)

Items skipped:
- (none)

**Sub-leaves identified**:
- Inside A: `Every chain-disconnect call site in a production binary is floor-gated` (enumeration of callers of `DisconnectTip`) — closes. Callers: failed-tip rollback in `ActivateBestChain` (floor-gated), `DisconnectToFork` via `TrySwitchToNewTip`→`ValidateReorg` (floor-gated), and `InvalidateBlock` (floor-gated). The fourth, `TestDisconnectToHeightNoReactivate`, has no floor check and no production caller.
- Inside A: `The in-RAM floor is installed before the first startup activation` — closes (`Startup` sets the floor at node_context.cpp:772; `SetCommitSink` at :781; the first `ActivateBestChain` at :841).
- Inside B: `Coin-state projection on the live engine is exactly reverted` (apply-revert, not a clone) — closes; see the argument below.
- Inside C/D: `Multi-part light-client answers are keyed to one block identity rather than to height on the live active chain` — holds for `gethistoryproof`, `VerifyServedHistoryReceipt`, `HeadersBytesRange`, `getrawtransaction` and `GetBlockHeaderInfo`; **fails for `getmembershipproof`** (filed).

**Context loaded**:
- Code: `chainstate/chainstate_manager.{hpp,cpp}` (whole activation, reorg, invalidate, reconsider and floor logic); `node/node_context.cpp` (Startup 416-920, floor raise and conflict 1262-1520, projection 5515-5600, UpdateForReorg 5066-5177, the serving helpers 4296-4360 and 5179-5370, producer loop 4835-4960, the activation entry points 2080-2460, 2940-3020, 4540-4740, BuildProducerEnv 4018-4048, GetBlockBody, ActiveBlockId, GetConfirmedPlacedBlockByHash); `storage/block_db.cpp` (floor and conflict records); `node/frontier_follower.{hpp,cpp}`, `frontier_state.hpp`, `producer_trailing.hpp`, `producer_pointer.hpp`, `node_durable_blocks.hpp`, `history_service.hpp`, `history_worker.hpp`, `history_accumulator.hpp` (header); `rpc/light_serve.cpp`; `rpc/node_rpc.cpp` (light RPCs, submitanchor, gethistoryproof, getmembershipproof, getfinalityinfo, getrawtransaction); `p2p/shim/validation_shim.cpp`; `node/peer_stack.cpp`; `chainstate/bridge_state.cpp` (`ProjectionScratch`/`ProjectOnto`); `consensus/indexed_engine_inc.hpp` (placed apply/revert, `validate_placed_undo`); `consensus/state_engine.hpp` (`Store` staging); `ledger/coin_state.cpp` (`ApplyPlaced`/`RevertPlaced`/`Checkpoint`/`Reopen`).
- Failure modes: the "auxiliary/scratch isolation", "commit-path serialization" and "light-client served data" sections (failure-modes.md ≈ lines 250-277), plus the floor/anchoring entries.
- Spec: `rule:btcfinality`, `def:btcanchor` (as referenced by code comments). I did not open the TeX spec; the floor semantics argued here are the ones the code and the code-locations entries state (the "floor block itself is never disconnected" convention of `AnchorState::ReorgAllowedTo`).

## Argument summary

### A — Consumption of the anchoring finality floor

Claim (strongest reading): (i) `m_finality_floor` never decreases in RAM or on disk. (ii) No step relies on a floor value before the record backing it is durable. (iii) After any crash and restart the node runs with a floor ≥ every floor it acted on, bound to the same block. (iv) No disconnect of a block at or below the floor happens on any path, with one convention everywhere: the floor block F stays connected and blocks above F may be disconnected.

1. **Single disconnect primitive.** The only code that moves the committed tip down is `ChainstateManager::DisconnectTip` (chainstate_manager.cpp:827-856). It calls `m_commit_sink->OnDisconnect` and then `SetActiveTip(pprev)`. A grep for `OnDisconnect`, `SetActiveTip`, `RevertPlaced` and `Disconnect(` finds the other call sites: `chain_persistence_graft.cpp:133` (startup tip load from the durable pointer, not a disconnect), `state_recovery.cpp:55` (reverts a coin state that is *ahead* of the committed tip pointer, i.e. a block that was never committed), and the trailing replicas and projection (separate or scratch engines). So (iv) reduces to the callers of `DisconnectTip`.
2. **Callers of `DisconnectTip`.**
   - Failed-tip rollback in `ActivateBestChain` (:398-420): refuses with a fatal latch if `failed_tip->nHeight <= floor`. The convention is respected.
   - `DisconnectToFork` (:498-510) is reached only from `TrySwitchToNewTip` (:633-672), which first calls `ValidateReorg` (:468-496). That refuses when `fork < floor && oldTip >= floor`, so disconnects stop at the fork, at or above F.
   - `InvalidateBlock` (:1052-1138): refuses if `pindex->nHeight <= floor`. Its disconnect loop stops at `pindex->pprev`, at height ≥ F.
   - `TestDisconnectToHeightNoReactivate` (:1140-1150): **no floor check**, but grep shows only unit tests call it (`node_context_tests.cpp:980`). It is compiled into production but unreachable (Info; already noted in code-locations).
   - Every other activation source goes through one of the first two: P2P (shim `Chainstate::ActivateBestChain` → `NodeContext::ActivateBestChain`), RPC invalidate/reconsider, coverage retries, the producer, and startup.
   - `ValidateReorg`'s `oldTip >= floor` exemption can apply only while the tip is below the floor. That cannot happen at runtime: a raise requires `height ≤ tip`, and nothing disconnects to below F. It can happen at startup only if the weak-subjectivity checkpoint floor exceeds the recovered tip. Today that path is dormant because `nAnchorFloorHeight` is 0 on every network (no assignment in chainparams). In that case the checkpoint gate in `ConnectTip`, not the floor, is the defence.
3. **Monotone and durable before reliance.**
   - `SetFinalityFloor` raises only (hpp:136-140).
   - `RaiseFinalityFloorLocked` (node_context.cpp:1270-1320) runs under `cs_main`. It re-checks `height ≤ tip`, `height > cur`, and that the active block at `height` equals `expected_id`. It writes the synced 112-byte record (`block_db.cpp:390-413`, `db.Write(..., true)`). Only on success does it call `SetFinalityFloor`; on failure it returns `StorageError` with no RAM change.
   - The BTC-anchored entry point (:1334-1377) re-derives SPV depth and the settled-chain and successor-work gates under the same lock. The RPC's earlier `NodeVerifyAnchors` read of (floor, tip) across separate locks is therefore only advisory.
   - A disk-side regression cannot happen either: each write is preceded by `height > cur`, and the startup write only when `floor0 > persisted`.
4. **Restart consistency.** `Startup` (:666-776) runs these steps:
   - It reads the record. A present-but-malformed record refuses startup (`HasFinalityFloorKey` distinguishes absent from malformed). An IO error throws out of `Startup`, which fails startup.
   - If the record has an identity, it requires the active block at the floor height to match, else it refuses.
   - It sets the in-RAM floor to `max(persisted, checkpoint)` at :772. This is before `SetCommitSink` (:781) and before the first `ActivateBestChain` (:841), so the startup failed-tip rollback and any re-activation reorg already see the floor.
   - Recovery cannot produce a committed tip below a persisted identity-bearing floor. The in-RAM tip equals the durable tip (connect and disconnect commit before `SetActiveTip`), raises need `H ≤ tip`, and no disconnect crosses F.
5. **Failure modes checked.** Floor read before durable: no. Floor applied on one path but not another: no, all three production paths are gated with the same convention. Startup activation before floor install: no. Malformed record treated as fresh: no. Raise racing a reorg: re-checked under the lock by hash. Checkpoint raise not persisted: it only warns, but it is reproducible from the params, so restart-consistent.
6. **Gaps or notes.**
   - (a) The anchor-conflict latch, which belongs to A's child "Floor raise preconditions … conflicts durably latched", mutates RAM before the persist and only logs on failure → **filed**.
   - (b) The startup checkpoint-floor write `WriteFinalityFloor(floor0)` (:773) replaces a record that carried identity and BTC backing metadata with a height-only record. After the next restart the floor's BTC backing (`m_floor_has_btc_anchor`) is no longer restored, so backing status differs across restart. This is dormant (no network sets a checkpoint) and affects only warnings → not filed (recorded here).
   - (c) `m_floor_btc_min_confs` is reset to the default on restart (already in code-locations :731).

### B — Isolation of auxiliary and scratch state instances

Claim: no copy of chain state other than the live engines writes to live coin, bridge or history state. Every trailing copy is either at a position on the active chain with a header-matching root, or refuses to serve or emit.

1. **Bridge scratch.** `ProjectionScratch` (bridge_state.cpp:762-771) value-copies the registry, nullifier tree, nullifier-key index, registration words and root caches into a non-durable `BridgeState`. `ApplyBlock` on it touches only those members; the durable path and snapshots are not copied. `PackReleaseMempoolBatches`, `ProjectedBridgeRootOn` and the witness builder (:3712) use scratch copies.
2. **Coin-state projection (`ProjectPlacedStateRoot`, :5515-5585)** runs `ApplyPlaced` on **the live `m_state`** under `cs_main`, then `RevertPlaced`. This is safe because:
   - All mutations are staged (`Store::put`/`del` and the kv overlay). Nothing reaches disk without `Checkpoint`, which projection never calls.
   - `RevertPlaced` first runs `validate_placed_undo`. That checks the allocator before and after, recomputes the allocator journal, and requires exact equality of h, free, holes and pending, so off-root state is verified as well as the root.
   - The guard also requires `back == expected_back` (the pre-apply root).
   - On any failure or exception the guard calls `Reopen()`, which restores the last checkpoint. That checkpoint is the committed tip, because projection runs outside connect under `cs_main` and connect always checkpoints. If `Reopen` fails, `EmitFatalError` fires.
   - A `REJECTED` apply self-reverts inside `apply_block_placed` (`fail` → `revert_placed_unchecked`).
   - No reader can observe the intermediate state, because every reader of `m_state` holds `cs_main` (`CoinIsLive` asserts it).
   So the parent claim holds, but by a mechanism different from the child's wording ("operate on clones").
3. **Frontier follower (`frontier_state.hpp`).**
   - It is driven only under `cs_main` (`DriveFrontier` asserts it) from `UpdateForReorg` or immediately after each tip move. Every activation entry point pairs `ActivateBestChain` with `UpdateForReorg` in the same `cs_main` section: :841-853, 2100-2116, 2349-2390, 2419-2450, 2965-2970, 3014-3017, 4563-4566, 4603-4606, 4719-4722, 4942-4945. So its height-indexed reads (`ActiveBlockId`, `GetStateRoot`) see one consistent chain.
   - `OnTipAdvanced` first reverts by hash until `ActiveBlockId(h) == m_cur_hash`. This also handles a missed reorg event.
   - Each `ApplyOne` checks the applied root against the active header root at `h`, and a final root check runs after revert-only drives.
   - At restart, `Reconcile` resolves a lagging or absent `frontier_height` file by root, within a 16-block probe, or else rebuilds. A root-only match at worst adopts an engine whose tree equals the header's committed tree, so proofs stay correct.
   - Serving requires `CanServe()`, i.e. Ok and not deferred.
   - The window before the first drive, where `CanServe()` is true while unreconciled, lies inside `Startup` under `cs_main`, before RPC starts (init.cpp:538). It is not observable.
4. **Producer trailing (`producer_trailing.hpp`).** It is driven off `cs_main` by the producer thread, but every read it uses is hash-keyed (`StateRootByHash`, `GetParentHash`, journals by height and hash) or re-checked: `ApplyOne` requires `parent == m_cur_hash`, and `OnActiveChainAt` reverts off-branch positions. So the reads cannot mix branches across lock releases. `BuildProducerEnv` validates the restart pointer by root and rebuilds on mismatch; a hash-stale pointer with an equal root is reverted by `CatchUpTo`.
5. **Exclusive ownership.** The stores and their owners are: `coinstate` (m_state), `frontierstate` (follower), `producerstate` (producer), `bridge`, `blockdb`, `blocks`, `aggregates`, `history`. Each directory is opened by exactly one object. Both rebuild paths (`FrontierFollower::Rebuild`, `BuildProducerEnv`) close the engine before `remove_all`. LevelDB's LOCK prevents a second process.
6. **Mempool views.** Admission reads liveness through `CoinIsLive` under `cs_main`. Reorg re-admission runs after the follower and producer are driven.
7. Failure modes checked: write-through via a shared handle (no, the copies are deep or on separate dirs); scratch omitting state (the bridge scratch includes registration words and nullifier keys); unverified off-root restore (preflight); replica unchecked against the header (checked); durable position lagging (probe/rebuild); height-indexed reads across a reorg (follower only under `cs_main`; producer hash-keyed); serving an unhealthy replica (gated).

### C — Commit-path serialization and consistent snapshots

Claim: every mutation of consensus-derived state runs under `cs_main`. Auxiliary stores are mutated only by their single owner under its own mutex. Background readers either hold `cs_main` or work from an immutable, identity-keyed ancestry. No multi-part answer mixes tips.

1. **Mutation serialization.**
   - Every `ChainstateManager` mutator has `EXCLUSIVE_LOCKS_REQUIRED(::cs_main)` and `AssertLockHeld`, and every NodeContext entry point takes `LOCK(::cs_main)`.
   - The shim `ProcessNewBlockHeaders` and `ProcessNewBlock` lock `cs_main` or go through `NodeContext::SubmitBlock`.
   - Validation signals are enqueued to a `SerialTaskRunner` (peer_stack.cpp:103-118), not executed re-entrantly.
   - Auxiliary owners each have their own lock: history (HistoryService `m_mtx`, worker thread), follower (`m_mtx`, plus `cs_main` when driving), producer trailing (producer thread only), anchor conflicts (`m_anchor_conflict_mu`).
2. **Background readers.**
   - The history worker captures `m_history_target` (a raw `CBlockIndex*`) and walks `GetAncestor` off-lock. This is safe because the block index is a `std::map` whose nodes are never erased (block_manager.cpp has no erase). `pprev`, `pskip`, `nHeight` and `phashBlock` are written before publication, under `cs_main` via `m_history_cap_mtx`, and never change.
   - `HistoryService::RunDriveLocked` captures the tip id before mutation and publishes only on success. `ServeProofAtTip`/`RootAtCount` require the archive's last leaf to equal the requested tip.
   - Lock order: `cs_main` → history `m_mtx` uses `try_lock` (`FrontierRootOfAncestry`), so there is no inversion.
   - The producer re-binds results by hash (`ActiveBlockId(new_cov)` → store read by id → verify with that block's own inputs).
   - Release admission re-checks `cur_tip_hash != job.snap_tip_hash` (release_admission.cpp:787).
3. **Multi-part answers.**
   - `gethistoryproof` and `VerifyServedHistoryReceipt` take several lock acquisitions but key all of them to one `tip_hex`, so they are reorg-safe.
   - `HeadersBytesRange`, `GetBlockHeaderInfo` and `getrawtransaction` each run under one lock.
   - `getfinalityinfo` takes separate reads of floor and height. Since the floor is ≤ tip at every instant and is monotone, `floor ≤ height` still holds, so the output is never contradictory (not filed).
   - **`getmembershipproof`: proof and height come from the follower (`m_mtx` only), then the block hash comes by height from the active chain (`cs_main`). → gap, filed.**
4. **Intermediate state.** Readers of live engines hold `cs_main`. Followers are driven only at the end of the `cs_main` section, after activation, and serve under their own mutex a consistent but possibly older state. That older state is exactly what the filed issue mislabels.

### D — Light-client served state matches the active chain

The `/light/` allowlist (light_serve.cpp:153-194) maps to `getblockcount`, `getbestblockhash`, `getblockhash`, `getblockheader`, `getblockheadersbytes`, `getaggregatebytes` and `getmembershipproof`. The related `gethistoryproof` is an RPC aimed at light clients.

- Count, best hash, hash at height and headers range: each is read from the active chain under one `cs_main` acquisition. Header by hash reports `on_active_chain` and confirmations under one lock.
- Aggregates: without a hash, the aggregate is selected from the active tip's ancestor at `CoverageHeight()` under `cs_main` and read by that hash. The SAGG envelope is self-authenticating; the client verifies its public inputs. With a hash, the aggregate is served for any indexed block, including side branches (labelled with hash and height). This is the "serving by explicit hash" pattern; acceptable because the client asked for that block and verifies. Recorded, not filed.
- History receipts: `ServeProofAtTip` binds the receipt to the archive's actual leaf for the tip and to `AuthenticatedRootAt` (the header-rebuilt archive, never a store-loaded root). When an aggregate is stored and the verifier is installed, it is checked again against the aggregate's frontier with node-derived inputs (`DeriveAggVerifyInputs`). The default tip is `LatestAggregateTip`, the latest *verified* aggregate on the active chain at selection time. A reorg after selection leaves an internally consistent receipt for a now-abandoned tip. Recorded, not filed.
- Membership: proof from the reconciled follower at its root-checked height, but labelled through a separate active-chain lookup → **gap, filed** (Low: soundness is preserved by the client's aggregate fold; absence answers and liveness are affected).
- Bodies: `GetBlockBody` serves cached or stored bodies without re-checking `payloadRoot` at read time. No `/light/` endpoint serves bodies, and the follower's use of bodies is guarded by its post-apply root check. This is D's child "Served data re-bound"; left to that child's dispatch.

## Issues filed
- `audits/state-consistency/issues/plausible/membership-proof-and-blockhash-read-under-separate-locks-mix-branches.md` (Low)
- `audits/state-consistency/issues/plausible/anchor-conflict-latch-held-in-ram-when-persist-fails-lost-on-restart.md` (Low)

## Unanchored findings
- (none)

## Out-of-batch findings
- `ChainstateManager::ReconsiderBlock` has no finality-floor check (chainstate_manager.cpp:1161-1225). It clears failed marks on blocks at or below the floor, including ancestors. No disconnect follows, because activation refuses through `ValidateReorg`, but this conflicts with the leaf "Operator marks bounded by the floor — invalidation and reconsideration are refused at or below the finality floor … on every entry point". This belongs to the validity-flags subtree; not filed here, so a future dispatch of that leaf should confirm.
- `RecordAnchorConflict` silently drops new conflicts once 256 are latched (node_context.cpp:1395-1396). Anchors are permissionless, and one Bitcoin transaction can carry several anchor outputs, so an adversary could fill the list and suppress a later genuine conflict alert. This is alert suppression (liveness of an alarm), not divergence from the recorded inputs; outside this audit's property (node-liveness).
- `TestDisconnectToHeightNoReactivate` / `TestPersistFailedNoDisconnect` are compiled into production without a `SPECIE_TEST_SEAMS` guard and bypass the floor. There is no production caller (already in code-locations :511).
- The startup checkpoint-floor write drops the record's identity and BTC backing metadata (A, gap b). Dormant.

## Missing from targets
- None needed for this batch. (I did not open `docs/spec/specie-data-structures-spec.tex` for `rule:btcfinality`; the code and the in-repo comments sufficed. A spec-text check of the "floor block is never disconnected" convention would strengthen A.)

## Items to add to enumeration lists
- **To `security-properties.md`**:
  - Under Isolation → "Scratch copies never write through": reword or split. The coin-state projection is an apply-and-exact-revert on the live engine under `cs_main` (`ProjectPlacedStateRoot`), not a clone. Suggested new leaf: "Live-engine projections are exactly reverted — any projection run on a live engine is reverted with off-root state verified (preflight) before the lock is released, falls back to the last checkpoint on failure, and is never observable by another reader."
  - Under Commit-path serialization: "Serving labels come from the serving instance — a replica that serves data reports the block identity its own state is at, rather than having a caller re-derive it from the live active chain by height."
- **To `failure-modes.md`**:
  - "Replica result labelled by height from the live chain: a proof served by a trailing replica (which holds no chain lock) is labelled with the active-chain block at its height, looked up in a later lock acquisition, so a reorg in between pairs one branch's proof with another branch's block."
  - "RAM-first latching with log-only persist failure and a dedupe that prevents retry, so a latched record is session-only."
- **To `code-locations.md`**:
  - `node/src/rpc/node_rpc.cpp` `getmembershipproof()` lines 3435-3488: two-step proof plus active-chain hash assembly.
  - `node/src/node/node_context.cpp` `RecordAnchorConflict()` lines 1387-1408 (RAM-first, log-only persist, dedupe-return, 256 cap) and `ClearAnchorConflict()` lines 1455-1484 (disk-first).
  - `node/src/node/node_context.cpp` `ProjectPlacedStateRoot()` lines 5515-5585: projection on the live coin-state engine with the revert guard.
  - `node/src/chainstate/bridge_state.cpp` `ProjectionScratch()` lines 762-771: the deep-copy scratch.
- **To `spec-statements.md`**: (none extracted this run)

## Ambiguities / uncertainties
- A's convention: the code consistently treats the floor block F as never disconnected but allows the blocks above it to be disconnected (`fork >= F`). The spec text of `rule:btcfinality` was not re-read to confirm this matches; all code paths agree with each other.
- The membership issue's severity depends on how much weight the RPC contract puts on `present=false` ("the node's word") and on the label "the active-chain block hash at `height`". I rated it Low because the presence proofs stay sound for a client that verifies.

## Coordinator note (audit-execute, 2026-12-19)

Ticked A, B, C, D (top-level parents only; no children ticked). Per operator instruction for this run, the proposed list additions above were recorded here and NOT applied to the list files. Missing from targets: none reported.
