# Sub-property Audit Run: failed-connect unwind (coin REJECTED, bridge mark/revert, cross-store order) and cache/memo coherence

**Batch**: `security-properties.md#cache-and-memo-coherence`, `#consensus-rejected-transitions-leave-state-consistent`, `#bridge-unwind-on-any-non-success`, `#cross-store-unwind-ordering`

**Items audited**:
- A (Cache and memo coherence): the argument closes for every memo I could enumerate (bridge root caches, generation counter and encoded blob, snapshot gen shortcut, coin-state LRU node cache, kv overlay and stage, `persisted_root`, HistoryStore `m_gen/m_count/m_root`, aggregate-store epoch memos, frontier-root cache). The only open hole is the already-filed mid-`Decode` throw. One startup-only fragility is noted (`BridgeState::m_binding` is never refreshed by `Persist`). No new issue.
- B (Consensus-rejected transitions leave state consistent): the argument closes. `apply_block_placed` checks each op before mutating and rolls back completed ops with `revert_placed_unchecked`, through the read-your-writes overlay. Bridge rejects revert inside `ApplyBlock` and again in the guard. No durable residue except a synced body (benign). No issue.
- C (Bridge unwind on any non-success): the argument closes. `BridgeUnwindGuard` (RAII, `committed` set only after the synced `CommitConnect`) covers every early return and exception after `Checkpoint()`. `BlockCommit::Connect` has a single caller, and nothing in `Connect` can replace the bridge's journals between mark and revert. Residues are benign: an orphan snapshot after an exception, and a snapshot evicted by the cap. No issue.
- D (Cross-store unwind ordering): gap, filed at Info as `db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt`. On `DB_WRITE_FAIL` after C4, the coin store is reloaded *ahead* (the child) rather than unwound, while the bridge and tip are at the parent. Only the fatal latch and an asynchronous shutdown contain it, and `getcoin` and mempool liveness do not check the latch. The disconnect mirror leaves the coin state one block behind. Every other failure point unwinds in reverse order or reopens at the parent.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Bridge generation counter is a function of state`. Every mutation draws a fresh value from a monotone counter, and `RestoreTo` reassigns an old value only to the exact decoded blob of that value. The argument closes; the exception is the filed mid-`Decode` throw.
- Inside A: `Coin-state node cache mirrors committed backend only`. Staged reads take precedence, `commit` updates the cache only after `bcommit`, and `reopen` and a fresh engine clear it. The argument closes.
- Inside A: `Persisted-root / on-disk-binding memos`. `CoinState::persisted_root` is updated on Checkpoint, open and Reopen, and has no production consumer. `BridgeState::m_binding` is read once at startup and never refreshed by `Persist`. Holds today; fragile.
- Inside A: `Aggregate-store epoch memos` (`CoverageHeight`, `ActiveAggregate` negative memo). Every `m_agg_store` Write and Erase in `node_context.cpp` bumps `m_agg_store_epoch` under `cs_main`, and the memo key includes the tip hash. The argument closes.
- Inside D: `In-process fatal-window state equals post-recovery state`. Gap (filed).

**Context loaded**:
- Code:
  - `chainstate/block_commit.cpp` (all);
  - `chainstate/coin_state_commit_sink_graft.cpp` (OnConnect, OnDisconnect, RecoverCoinState, IsLive);
  - `chainstate/bridge_state.{hpp,cpp}` (all);
  - `consensus/registry_tree.hpp` and `nullifier_tree.hpp` (journals);
  - `consensus/bridge_release.hpp::apply_releases`;
  - `consensus/indexed_engine_inc.hpp` (IncIndexedState apply, revert, validate, commit, reopen);
  - `consensus/state_engine.hpp` (Lru, Store, LdbBackend kv overlay, bcommit);
  - `ledger/coin_state.cpp`;
  - `chainstate/chainstate_manager.cpp` (ActivateBestChain, ConnectFromFork, ConnectTip, DisconnectTip, coverage latch, AdmissionVerdictFor);
  - `node/node_context.cpp` (RebuildBridgeTo, BridgeMatchesCommittedRoot, startup binding check, ProjectPlacedStateRoot, frontier-root cache, aggregate epoch memos, CoinIsLive, mempool liveness);
  - `storage/history_store.cpp` (append, reorg, rewrite, GC);
  - `storage/block_db.cpp` (sync flags);
  - `kernel_notifications.cpp`.
- Spec: `#csm-7-unwind-bridge-on-failure`, `#bir-bridge-unwind-guard`, `#bir-unwind-and-disconnect-reverse-order`, `#csm-inv8-bridge-derived-cache`, the CSM §6a C4→C5 rollback rule, `#no-fatal-error-halt`, the local-fault rule, the CommitResult→Result table, CSM bridge rebuild-to-parent (§457), I1 coverage memo, `#code-icoinstate-rejected-consistent`.
- Failure modes: lines 15, 32, 35, 47-55, 143, 155, 157, 199 of `failure-modes.md`.
- Prior research: the lifecycle and durable-ordering run logs, and the issue list. Not re-filed: the exception-swallow issue, the deep-check memo issue, and the mid-Decode throw.

**Argument summary**:

### A. Cache and memo coherence
Claim: no memo of derived state can return a value from a state other than the current one, on any mutation path, including revert, Reset, Decode, RestoreTo, rebuild and Reopen.

1. **Bridge root caches** (`m_reg_root_cache`, `m_null_root_cache`). Every path that writes registry or nullifier trees invalidates them:
   - `RegisterChain` and `CreditReserve` call `InvalidateRegistry` after the engine call.
   - `apply_releases` success calls `InvalidateAll` (bridge_state.cpp:747-753).
   - `apply_releases` failure reverts internally (bridge_release.hpp:79-82), and the outer `RevertTo` invalidates if any journal moved.
   - `RevertTo` invalidates per tree changed (200-216).
   - `Decode` and `Reset` call `InvalidateAll`.

   No root is read between a raw tree mutation and its invalidation; inside `ApplyBlock` only `IsRegistered`, `RegWordsFor` and `AnchorFor` are read. `ProjectionScratch` copies the caches together with the trees they describe.
2. **Generation counter and encoded blob** (`m_state_gen`, `m_encoded_cache`, `m_encoded_gen`). Every encode-visible mutation bumps the gen:
   - the registry, nullifier, `H` and reg-words. `m_reg_words` is written right after `RegisterChain` has already bumped, with no `EncodedCurrent` in between.
   - `RevertTo` erases reg words only when the registry changed, which bumps. Reg words change only alongside a journaled registration.

   `m_gen_counter` is never reset (Reset and Decode only increment), so gen → state is injective.
3. **Snapshot gen shortcut** (`RestoreTo`, 314-332). It skips the decode only when the snapshot's gen equals the live gen. By (2) that means no mutation since the snapshot, so the live state equals the snapshot. On decode it adopts the snapshot's older gen and blob for exactly that decoded state. Journals are not encoded and not needed; each `Connect` takes a fresh mark.
4. **Coin-state memos**:
   - The `Lru` node cache holds only committed backend nodes: `Store::get` reads the stage first; `commit` updates the cache after `bcommit`; `reopen` clears it.
   - `kv_overlay` gives read-your-writes for aux keys. Inverse staging after a reject leaves entries equal to the committed values.
   - `persisted_root` is updated only on a successful `Checkpoint`, on open and on Reopen. No production reader.
   - The durable `Reopen` constructs a fresh `IncImpl`, so no dirty overlay survives (coin_state.cpp:678-689).
   - `IncIndexedState::reopen` is called only on fresh instances.
5. **HistoryStore** `m_gen/m_count/m_root`. These are assigned only after the synced `WriteBatch` or pointer flip succeeds (history_store.cpp:255-257, 327-329, 363-366). A throw leaves the memo at the previous durable value. Stale node keys beyond `count` in a reused `gen_new` are never read below `count`.
6. **Aggregate memos**. `CoverageHeight` and the `ActiveAggregate` negative memo are keyed by (tip hash, `m_agg_store_epoch`). All three mutation sites (`AcceptAggregate` 4582, `EraseProvablyBadAggregateAt` 4628, `CommitAggregate` 4658) bump under `cs_main`, and `AggregateStore` has no internal eviction. This matches spec I1 ("MAY memoize per branch epoch").
7. **Frontier-root cache**. Keyed by the hash of the height-H ancestor; its value depends only on headers 0..H, which are immutable.
8. **Open holes**:
   - The mid-`Decode` throw (filed earlier; trees swapped before key index, reg words and gen).
   - `m_binding` not refreshed by `Persist`: startup-only consumer (node_context.cpp:804), so not filed.
   - `m_admission_matched` is never invalidated, but it is a selection pre-filter only; connect re-derives.
   - `m_state_self_checked` is filed.

Conclusion: the argument closes.

### B. Consensus-rejected transitions leave state consistent
Claim: on any REJECTED or reject-class outcome, every store already touched for the block is at the parent.

1. Before `Checkpoint()` (block_commit.cpp:88), nothing is mutated: the parse, signature and value gate are read-only. `LedgerIsLive` only calls `Contains`.
2. Bridge rejects. `ApplyBlock` calls `RevertTo(mark)` on any error (757-758), and the guard repeats it, as a no-op if nothing moved. The same applies to BRIDGE_MISMATCH after a successful apply, and to the effects-structure failures at 199-232, through the guard.
3. Coin REJECTED (`ApplyPlaced` → `apply_block_placed`, indexed_engine_inc.hpp:311-334):
   - `spend_at_placed` and `create_at_placed` return every reject before their first mutation. Each mutating op runs to completion and pushes its journal entry, with no early return between `clear_at`/`set_at` and `journal.push_back`.
   - `fail` runs `revert_placed_unchecked` over exactly the completed ops: tree inverse in reverse order, `stage_alloc_inverse`, `alloc.undo`.
   - Reads during the inverse go through `kv_overlay` and `stage`, so they see the in-block values.
   - Pending frees are created only by this block (`pending.empty()` asserted on entry) and undone by `alloc.undo`.
   - Then `Connect` returns COINSTATE_REJECTED and the guard reverts the bridge.
4. STATE_MISMATCH: `RevertPlaced` (validated undo) or, if that fails, POISONED → `Reopen` at the parent (no checkpoint has happened yet).
5. Durable residue on a reject: only the synced body. The journal and marker are written only after the root check (255-257); the index entry is written later by `MarkFailedAtomic` with true `HAVE_DATA`.
6. Default-config detection backstop: the next `OnConnect` compares the live root with `pprev->stateRoot` (sink 271-293) before using the state.
7. The producer projection path (`ProjectPlacedStateRoot`) uses the same REJECTED contract on the live engine, plus a revert guard and a Reopen fallback.

Conclusion: the argument closes.

### C. Bridge unwind on any non-success
1. `BridgeUnwindGuard` is constructed immediately after `Checkpoint()` (88-98) and references `bridge_mark`, which is declared before it, so the lifetime is safe.
2. `committed = true` is set only after `CommitConnect` returns. That is a synced batch (block_db.cpp:220-226), so the guard is never disarmed before durability.
3. Every `return` between 104 and 278 and every exception unwind runs the destructor. A throw from inside the destructor (allocation in `RebuildNullifierKeyIndex`) means `std::terminate`, which fails closed.
4. Mark validity: `RevertTo` compares journal lengths. Between mark and revert nothing in `Connect` calls `Decode`, `Reset` or `RestoreTo`: `VerifyBatch` and the ledger view only read. Journals are never trimmed in-process.
5. `BlockCommit::Connect` has exactly one caller (sink 325), and every live-bridge mutation site is enumerated. Connect is guarded; `RebuildBridgeTo` is followed by root checks and its failure leads to `restore_pre_bridge` or a startup refusal; the sink's snapshot calls are covered. The guard runs synchronously before `Connect` returns, hence before any other block, and all of this happens under `cs_main`.
6. Residue: if an exception escapes `Connect`, `RemoveSnapshot(bh)` is skipped. That leaves a correct pre-state snapshot of `bh` in RAM (keyed by the hash that commits the parent), so it is benign. A `SnapshotFor` push may evict an old snapshot (cap 64), which only costs a root-checked rebuild.

Conclusion: the argument closes. Exception propagation past the sink is the filed swallow issue.

### D. Cross-store unwind ordering
Connect mutation order:
- bridge (RAM);
- C1 body (durable);
- RAM index position and HAVE_DATA (true facts);
- coin state (RAM);
- C2 journal and marker;
- C4 coin checkpoint;
- C5 index, tip and marker clear;
- then bridge.dat (best effort, after the commit, never ahead);
- then RAM tip and flags in `ConnectTip`.

Failure points:
- Before the coin apply: the bridge is unwound and the body is benign.
- Coin reject or mismatch: the coin state is unwound inside `Connect`, then the guard unwinds the bridge. Reverse order.
- C2 throws: coin RAM is at the child, not checkpointed. The guard reverts the bridge, then the sink `Reopen`s the coin state at the parent. Both are at the parent before control leaves `OnConnect`, and the stores are independent in RAM. A leftover durable marker is handled at restart.
- **C5 throws after C4 succeeded**: the guard reverts the bridge to the parent, but `RecoverCoinState` reloads the coin state at the child, which is ahead. Contained only by the fatal latch and an asynchronous `RequestShutdown`. `getcoin`, `CoinIsLive` and mempool `LiveSlots` read the child state without checking the latch. **Gap → filed (Info).**
- Disconnect mirror: C4 (parent checkpoint) then `CommitTip` throws. `restore_pre_bridge` puts the bridge back at the child, and the coin state is left at the parent (behind). Same window. Recorded in the same issue.

Conclusion: the argument closes except at the post-C4 commit failure.

**Issues filed**:
- `audits/state-consistency/issues/plausible/db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt.md` (Info)

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- Release-admission `m_tip_reject` is cleared only by the connect and disconnect notifications. That is mempool policy, not chain-derived state.
- `register_chain` and `nullifier.insert` mutate the leaves before `journal.push_back`. A `bad_alloc` on the push leaves an unjournaled mutation that `RevertTo` cannot undo. This is a variant of the filed exception-swallow issue. The next connect's bridge-root check against the parent poisons, so it fails closed at the next block.

**Items to add to enumeration lists** (coordinator to scope-check):
- **To `security-properties.md`** (under "Atomicity of a failed or rejected connect"): `Fatal-window quiescence: after a connect or disconnect latches FATAL, no reader (RPC getcoin, mempool liveness, light serving) answers from a store left ahead of or behind the tip before shutdown completes.`
- **To `failure-modes.md`**:
  - `Local-fault recovery reloads the last durable checkpoint, which is itself ahead of the tip (C4 landed, C5 failed), so the "recovered" RAM state is the un-repaired crash state and is readable until halt.`
  - `Journal entry pushed after the tree mutation it records, so an allocation failure on the push leaves an unjournaled mutation that mark/revert cannot undo.`
- **To `code-locations.md`**: `node/src/rpc/node_rpc.cpp::getcoin` (527-552); `node/src/node/node_context.cpp::BuildMempool` liveness lambda (1967-1981) and `CoinIsLive` (1956-1960); `node/consensus/state_engine.hpp::Lru/Store::commit/LdbBackend::kv_overlay` (536-650, 284-306); `node/src/chainstate/chainstate_manager.cpp::AdmissionVerdictFor` (1272-1280).
- **To `spec-statements.md`**: none new.

**Missing from targets**: none.

**Ambiguities / uncertainties**:
- Whether the operator considers the fatal-to-shutdown window part of "used or served". I read the property paragraph as yes and filed at Info.
- I did not measure the RPC shutdown latency after `RequestShutdown()`.
- I did not check that recovery actually rolls back (rather than forward) the C4→C5 state. That belongs to the recovery subtree; a related issue (`coin-state-recovery-classifies-behind-by-root-before-consulting-marker`) exists.
