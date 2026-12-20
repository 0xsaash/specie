# Sub-property Audit Run: disconnect-inverse — coin state, bridge, history, ring

**Batch**: `security-properties.md` — the four per-store children of "Disconnect exactly inverts connect"

**Items audited** (aviation-style readback):
- A (Coin state revert from recorded placement — the revert record restores the tree, allocator and auxiliary maps exactly, or fails without mutation): the argument closes for the durable engine (`IncImpl`), which every production `CoinState` uses. The record is keyed by (height, hash) (`block_db.cpp:115-121`). A forward-regenerating preflight checks it before any mutation (`indexed_engine_inc.hpp:340-399`). The allocator is inverted from its exact journal (`indexed_ledger.hpp:237-277`), and the root is compared with the parent `stateRoot` before checkpoint (`block_commit.cpp:306-313`). Any fault during the revert poisons the engine, and the sink reopens the checkpoint. `MemImpl`'s inexact revert cannot be reached in production. No new issue.
- B (Bridge registry and nullifier IMT rewind — disconnect restores IMT next-pointers, reserves and registration words for the parent, in reverse op order): the argument closes. Production disconnect does not replay the journal backwards. It restores a whole-state snapshot keyed by block hash, with the registry and nullifier `H` and leaves (next-pointers and balances included) and the registration words, and rebuilds the nullifier key index. That state is checked against the parent's `bridgeRoot` (`coin_state_commit_sink_graft.cpp:439-466`, `node_context.cpp:921-937`). When no snapshot exists or the check fails, it falls back to a fail-closed rebuild from the chain. The LIFO `RevertTo` used for in-block and projection rollback is exact (`registry_tree.hpp:207-233`, `nullifier_tree.hpp:96-120`, `bridge_state.cpp:200-216`). No new issue.
- C (History truncate — disconnect truncates the history accumulator to the parent count and the resulting root equals the replay root at the parent height): the argument closes, but the mechanism is not what the item says. A disconnect does not truncate history directly. The history worker is driven to the captured active-tip ancestry: `HistoryArchive::TruncateTo` cuts back to the fork found by leaf identity, then the archive re-appends from that ancestry (`history_archive.hpp:85-98`, `history_accumulator.hpp:110-146`, `history_service.hpp:50-64,194-207`). Truncation is an exact prefix cut, so the root equals the replay root. Every served root or receipt is bound to a named tip by leaf identity. No new issue.
- D (Coinbase ring rewind — disconnect restores the ring entries matured or retired by the block): the argument closes in a trivial way. The node keeps no mutable or durable ring (`coinbase_ring.hpp:10-11`), so it has nothing to rewind. Every ring use re-derives the ring from the block's own parent ancestry (`node_context.cpp:3191-3246`, `3496-3545`). The matured coins that a block inserted into S are removed by the A revert (they are `Created` events in the placed journal). No new issue.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Revert record bound to the exact block` — closes. The key is `'j' || height_be64 || hash32` (`block_db.cpp:115-121`), and `BlockCommit::Disconnect` passes the index entry's own height and hash (`coin_state_commit_sink_graft.cpp:400-405`, `block_commit.cpp:290-305`).
- Inside A: `Preflight proves the record is the forward transition into the current off-root state` — closes (`validate_placed_undo`, see argument).
- Inside A: `Fail-without-mutation on every failure path` — closes at the `RevertPlaced` level (MALFORMED, or a fault in the const preflight, returns before any mutation). At the Disconnect level a mid-revert fault or a root mismatch is restored by `Reopen()` to the checkpoint. A `DB_WRITE_FAIL` after the parent checkpoint is the known, already-filed window (see Notes).
- Inside A: `Non-durable engine excluded from production` — closes (all five `CoinState` constructions in `node/src` are durable).
- Inside B: `Snapshot-restore path` (production disconnect) — closes.
- Inside B: `Journal RevertTo path` (in-block and projection rollback) — closes.
- Inside B: `Rebuild fallback path` — closes (fail-closed against every bridge-op block's committed root and against the target's root).
- Inside B: `Generation-skip restore` (`RestoreTo` skips decode when `state_gen` matches) — closes. Every live mutation bumps a monotone counter, and two entries can share a generation only when their contents are identical.
- Inside C: `Fork detection by last-leaf identity` — closes because leaves are block-id hashes and block ids bind their parent.
- Inside C: `Failed drive leaves RAM archive partially mutated` — closes. Readiness is dropped before mutation, `RunDriveLocked` marks the service degraded, and the next `Drive` runs `Recover()` from headers.
- Inside D: `Ring re-derivation bound to the block's branch` — closes. It walks `pprev` from the parent, and bodies are looked up by hash.

**Context loaded**:
- Code: `node/consensus/indexed_engine_inc.hpp` (all), `indexed_ledger.hpp:30-300,485-580`, `registry_tree.hpp`, `nullifier_tree.hpp`, `ring.hpp`, `history_w24.hpp:100-145`, `state_engine.hpp` (NodeId scheme); `node/src/ledger/coin_state.cpp:270-690`, `i_coin_state.hpp:40-158`; `node/src/chainstate/block_commit.cpp:150-352`, `coin_state_commit_sink_graft.cpp:140-573`, `bridge_state.cpp` (all), `bridge_state.hpp:150-298`, `coinbase_ring.hpp`; `node/src/storage/block_db.cpp:110-215`; `node/src/node/history_archive.hpp`, `history_accumulator.hpp`, `history_service.hpp`, `history_worker.hpp`; `node/src/node/node_context.cpp:470-500,590-620,900-1022,1140-1175,3153-3246,3490-3545,4735-4785`; constructor census of `CoinState` across `node/src`.
- Spec: `#ds-reorg-exact-inversion` (rule:reorg), `#ds-coinbase-ring` (def:ring), `#csm-7-disconnect-reverse`, `#csm-disconnect-bridge-rebuild-to-parent`, `#reorg-effect-reg-words`, `#dwo-disconnect-order`, the def:bridgeimt statement at spec-statements.md:959.
- Failure modes: lines 15, 18-19, 23, 24-29, 32-35, 39, 42, 52-53, 57-62, 82-87 of `failure-modes.md`.
- Earlier run logs and issues were read for research only: `failed-connect-unwind-and-cache-coherence.md` (the disconnect `CommitTip` failure window), `per-block-lifecycle-connect-failedconnect-disconnect-reorg.md`, `trailing-replica-revert-not-checked-against-parent-header-root.md`, `db-write-fail-after-coin-checkpoint-...md`, `commit-sink-unwired-admission-and-bridge-root-verifiers-default-permissive.md`.

---

## Argument summary

### A — Coin state revert from recorded placement

**Claim, stated precisely.** Take any block B that is the committed tip, with parent P. `CoinStateCommitSink::OnDisconnect(B)` → `BlockCommit::Disconnect` → `CoinState::RevertPlaced(record_B)` must leave the following equal to their values at P's checkpoint: the persistent tree (root and on-disk node set), the allocator (`h`, `free`, `holes`, `pending`) in RAM and on disk (`H`, `F*`, `O*` keys), and the commitment→index multimap (`K*` keys). Otherwise it must fail before any of that becomes durable or used. The adversaries are a miner (whose block contents shape the record) and the environment (IO errors, allocation failure, corrupt records). No peer can write a record.

**Steps.**

1. *The record belongs to B.* Connect writes `WriteJournal(height, block_hash32, placed_record)` (`block_commit.cpp:256`), where the record is `CombinePlacedRecord(EncodePlacedJournal(journal), alloc_journal_encode(aj))` produced by this very apply (`coin_state.cpp:517-518`). Disconnect reads it with `ReadJournal(height, block_hash32)` (`block_commit.cpp:291`). `JournalKey` is `'j' || be64(height) || hash32` (`block_db.cpp:115-121`), so a record from another branch or height cannot be used. Height and hash come from the `CBlockIndex` being disconnected (`coin_state_commit_sink_graft.cpp:400-405`). A missing record gives JOURNAL_MISSING and a read exception gives DB_READ_FAIL, both before any mutation (`block_commit.cpp:290-304`).

2. *Decode is strict.* `SplitPlacedRecord` rejects short, overrunning or trailing input. `DecodePlacedJournal` checks tags and lengths. `alloc_journal_decode` checks `4 + 17n` length, kind ≤ PendErase and `alloc_prim_valid` (`indexed_ledger.hpp:79-108`). Any failure returns MALFORMED before mutation (`coin_state.cpp:534-540`).

3. *The preflight is the anchoring step.* For the durable engine (`uses_alloc_journal() == true`), `validate_placed_undo` (`indexed_engine_inc.hpp:340-399`) runs on a scratch copy:
   - it checks the current allocator is well-formed and that `scratch = undo(alloc, aj)` is well-formed with `pending` empty;
   - it walks the placed journal forward from `scratch`. For each `Created` it requires the slot to be available in `scratch`, not pending, with the tree key present and the map holding that index. For each `Freed` it requires the slot to be unavailable in `scratch`, the tree key absent and the map not holding the index. Each index may appear at most once;
   - while walking it regenerates the allocator journal with the same primitives (`place_at` / `defer_free` / `commit_frees`) that `apply_block_placed` uses (`indexed_engine_inc.hpp:271-338`);
   - it requires `scratch` after regeneration to equal the live `alloc` field by field, and the regenerated journal to equal `aj` primitive by primitive.

   So the decoded record must be exactly the forward transition from some allocator state S₀ into the current state. Because `undo` is deterministic, S₀ is the state the record names as pre-block. A fault inside the const preflight returns before mutation: StorageError → IO/CORRUPT, other exceptions → CORRUPT (`coin_state.cpp:541-551`).

4. *The inverse is exact.* `revert_placed_unchecked` (`indexed_engine_inc.hpp:402-412`) walks the placed journal in reverse. It calls `clear_at` for each Created and `set_at` for each Freed (`indexed_engine_inc.hpp:209-224`). Both maintain the sorted `K` index vector and delete the key when the vector empties (`set_store`, :91-101), so a commitment that did not exist at P leaves no empty-valued key behind. Next, `stage_alloc_inverse(aj)` stages the reverse of each FreeIns/FreeErase/HoleIns/HoleErase as a disk mutation (:126-149), and `alloc.undo(aj)` restores `h` (from `SetH.a`), `free`, `holes` and `pending` in reverse (`indexed_ledger.hpp:237-277`). Every `undo` step `SPECIE_ENSURE`s its precondition, which is fail-stop. `commit()` writes `H` from `alloc.h` (`indexed_engine_inc.hpp:431-436`). Pending is empty after the revert, which the preflight guarantees, so `finish_block` inside `commit` does nothing. Tree nodes are keyed by position `(height, prefix)` (`state_engine.hpp:55-75`), so putting the same leaf set back produces the same node records at the same keys.

5. *Committed-root check.* `BlockCommit::Disconnect` requires `RootEq(computed, parent_state_root32)`, where `parent_state_root32` is `index.pprev->stateRoot` (`coin_state_commit_sink_graft.cpp:403`, `block_commit.cpp:309-310`). Only after that does it call `Checkpoint()` and then `CommitTip` with the parent's height, hash and root (`:312-327`). Off-root exactness rests on step 3. As the consensus spec says, "S carries no allocator state" (`#ds-reorg-exact-inversion`), so the allocator is local bookkeeping that can only be anchored to its own record. Step 3 anchors it to the record.

6. *Every failure path is total-or-nothing.*
   - MALFORMED, or a preflight fault: no mutation.
   - StorageError during `revert_placed_unchecked`: `LdbBackend` poisons on any non-OK status or corrupt record (code-locations `state_engine.hpp:231-260`). The status is IO_ERROR or CORRUPT, mapped to COINSTATE_ERR, and the sink calls `RecoverCoinState()` → `Reopen()`. `Reopen()` destroys the engine and reopens the durable checkpoint (`coin_state.cpp:678-689`), and that checkpoint is still B's committed state because the RAM changes were only staged.
   - Other exceptions such as `bad_alloc`: `poison_io` and IO_ERROR, then the same reopen.
   - Reverted root ≠ parent root: STATE_MISMATCH, then the same reopen (`coin_state_commit_sink_graft.cpp:474-479`).
   - `SPECIE_ENSURE` inside `revert_placed`/`undo`: abort, which is fail-stop.
   - In every case the bridge is put back to the pre-disconnect blob (`:468-470`) and the result is ENGINE_POISONED, which is fatal in `DisconnectTip`.

7. *Alternative engines.* `MemImpl` (`coin_state.cpp:320-413`) reverts with `ledger_revert_placed`. That function rebuilds the allocator with `rebuild_from(map)`, which clears `free` and turns freed slots below `h` into holes (`indexed_ledger.hpp:201-218,493-504`), so its preflight is vacuous and the revert is not exact. It is built only by `CoinState(int depth)`. The production constructions are `node_context.cpp:473` (live), `:4026` and `:4038` (producer trailing), and `frontier_follower.cpp:117,120`. All take a directory and so use `IncImpl`. The inexactness therefore cannot reach any state the node serves or relies on.

8. *Projection and trailing paths that reuse the revert.* `ProjectPlacedStateRoot` applies to the LIVE engine and then reverts with the same checked `RevertPlaced`, plus a root guard that falls back to `Reopen` and then fatal (code-locations `node_context.cpp:5515-5587`). Off-root exactness is again step 3. `FrontierState::RevertOne` and `ProducerTrailing::RevertOne` use the same (height, hash)-keyed journal and the same checked `RevertPlaced` on their own durable engines. They do not compare the result with the parent header root, which is already filed (`trailing-replica-revert-not-checked-against-parent-header-root`).

**Failure-mode cross-check.**
- FM 19 (allocator re-derived instead of replayed): appears only in `MemImpl`, which production cannot reach.
- FM 23 (alternative engine weaker): same `MemImpl` scope.
- FM 52 (revert after mismatch is partial): the connect-side STATE_MISMATCH_POISONED path calls `RecoverCoinState`.
- FM 57 (undo bound to the wrong block): key is height+hash.
- FM 58 (reverted state not checked): coin root is checked, and off-root state is checked by the preflight.
- FM 62 (corrupt undo treated as absent): decode failure is MALFORMED → COINSTATE_ERR → poisoned, not absent.
- FM 13 (silent no-op mutation): the preflight's `touched` set and its presence/absence checks reject double-touch and no-op records.

**Gap search (each closed).**
- (i) The preflight checks that a `Created` slot has *a* tree key, not that the leaf equals the recorded commitment. A map/tree incoherence that predates the revert would survive it, but the revert does not create one, and the deep consistency check is the sibling property's job.
- (ii) Projection apply plus revert leaves staged node and `K`/`F`/`O` writes that cancel out. Because keys are positional, the final staged values equal P's.

### B — Bridge registry and nullifier IMT rewind

**Claim, stated precisely.** After `OnDisconnect(B)` returns COMMITTED, the live `BridgeState` must equal the replay state at P. That means registry leaves (chain_id, anchor_state, mono, balance, next_index, next_value), registry `H`, nullifier leaves and `H`, `m_reg_words`, `m_nullifier_keys`, and the cached roots and encoding. Every failure must leave the bridge at B's state. The in-block `Mark`/`RevertTo` must invert a block's ops in reverse order. The "in reverse op order" wording fits only the second mechanism, which is flagged under Ambiguities.

**Production disconnect path** (`coin_state_commit_sink_graft.cpp:394-499`):

1. The current (B) state is encoded first, as `pre_bridge` (`:410-421`). If encoding throws, the function returns ENGINE_POISONED before any mutation.
2. `RestoreTo(hash(B))` (`bridge_state.cpp:314-332`) finds the newest snapshot keyed by B's hash. `OnConnect` takes that snapshot with `SnapshotFor(bh)` *before* applying B (`coin_state_commit_sink_graft.cpp:323-324`), so it encodes P's state. It is removed if the connect fails (`:336-337`), which keeps a never-committed block's snapshot from being kept (FM 53). The blob is `Encode()` of the full state: both trees with every leaf and `H`, plus the reg words (`bridge_state.cpp:217-258`). `Decode` (`:440-544`) rebuilds fresh trees with empty journals, requires dense indices (`leaves.size() == H`, every idx < H), checks the sentinels, binds each reg-word entry to its key by `RegParamsChainId(p) == key`, requires each reg-word chain to be registered, calls `RebuildNullifierKeyIndex()` and invalidates every cache (`InvalidateAll`, encoded cache reset).
3. If the generation matches, `RestoreTo` skips the decode (`:318-325`). That is sound only if every live mutation bumps `m_state_gen` from the monotone `m_gen_counter`. Checked:
   - `RegisterChain` and `CreditReserve` → `InvalidateRegistry`;
   - releases → `InvalidateAll` (`:739`);
   - `RevertTo` → `Invalidate*`;
   - `Decode` and `Reset` → `InvalidateAll`.

   `m_reg_words[chain_id] = …` (`:595`) comes after `RegisterChain` has already bumped, and nothing can snapshot in between. `m_nullifier_keys` is updated only together with the release-success `InvalidateAll`. Two snapshot entries can share a generation only if no mutation happened between them, so their blobs are identical. No path writes `m_registry`, `m_nullifier` or `m_reg_words` without a bump.
4. *Verification against the parent commitment.* When a snapshot is restored, `m_verify_bridge_root(*parent)` is wired in production (`node_context.cpp:491-492`) to `BridgeMatchesCommittedRoot` (`:921-937`). That function rebuilds P's op digest from P's body and compares `BridgeRoot(bd)` with `parent->bridgeRoot`. If the check fails, or no snapshot is retained (restart, more than 64 deep, or trimmed), the sink calls `RebuildBridgeTo(parent, true)` (`:940-1022`). The rebuild resets the bridge, replays every block from genesis along the parent's `pprev` chain, and checks the replayed root against each bridge-op block's committed `bridgeRoot` and against the target. Any mismatch or missing body returns false, which leads to `restore_pre_bridge` and ENGINE_POISONED (`coin_state_commit_sink_graft.cpp:446-465`). This satisfies `#csm-disconnect-bridge-rebuild-to-parent`.
5. *IMT next-pointers and `H`.* The bridge root is `imt::root` over the occupied leaf positions, and both `Decode` and the LIFO revert keep leaves dense in `[0, H)`. So `H` and the occupied positions are fixed by the leaf set the root commits to. Next-pointers are part of `leaf_hash` (`registry_tree.hpp:72-76`, `nullifier_tree.hpp:52`), so they are committed by the root.
6. *Off-root registration words* (`#reorg-effect-reg-words`: "not individually committed by bridgeRoot"). The snapshot path restores them from the blob taken from live state at P, and each entry is hash-bound to its chain_id. The rebuild path re-derives them from bodies (`ApplyBlock` at `:595`). Neither path consults a separately stored source, so they match P's replay value.
7. *If the coin-state disconnect fails after the bridge was restored*, `restore_pre_bridge` decodes `pre_bridge` and the result is ENGINE_POISONED (`:468-498`).

**In-block and projection rollback** (`Mark`/`RevertTo`, `bridge_state.cpp:196-216`):
- `RegistryTree::revert_last` pops LIFO. A Register undo erases `new_index`, restores the low leaf's `next_index`/`next_value` and sets `H = new_index` (the value before `H++`). An Update undo restores `anchor_state`, `mono` and `balance` (`registry_tree.hpp:209-233`). `NullifierTree::revert_last` mirrors this (`nullifier_tree.hpp:98-114`). LIFO order is the exact reverse of application within each tree, and the two trees are independent, so reverting the registry first and the nullifier second is harmless.
- Reg words: `RevertTo` erases the words of chains that are no longer registered. In-block code writes reg words only for newly registered chains, after `CheckRegistration` has confirmed the chain was not registered (`bridge_state.cpp:584-595`), so nothing else needs restoring.
- The nullifier key index is rebuilt whenever the nullifier journal moved.
- Root caches are invalidated through `Invalidate*`.
- `ProjectOnto` runs on a `ProjectionScratch()` copy (`:762-791`), so the live state is not touched.

**Failure-mode cross-check.** FM 15 (generation cache): argued in step 3. FM 32-35: covered. FM 53: covered. FM 57 (snapshot keyed by hash; a block hash fixes its parent): covered. FM 60 (verifier unwired): wired in production. The default-permissive behaviour when it is unwired is filed already (`commit-sink-unwired-...`). FM 85 (primed snapshots): the rebuild primes each snapshot from the replay state just before applying block `idx`, so each one is keyed to the block whose pre-state it holds.

### C — History truncate

**Claim as the code implements it.** At any time the history service is serving (`m_ready && !m_degraded && m_has_tip`), its archive equals `hist_leaf` applied over the block ids of the ancestry of `m_tip_id`, levels included. Any root or receipt it serves for a requested tip T with `count` leaves equals the replay root over T's ancestry. After a disconnect, the next drive brings the archive to the parent's count and root.

The node has no header-committed history root. The history frontier is attested by the fold aggregate. So "replay root at the parent height" means the root of the active-chain block ids `[0, parent.height]`.

1. *Trigger.* `UpdateForReorg` calls `DriveFrontier(fork)` → `NotifyHistory(ActiveTip())` (`node_context.cpp:5148,4780-4782`). The worker captures the target `CBlockIndex*` and drives `HistoryService::Drive(CBlockIndexAncestry(target))` (`:4735-4778`). Every id comes from `tip->GetAncestor(h)->GetBlockHash()`.
2. *Choosing the operation* (`history_service.hpp:50-64`). If there is no tip or the service is degraded, it runs `Recover()`, a full rebuild from headers that takes nothing from the store (`history_accumulator.hpp:43-72`). Otherwise, if the leaf at `C-1` equals `hist_leaf(target.IdAt(C-1))` (`ExtendsCompletedLocked`, :181-192), it runs `OnConnect`. If not, it finds the largest `h` whose leaf `h-1` matches (`FindForkLocked`, :194-207) and runs `OnReorg(h)`. A leaf match at `h-1` implies the whole prefix `[0, h)` matches: the leaves are hashes of block ids, a block id fixes its parent, and the archive was itself built from one `CBlockIndex` ancestry (by `Recover` or by an earlier drive under the same rule).
3. *Truncate is an exact prefix cut.* `TruncateTo(n)` keeps `n >> lv` nodes at each level and drops empty top levels (`history_archive.hpp:85-98`). A node at `(lv, i)` depends only on leaves `[i·2^lv, (i+1)·2^lv)`, so the kept nodes are exactly the replay nodes for count `n`. `Append` then rebuilds the same nodes a replay would (`:58-82`). `FrontierAt(count)` and `Root()` are functions of those level nodes alone.
4. *Failure handling.* `OnReorg` drops `m_ready` before truncating and restores it only after `PersistReorgFrom` or `PersistRewriteFrom` succeeds (`history_accumulator.hpp:110-146`). Any failure, or a thrown exception, sets `m_degraded`, and the next drive goes through `Recover()` (`history_service.hpp:211-247`). A not-ready archive is never served: `ServeProof*`/`RootAtCount` check `m_degraded`/`m_has_tip`, and `AuthenticatedRootAt`/`BuildReceipt` check `m_ready`.
5. *Binding what is served to the tip.* `ServeProofAtTip` and `RootAtCount` require `Archive().LeafAt(count-1) == hist_leaf(want_tip_id)` (`:120-163`). So even while the archive lags behind a disconnect, a root is served only for a tip whose ancestry it really contains. The anchoring consumer looks up `top->GetAncestor(H)` and checks that leaf (`node_context.cpp:1145-1157`). The fallback replays from the ancestry.

**Failure-mode cross-check.** FM 39 (no truncate; rebuild from the wrong source): `TruncateTo` exists, and rebuilds use headers only. FM 42 (RAM archive left partially mutated): readiness gate plus degraded state lead to `Recover`. The sibling "Archive RAM-store coherence" is not argued here.

### D — Coinbase ring rewind

**Claim.** After disconnecting B, every ring value the node uses for the next block on P's branch must equal the replay ring at P. That covers slot contents, the root, and the matured set for the block after P. The coins that B moved from the ring into S must be gone from S.

1. *No mutable ring exists.* `coinbase_ring.hpp:10-11` says "the node derives it from chain history and keeps no separate durable ring store". The `CoinbaseRing`/`CoinbaseMaturityRing` instances in `node/src` are function-local: `ComputeRingTransition` (`node_context.cpp:3191-3246`) and `GetConfirmedRingWitnessByHash` (`:3496-3545`). The stateful `apply_block` in `consensus/ledger.hpp:689-710` has no caller in `node/src`. A disconnect therefore has no ring to rewind, and the "popped entries" are re-read from the body of block `height-N` on the branch.
2. *Derivation is bound to the branch.* Both functions walk `a = parent; a = a->pprev` for N steps and read each body with `GetBlockBody(a->GetBlockHash())`. That function looks up by hash: the RAM cache keyed by hash, then the indexed body position, then the pending body keyed by hash (`:3153-3189`). A missing non-genesis body fails closed (`io_error` / `return false`). Genesis maps to an empty body. Heights below N stop at genesis, so the early slots stay empty (`#ds-coinbase-ring`: "popped list is empty for h ≤ 2^d").
3. *S-side effects.* At connect, matured coinbases come from the block's `effects` (`block_commit.cpp:198-226`) and are applied as `coinbase_matured` creates (`indexed_engine_inc.hpp:325-327`). They are therefore `Created` entries in the placed journal, and A removes them exactly. The ring slot that B overwrote with its own coinbases needs no restoration, because the next derivation from P re-reads block `P.height+1-N`'s body.
4. *The connect path itself holds no ring.* The binding between the matured section and the parent ring is checked at selection time by re-deriving `ringRoot` (`#…ringRoot` admission statements) and in the fold precheck. Both are sibling per-block properties and are not argued here.

**Failure-mode cross-check.** FM 25: handled for missing bodies, early heights and genesis, and the walk is branch-bound. Whether ancestor bodies are re-checked against `payloadRoot` (FM 7) is a separate item. FM 26: not applicable, since there is no ring state. The source of popped entries is tied to the disconnected block's branch by `pprev`.

---

**Issues filed**: none. Every gap I examined closed on static reading or is already filed:
- the disconnect-side `CommitTip` failure window: `db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt` (its disconnect mirror is in §Description, line 34);
- the trailing replicas not comparing the reverted root with the parent: `trailing-replica-revert-not-checked-against-parent-header-root`;
- the verifier defaulting to permissive when unwired: `commit-sink-unwired-admission-and-bridge-root-verifiers-default-permissive`.

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- `RegistryTree::journal` and `NullifierTree::journal` are never trimmed after a successful connect; only `Decode`/`Reset` clears them. In steady state, with no restores, they grow by one `Undo` per bridge op for the life of the process. This is memory growth (node-liveness), not divergence.
- `RebuildBridgeTo` (used on the disconnect fallback) calls `Persist()` and writes `bridge.dat` bound to the *parent* before `BlockCommit::Disconnect` has moved the tip. If the coin-state disconnect then fails, RAM is restored to B but `bridge.dat` names P. Startup reconciliation by (height, hash, root) catches this, and the failure is fatal, so it is not divergence. It is still a write that lands before the event that justifies it (FM 97); the durable-ordering auditors should look at it.
- `SnapshotFor` updates an existing entry in place without moving it to the back. Retention order can then differ from chain order, and `RestoreTo(X)` may pop a still-active ancestor's snapshot, which forces a rebuild later. This affects performance only.
- The stateful `specie_fold_prove` path in `proverd` (`server.rs` OP_PROVE, a held ring and tree with "stateful reorg reset retired") has no rewind. The node does not use it.

**Items to add to enumeration lists** (proposed only):
- **To `security-properties.md`**:
  - Reword D as "Coinbase ring derived, not rewound — the node holds no ring state; every ring value is re-derived from the block's own parent ancestry by hash, and matured-coin inserts are reverted by the coin-state placed journal." The current wording presumes a rewind primitive that the design deliberately lacks.
  - Reword C as "History follows the active tip by fork-truncate-and-reappend — the archive is driven to the captured active-tip ancestry, the fork is found by leaf (block-id) identity, truncation is an exact prefix cut, and every served root is bound to a named tip by leaf identity."
  - Add under B: "Bridge disconnect snapshot-restore verified against the parent bridgeRoot, with chain-rebuild fallback; generation-skip restore is sound only if every mutation bumps the generation."
- **To `failure-modes.md`**:
  - "Generation-skip restore: a snapshot restore skips decode when the stored generation equals the live one; any mutation path that does not bump the generation (or a reused generation) turns restore into a silent no-op."
  - "Snapshot decode accepts incomplete off-root data (e.g. `Decode` checks reg-word binding and registration but not that every registered chain has reg words; completeness is checked only in `LoadBound`)." Today this holds by construction.
  - "Disconnect fallback rebuild persists the rebuilt store (`bridge.dat`) before the disconnect commits."
- **To `code-locations.md`**:
  - `node/src/node/node_context.cpp` `BridgeMatchesCommittedRoot()` 921-937 and `RebuildBridgeTo()` 940-1022 (the disconnect verifier and fallback);
  - `ComputeRingTransition()` 3191-3246 and `GetConfirmedRingWitnessByHash()` 3496-3545 (ring re-derivation);
  - `GetBlockBody()` 3153-3189 (hash-keyed body lookup feeding ring and bridge rebuild);
  - `CBlockIndexAncestry` / `NotifyHistory()` / `DriveHistoryOnce()` 4735-4778;
  - `node/src/node/history_service.hpp` `Drive()` 50-64, `ExtendsCompletedLocked()` 181-192, `FindForkLocked()` 194-207, `RunDriveLocked()` 209-247;
  - `node/src/storage/block_db.cpp` `JournalKey()` 115-121;
  - `node/consensus/indexed_engine_inc.hpp` `set_store()` 91-101 (deletes the key when empty) and `stage_alloc_inverse()` 126-149.
- **To `spec-statements.md`**: the `coinbase_ring.hpp` header contract ("the node derives it from chain history and keeps no separate durable ring store") is design documentation, not spec. Nothing else is missing that this argument cites.

**Missing from targets**: none.

**Ambiguities / uncertainties**:
- B's wording ("in reverse op order") describes the journal mechanism, but production disconnect uses whole-state snapshot restore or a forward rebuild. I argued both readings: reverse-order exactness for `RevertTo`, and parent-state exactness for disconnect.
- C's wording assumes the history is truncated as part of disconnect. In the code, history is driven asynchronously after the tip moves. Until the drive runs, the archive can lag at the old tip, but served values are tip-bound by leaf identity, so a lagging archive cannot serve a wrong root for the tip a caller names. If the intended property is "synchronous with the tip", the code does not do that. I judge that acceptable, because nothing relies on the archive matching the active tip without naming the tip.
- A's "fails without mutation": at the `RevertPlaced` level this holds for decode and preflight failures. A fault in the middle of the revert mutates RAM and poisons the engine, and the sink restores the checkpoint with `Reopen()`. I read "fails closed and restores the checkpoint before anything uses the state" as satisfying the claim.
- Everything above is static reading; nothing was compiled or run. Tests that would confirm the key steps:
  - A fuzz of `validate_placed_undo` that mutates a single primitive or event in an otherwise valid record and expects false. This is existing `indexed_engine_inc_placed_fuzz.cpp` territory.
  - A `connect → disconnect → connect` test that compares `TestAllocatorSnapshot` and the `K`/`F`/`O`/`H` keyspaces byte for byte.
  - For the generation-skip: `ReplaceSnapshotForTest`, then a disconnect, checking that the decode ran (`m_decode_calls`).
  - For C: a `HistoryService` test that drives A→B→A' and compares `Root()` with a fresh archive built from A' ancestry.

## Coordinator note (2026-12-19)

Ticked A, B, C, D in `security-properties.md` (readback descriptions matched the dispatch). Following the operator's instruction for this run, none of the proposed list additions above were applied; they are recorded here only. No "Missing from targets" entries, so `missing.md` is unchanged.
