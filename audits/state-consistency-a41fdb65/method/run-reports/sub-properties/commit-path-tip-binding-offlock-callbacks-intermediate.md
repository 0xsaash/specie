# Sub-property Audit Run: commit-path tip binding, off-lock references, callback re-entrancy, intermediate-state observation

**Batch**: `security-properties.md#commit-path-serialization` — four children of "Commit-path serialization and consistent snapshots", each argued on its own terms. I did not argue by composition and did not rely on the parent's verdict.

Items audited:
- A (Background results bound to their tip): **the argument closes for every derived or served output.** Each of the four workers keys what it publishes to the block identity it computed against (history: captured tip id; producer: header hash of the folded block; follower: driven synchronously under `cs_main`; release admission: re-checks the tip under the lock before inserting). The wording "re-check tip identity before publishing" is met by binding to the computed-against tip, not by a live-tip re-check, and that is the correct design. The release-admission tip-reject cache has a race that is not keyed to the tip, but it only affects mempool liveness, so it is out of scope (see observations). No new issue.
- B (Stable references in off-lock work): **the argument closes, but by an undocumented invariant rather than as worded.** The only off-lock holder of block-index pointers is the history worker (`CBlockIndexAncestry`). It is safe because `BlockManager::m_block_index` is an append-only `std::map` (no erase anywhere), and `pprev`/`pskip`/`nHeight`/`phashBlock` are written only in `AddToBlockIndex` before the pointer is published through `m_history_cap_mtx`. All other off-lock work (producer thread, release-admission worker, SubmitBlock prescreen, aggregate verification) carries hashes or value copies and re-resolves them under the lock. No chain vector is read off-lock. No issue; the invariant is proposed as a list addition.
- C (No re-entrant mutation from callbacks): **re-entry into activation: argument closes. "Never mutates state": gap.** No callback fired under the chain lock reaches `ActivateBestChain`, `UpdateForReorg` or a commit-sink mutation. Signal-sink events are enqueued to a `SerialTaskRunner`; the fatal handler only latches and requests shutdown; the commit-sink hooks are part of the mutation itself. However, the coverage-gate callback, invoked from `ConnectTip` and `FindMostWorkCandidate`, mutates coverage state (`m_agg_active`, the verified set, store erasure) against the intermediate tip. Filed under D: `coverage-gate-mid-reorg-adoption-clobbers-active-aggregate-after-failed-reorg` (Low).
- D (No observation of intermediate state): **the argument closes for the engine and for every external reader.** `cs_main` is held across the whole `ActivateBestChain` call (no reverse lock anywhere), every engine reader asserts or takes `cs_main`, and per-block apply/compare/checkpoint happens inside `OnConnect`. **Gap for an in-lock reader:** the coverage gate reads `ActiveTip()` mid-reorg and adopts cursors against it, so a failed reorg that returns to the original tip leaves `m_agg_active` changed. Filed `coverage-gate-mid-reorg-adoption-clobbers-active-aggregate-after-failed-reorg` (Low). The fault-path windows (engine ahead of the tip before halt) are existing issues, cited below.

Items deferred:
- none

Items skipped:
- none

**Sub-leaves identified**:
- Inside A: `History receipts keyed to the archive's actual tip` — `RunDriveLocked` captures the tip id before mutating and publishes it only on success; a failed or cancelled drive drops `m_ready` and sets `m_degraded`; every serve path is `ServeProofAtTip`/`RootAtCount` checking the last leaf against the requested hash. **Holds.**
- Inside A: `Producer outputs keyed by block hash` — `Assemble` captures `anchor` once, reads every input by hash or ancestry, and re-checks `anchor_after`. `Commit` stores under the header hash parsed from `block_wire`, and advances the replica only if still active. Top-aggregate adoption in `ProduceBundleUpTo` derives inputs from `idx` by hash and lets `NoteAggregateAdopted` classify the branch under the lock. **Holds.** The tip-keyed memo in `Cov()` can be stale after an A→B→A reorg during the walk, but it only schedules folds (see notes).
- Inside A: `Release admission re-check under the lock` — phase C re-reads the tip, registration words, anchor, nullifiers, reserve and fee under `with_tip_lock`, and records `admission_tip_hash = cur_tip_hash`. **Holds** for pool entries. **Gap (out of scope):** the tip-reject cache insert happens after the lock is released and can land after `OnTipChanged()` cleared it.
- Inside A: `Follower is not a background worker` — driven only from `DriveFrontier` under `cs_main`, so no publish race exists. Labelling by height is the existing membership issue.
- Inside B: `Block-index node immutability for off-lock ancestry walks` — append-only map; skip/parent/height/hash written once before publication; no bitfields share memory with mutable fields. **Holds.**
- Inside B: `Off-lock work carries hashes, not pointers` — producer (`ActiveBlockId`/`*ByHash` each take `cs_main`), `VerifyStoreAggImpl` (re-lookup of `A` under the second lock), SubmitBlock prescreen (height captured by value). **Holds.**
- Inside C: `Signal-sink callbacks only enqueue` — `OnBlockConnected`/`OnBlockDisconnected` read the body and enqueue; `OnUpdatedBlockTip` also writes the shim `m_best_header` mirror synchronously. **Holds** (the mirror write is not activation or derived-state mutation).
- Inside C: `Predicate callbacks are side-effect-free` (coverage gate, anchor checkpoint gate, admission verifier). **Gap** for the coverage gate (issue filed). Anchor gate and admission verifier are pure functions of ancestry and bodies.
- Inside D: `In-lock readers during activation see only the final tip` — **Gap** (same issue).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; TARGET.md; property paragraph, scope, out-of-scope and the commit-path subtree.
- Failure modes: "Commit-path serialization or snapshot consistency broken" (all six children); the shell "asynchronous validation signals" and "raw pointers to live components" entries; the fold-producer "inputs or results bound to the wrong block" entries.
- Spec statements: CSM O1/O2/O3 (`::cs_main` single lock, mempool oracle, single-threaded lifecycle), SubmitBlock holds `cs_main` across the connect, PROOF-HANDLING-SPEC `#ph-cursor-monotonicity`, `#ph-single-retained-aggregate`, branch-currency, FOLD-PRODUCER `#fp-i1-store-derived-cursor`, the history-service invariants.
- Prior runs: `scratch-trailing-exclusive-store-single-acquisition.md`, `finality-floor-isolation-serialization-light-client.md`. Existing issues on membership proofs, trailing-replica revert, coverage restart and store-scan reconsider, db-write-fail, fatal latch.
- Code: `node/history_worker.hpp`, `node/history_service.hpp`, `node/history_accumulator.hpp`; `node_context.cpp` (history glue 4735-4783, producer thread 4686-4960, `CommitAggregate`, `NoteAggregateAdopted`, `AggproofVerdict`, `VerifyStoreAggImpl`, `UpdateForReorg`, `SubmitBlock` 2790-2990, mempool oracle, hook wiring 484-505, gate wiring 553-561, by-hash producer getters 3368-3560, `VerifyBlockRootsForAdmission`); `node/node_producer_env.hpp`, `node/producer_trailing.hpp`, `node/node_confirmed_chain.hpp`, `consensus/fold/producer_driver.cpp`; `mempool/release_admission.cpp`; `chainstate/chainstate_manager.cpp` (`ActivateBestChain`, `TrySwitchToNewTip`, `ConnectTip`, `DisconnectTip`, `DispatchNotifications`, `FindMostWorkCandidate`, `TryAddBlockIndexCandidate`); `chainstate/block_manager.cpp`, `chainstate/chain.h`, `chainstate/chain_persistence_graft.cpp`; `chainstate/chain_signal_sink.hpp`, `node/peer_stack.cpp`, `bitcoin_shell/validationinterface.cpp`, `p2p/shim/validation_shim.cpp`; `chainstate/block_commit.cpp` (Connect/Disconnect), `coin_state_commit_sink_graft.cpp` result mapping; `chainstate/kernel_notifications.*`; RPC lock sites in `rpc/node_rpc.cpp`.

## Argument summary

### A — Background results bound to their tip

Claim (strongest reading): each worker that computes off the commit path publishes its result only under the identity of the block it computed against, and no consumer treats the result as describing a different block. Where a result is applied to tip-relative state, the tip is re-checked under the lock at publish.

1. **History worker.**
   - `NotifyHistory` (node_context.cpp:4752-4760) stores a `CBlockIndex*` target under `m_history_cap_mtx` while holding `cs_main`.
   - `DriveHistoryOnce` (4762-4776) builds `CBlockIndexAncestry` from that one pointer.
   - `HistoryService::RunDriveLocked` (history_service.hpp:210-248) captures `IdAt(count-1)` **before** mutating, and assigns `m_tip_id` only when the drive succeeds.
   - A failed `OnConnect`/`OnReorg` sets `m_ready = false` before the destructive step (history_accumulator.hpp:93, 123), so `RunDriveLocked` sets `m_degraded` and serving is refused.
   - The live tip is not re-checked at publish, and does not need to be: a superseded tip's archive is published under that tip's id.
   - Every consumer asks by hash: `ServeProofAtTip` and `RootAtCount` compare `LeafAt(count-1)` with `hist_leaf(want_tip_id)` (history_service.hpp:117-162). Callers are `gethistoryproof` (node_rpc.cpp:3392, node_context.cpp:5312) and `FrontierRootOfAncestry` (node_context.cpp:1152).
   - **Holds.**
2. **Fold producer.**
   - `Assemble` (node_producer_env.hpp:82-155) reads `anchor = ActiveBlockId(H)` once. Every input is then read by hash: `ParentHashOf`, `GetConfirmedStateRootByHash`, `AggStore::Read(parent_hash)`, `GetConfirmedPlacedEffectsByHash`, `GetConfirmedRingWitnessByHash`, `BlockWireByHash`, `GetConfirmedBridgeWitnessByHash`. These derive from bodies and ancestry (`DeriveV9Transition(idx->pprev, ...)`, node_context.cpp:3267-3316), not from the live engine.
   - `anchor_after` is re-checked (140), and `AssembleWitnessBundle` returns `BundleStale` unless the replica root equals the anchor's parent root.
   - `Commit` (158-186) stores under `hdr.GetHash()` from `block_wire`, so the aggregate is keyed by the folded block. It advances the replica only if `ActiveBlockId(H) == id`.
   - `NoteProducerCoveredIfActive` re-checks under `cs_main` (5030-5046). `m_producer_cursor_height` is only used for logging and miner pacing.
   - `ProduceBundleUpTo` top-adoption (4900-4925): inputs are derived from `idx` under lock 1, verification runs off-lock on values, and adoption happens under lock 2 through `NoteAggregateAdopted`, which classifies active versus acquiring against the current tip.
   - **Holds.**
3. **Release admission.**
   - Phase B verifies off-lock against `snap_tip_height + 1`. Phase C (release_admission.cpp:783-928) re-reads the tip under `with_tip_lock`. A stale tip with `rc > 0` is not cached or penalised (794-799). With `rc == 0`, every tip-dependent fact is re-checked against the current tip: ramp, registration, reg words, anchor (with one re-verify), nullifiers, fee floor, reserve.
   - The pool entry records `admission_tip_hash = cur_tip_hash`.
   - The release pool is mempool, not chain-derived state, and blocks re-verify releases at connect.
   - **Holds** for derived and served state. The tip-reject cache race is in out-of-scope observations.
4. **Frontier follower.** It is not a background worker: `DriveFrontier` asserts `cs_main` (4778-4786), and its `ChainReads` assert `cs_main`. Results are produced inside the commit lock's critical section, after activation. **Holds** (labelling gap = existing membership issue).
5. **Failure modes checked.** "Background workers act on a tip snapshot after the tip moved and publish results keyed to the old tip as if current": none does. "In-flight fold result committed against the wrong block after a reorg": keyed by the header hash. "Block identity read twice across a reorg": `anchor_after`.

### B — Stable references in off-lock work

Claim: off-lock work never dereferences state the commit path may mutate concurrently (block-index fields, `CChain::vChain`, engine), or it holds an immutable snapshot.

1. **History worker holds a raw `CBlockIndex*`** and calls `GetAncestor`/`GetBlockHash` off `cs_main` (node_context.cpp:4735-4750). Why this is safe:
   - (a) `BlockManager::m_block_index` is a `std::map<uint256, CBlockIndex>` (block_manager.hpp:40) with no erase or clear anywhere in the tree, so node addresses are stable. `RebuildBlockTreeFromSubstrate` runs only at startup, before any `NotifyHistory`.
   - (b) `phashBlock`, `pprev`, `nHeight` and `pskip` are assigned only in `AddToBlockIndex` (block_manager.cpp:42-55). That happens under `cs_main` and before the pointer is reachable. No other assignment exists (grep over chainstate/node/rpc/p2p).
   - (c) Publication goes through `m_history_cap_mtx` (release in `NotifyHistory`, acquire in `DriveHistoryOnce`), which gives happens-before for those writes and for every ancestor's.
   - (d) Mutable fields (`nStatus`, `nFile`, `nChainTx`) are separate non-bitfield members (chain.h:62-105), so concurrent writes to them do not race with the reads.
   - (e) Lifetime: `~NodeContext` stops the worker before members are destroyed (node_context.cpp:391-397).
   - The wording "rather than block-index pointers" is violated literally, but the pointer graph it walks is immutable. **Holds**, by an invariant that is commented nowhere except the history-service header's "immutable ancestry".
2. **Producer thread** uses only hash or height lookups that each take `cs_main` (`ActiveBlockId` 3792-3802, `*ByHash` getters, `NodeConfirmedChain`, `NodeDurableBlocks`), and holds only `uint256` values across acquisitions. **Holds.**
3. **`VerifyStoreAggImpl`** (4507-4600) carries `AggVerifyInputs` (values) off-lock, re-looks up `A` by hash under the second lock, and checks `bytes_still_match`. **Holds.**
4. **SubmitBlock prescreen** (2803-2878): the `parent` pointer is used only inside the first lock; `height` is copied out by value; the second lock re-looks up `parent`. **Holds.**
5. **Async validation signals** pass `const CBlockIndex*` to the scheduler thread. The node is immortal by (a), and `PeerManager` handlers read only immutable fields or take `cs_main`. **Holds** (relay-only consumers).
6. **No `CChain` access off-lock**: every `ActiveChain()[h]` is under `cs_main` (`ActiveBlockId`, `GetConfirmedStateRoot`, `NoteProducerCoveredIfActive`, follower reads).

### C — No re-entrant mutation from callbacks

Claim: every callback the commit path invokes while holding `cs_main` (connect, disconnect, notification) only enqueues work. None re-enters `ActivateBestChain` or mutates derived state.

1. **Signal sink** (chain_signal_sink.hpp; peer_stack.cpp:103-118).
   - Events are queued in `pending_events` and dispatched once, after the activation loop (chainstate_manager.cpp:455-462), so the tip is already final.
   - `BlockConnected`/`BlockDisconnected`/`UpdatedBlockTip` go through `ENQUEUE_AND_LOG_EVENT` to a `SerialTaskRunner` (validationinterface.cpp:179-255; peer_stack.cpp:85).
   - `OnUpdatedBlockTip` synchronously sets the shim `chainman.m_best_header` mirror (a cached copy; the staleness issue already exists).
   - The only registered subscriber is `PeerManager` (peer_stack.cpp:265). Its handlers relay; they do not activate.
   - `BlockChecked` (synchronous) fires from the shim after `SubmitBlock` returns, outside the commit path.
   - **Holds.**
2. **Activation entry points are never nested.** The `ActivateBestChain` call sites are:
   - SubmitBlock;
   - the shim activator (`NodeContext::ActivateBestChain`, called from net threads);
   - invalidate/reconsider;
   - startup;
   - aggregate adoption (`VerifyStoreAggImpl` 4563, 4603; `RetryWithheldCoverageIfArmed` 4719; `ProduceBundleUpTo` 4942).
   None is reachable from a callback: the gate calls `VerifyAggregateForAncestor` (pure, 4384-4400), not `VerifyStoreAggImpl`. `ChainstateManager::ProcessNewBlockHeader` (which activates without `UpdateForReorg`) has no caller.
3. **Commit-sink hooks** (`RebuildBridgeTo`, `BridgeMatchesCommittedRoot`, `ReconstructConnectPayload`, `VerifyPendingPayload`, `VerifyBlockRootsForAdmission`; wiring 486-500) are part of the mutation itself and contain no calls to activation, `UpdateForReorg`, the follower, producer or history drives, or the mempool.
4. **Fatal handler** → `EmitFatalError` → `LatchFatalError` + `RequestShutdown` (a signal flag). **Holds.**
5. **Predicate callbacks.**
   - The anchor checkpoint gate (760-767) is a pure function of ancestry.
   - **The coverage gate (553-561) is not pure.** `AggproofVerdict(…, erase_bad=true)` inserts into `m_agg_verified_ancestors`, calls `NoteAggregateAdopted` (moving `m_agg_active`/`m_agg_acquiring` and refreshing episode counters), calls `EraseProvablyBadAggregateAt` (deleting a store file), and arms a retry (enqueue).
   - It does not re-enter activation. Verified-set insertion and erasure of a provably bad aggregate are tip-independent facts. The cursor adoption is tip-relative and uses the intermediate tip; see D.
   - The gate is also called from `CheckBlockIndex` (line 291; default on regtest only), so an invariant checker has adoption and erasure side effects. That is a fragility note.

### D — No observation of intermediate state

Claim: no reader acts on or serves coin, bridge, history, coverage or index state while the commit path is between apply and checkpoint, mid-revert, or partway through a multi-block reorg.

1. **One lock across the whole activation.** `ActivateBestChain` is `EXCLUSIVE_LOCKS_REQUIRED(::cs_main)` (chainstate_manager.hpp:100-101). Every caller takes `LOCK(::cs_main)` and holds it through `UpdateForReorg`. There is no `REVERSE_LOCK`/unlock anywhere in chainstate, node, rpc, mempool or the p2p shim (grep). Spec CSM O1 and O3, and "SubmitBlock … holds `::cs_main` across the whole connect".
2. **Per-block atomicity.** `BlockCommit::Connect` runs apply → root compare → journal/pending → `Checkpoint` → `CommitConnect` inside `OnConnect` (block_commit.cpp:242-280). Disconnect runs revert → compare → checkpoint → tip (306-330). So when `ConnectTip`/`DisconnectTip` return, the engine is checkpointed.
3. **Every engine reader holds `cs_main`.**
   - Mempool oracle (`EXCLUSIVE_LOCKS_REQUIRED`; `Mempool` asserts `cs_main` at every entry; the P2P mempool binding asserts it).
   - `CoinIsLive`, `EnginePersistedRoot`, template placement and `ProjectPlacedStateRoot` (apply then revert inside one critical section).
   - RPC handlers take `cs_main` or call locked NodeContext methods.
   - Bridge projections run on scratch copies inside locked template paths (`GenerateBlock` 2177, `GetBlockTemplate` 2456, `AssembleTemplateBlockBytesWithReleases` 2540, `ConnectAssembledBlock`).
4. **Separately locked replicas.**
   - The history service never sees intermediate chain state: it is driven post-activation from one immutable ancestry.
   - The follower is driven post-activation. `DriveFrontier` uses two `m_mtx` acquisitions (`OnReorg`, then `OnConnect`), so a membership reader can see the follower at the fork height. That is a consistent ancestor state, not an intermediate engine state; its labelling is the existing issue.
   - The producer replica is private to the producer thread.
5. **Gap — in-lock reader during activation.**
   - The coverage gate is invoked from `ConnectTip` (773) and `FindMostWorkCandidate` (1302) mid-reorg. `AggproofVerdict`/`NoteAggregateAdopted` read `ActiveTip()`, which at that point is the fork or a prefix of the new branch, and replace `m_agg_active` whenever the old pointer is off that intermediate branch (4096-4097).
   - If the reorg then fails (`INVALID_RETRY`, `COVERAGE_STALLED_RETRY` or `RECONSTRUCT_RETRY`), the loop returns to the old tip (old tip re-added at 653; old blocks bypass the gate via `m_coverage_latched`). The final tip equals the entry tip, so no `UpdatedBlockTip` fires and `UpdateForReorg` does not run (457; 2969).
   - `m_agg_active` is left lower or off-branch, contradicting `#ph-cursor-monotonicity`.
   - **Filed** `coverage-gate-mid-reorg-adoption-clobbers-active-aggregate-after-failed-reorg` (Low).
   - Test that would confirm: regtest `-aggproof=1`, a descendant `m_agg_active` above the tip, a ≥3-block heavier side branch with an invalid third block, then assert that `m_agg_active` is unchanged after `SubmitBlock`.
6. **Fault paths** (engine left ahead of or behind the tip before halt, readers served before the fatal latch takes effect) are existing issues: `db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt`, `fatal-latch-not-consulted-by-anchor-spv-rpc-durable-writes`, `exception-escaping-connect-disconnect-swallowed-without-fatal-latch`. On `COINSTATE_ERR` and `DB_WRITE_FAIL`, the sink calls `RecoverCoinState` (coin_state_commit_sink_graft.cpp:378-389). I did not re-argue those.

## Issues filed
- `audits/state-consistency/issues/plausible/coverage-gate-mid-reorg-adoption-clobbers-active-aggregate-after-failed-reorg.md` (Low)

Existing issues cited (not re-filed):
- `membership-proof-and-blockhash-read-under-separate-locks-mix-branches`
- `trailing-replica-revert-not-checked-against-parent-header-root`
- `adopted-aggregate-above-tip-or-on-side-branch-loses-coverage-on-restart`
- `store-scan-coverage-without-cursor-advance-not-reconsidered`
- `db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt`
- `fatal-latch-not-consulted-by-anchor-spv-rpc-durable-writes`
- `shim-best-header-stale-after-invalidate-reconsider`

## Unanchored findings
- None.

## Out-of-scope observations
- **Release-admission tip-reject cache race** (release_admission.cpp:954-961 vs `OnTipChanged` 167-170). The phase-C verdict is computed under `cs_main` at tip T, but inserted into `m_tip_reject` after the lock is released. If `UpdateForReorg` calls `OnTipChanged()` in between, the T-verdict survives into T+1. `SubmitFromP2p` and `IsKnownRejectedOrPending` then refuse or ignore the batch until the next tip change. This affects mempool and relay liveness (node-liveness), not derived state.
- **Release admission with `rc == 0` on a stale tip** inserts a batch whose proof was verified at `snap_tip_height + 1` under the current tip's height (proof not re-run unless the anchor changed). This is mempool-only; connect re-verifies at the block height.
- **Lock-order note.** `UpdateForReorg` (holding `cs_main`) → `SubmitFromReorg` → `RunPhaseA` → `with_tip_lock` (recursive `cs_main`) → `m_mu`, whereas the worker takes `with_tip_lock` without `m_mu`. I saw no inversion, but did not exhaustively check lines 480-600.

## Notes (out-of-batch, for related leaves)
- `NodeProducerEnv::Cov()` (node_producer_env.hpp:55-77) memoizes coverage keyed by the tip hash read **before** a multi-acquisition walk. After an A→B→A reorg during the walk, the memo can hold a height reached partly on B under tip key A. Effect: the driver skips heights it believes are covered, then `Assemble` finds `prev_agg` empty and yields. Production resumes at the next tip change. Scheduling only; the gate does not consume it. Not filed.
- `ProduceBundleUpTo` top-adoption (4906-4925) inserts `idx` into `m_agg_verified_ancestors` after an off-lock verify **without** the `bytes_still_match` re-check its sibling `VerifyStoreAggImpl` performs (4547-4556). It is safe today only because no writer overwrites an existing aggregate file and verification is deterministic for the same bytes and inputs. It is fragile (compare siblings) and also related to the existing `producer-commit-stores-unverified-aggregate-counted-as-coverage`.
- The parent's sibling leaf "Coherence across separate mutexes" (unlabelled here) touches `DriveFrontier`'s two-acquisition `OnReorg`/`OnConnect` window. I believe it is harmless (fork-height state), but a dispatch should confirm it alongside the existing revert-not-root-checked issue.

## Items to add to enumeration lists
- **To `security-properties.md`**:
  - Under C/D: "Activation-time predicates are pure — gate callbacks evaluated during connect or candidate selection (coverage gate, checkpoint gate, admission verifier) compute a verdict without adopting cursors, erasing stores or changing other derived state; any adoption they imply is applied after activation against the final tip."
  - Under B: "Block-index nodes are immortal and their ancestry fields immutable — the block index never erases or relinks an entry after insertion, which off-lock ancestry walks (history worker, async signals) rely on."
  - Under the coverage subtree: "A failed reorg that returns to the entry tip leaves coverage state exactly as before (no-op reorg is a no-op)."
- **To `failure-modes.md`**:
  - "Activation-time callback adopts or mutates tip-relative state against an intermediate tip: a gate or predicate invoked mid-reorg moves a cursor or pointer using `ActiveTip()`, and a reorg that fails back to the entry tip triggers no re-derivation because the tip did not change."
  - "Post-activation hook skipped when the tip returns to its start: re-derivation (`UpdateForReorg`) is guarded by `new_tip != old_tip`, so side effects of disconnects and connects inside a failed reorg are never reconciled."
  - "Verdict computed under the lock, published to a cache after the lock is released: an invalidate-on-tip-change clear can run in between, so a stale tip-relative verdict survives (release-admission tip-reject cache)."
  - "Sibling re-adoption paths differ: one re-checks that stored bytes are unchanged before marking them verified, the other does not."
- **To `code-locations.md`**:
  - `node/src/node/node_context.cpp` `NotifyHistory`/`DriveHistoryOnce`/`CBlockIndexAncestry` lines 4735-4776: off-lock raw-pointer ancestry.
  - `node/src/node/node_context.cpp` `ProduceBundleUpTo` lines 4885-4960: off-lock verify then adopt without a byte re-check.
  - `node/src/chainstate/chainstate_manager.cpp` `FindMostWorkCandidate` line 1302 and `CheckBlockIndex` line 291: side-effecting coverage-gate invocations.
  - `node/src/mempool/release_admission.cpp` `ProcessJob` lines 730-972 and `OnTipChanged` lines 167-170: tip re-check and cache-publish ordering.
  - `node/src/chainstate/block_manager.cpp` `AddToBlockIndex` lines 33-57: sole writer of `pprev`/`pskip`/`phashBlock`.
- **To `spec-statements.md`**: none new (`#ph-cursor-monotonicity` and CSM O1/O3 already present).

## Missing from targets
- None.

## Ambiguities / uncertainties
- A's wording ("re-check tip identity before publishing") could be read as requiring a live-tip re-check by the history worker. I judged it by the stronger safety property: results are keyed to their computed-against tip and consumers ask by hash. The history worker does not re-check the live tip, by design.
- The filed issue's impact depends on how quickly a fresh aggregate for the old branch arrives. With producers active it heals within about a block, so I kept it at Low. A validator might downgrade it to Info.
- I did not trace whether the P2P aggregate-pull logic re-requests an aggregate the node already holds. That decides whether `A_X` itself is re-offered, or only a newer aggregate.
