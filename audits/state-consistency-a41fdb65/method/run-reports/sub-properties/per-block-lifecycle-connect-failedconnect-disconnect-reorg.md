# Sub-property Audit Run: per-block lifecycle (connect, failed connect, disconnect, reorg)

**Batch**: `security-properties.md` top-level nodes "Per-block transition exactness", "Atomicity of a failed or rejected connect", "Disconnect exactly inverts connect", "Reorganization correctness" (each argued with its subtree)

**Items audited** (aviation-style readback):
- A (Per-block transition exactness): argument closes for the coin state, bridge, ring and history. Every header-committed store (stateRoot, bridgeRoot, ringRoot, executionRoot, payloadRoot, baseFee) is compared against the header, which is anchored by PoW over all 292 bytes, before any durable write. Off-root state is either consensus-irrelevant (coin allocator) or bound by other means (IMT `H` = leaf count on decode; reg words bound by the `RegParamsChainId` hash into the registry root). Cached state is guarded by generation counters, which I argued sound. Two children are only partly covered (Header MMR / cumulative work across implementations; fold-side work decoder); see Deferred.
- B (Atomicity of a failed or rejected connect): the argument closes for every *returned* failure: the bridge is unwound by an RAII guard, the coin state rolls back internally on a reject or is reopened from its checkpoint on a fault, and every fault becomes ENGINE_POISONED → FATAL halt. Gap: *exceptional* exits (allocation failure) can leave coin, bridge, RAM-index or tip state partly unwound. The p2p loop then swallows the exception without a fatal latch → issue `exception-escaping-connect-disconnect-swallowed-without-fatal-latch` (Low).
- C (Disconnect exactly inverts connect): argument closes. Coin-state revert comes from a hash-keyed, never-pruned, synced journal, with a preflight that regenerates the allocator journal and a root check against parent.stateRoot before the checkpoint and tip move. The bridge restores from a hash-keyed snapshot or rebuilds from the chain, checked against parent.bridgeRoot. The ring is stateless. History is rewound by the header-ancestry drive. The same exception gap applies to `OnDisconnect` (`RestoreTo` and the verifier sit outside `try`) and is covered by the same issue.
- D (Reorganization correctness): argument closes for the returned-status paths. The tip moves one committed step at a time. The fork point comes from `LastCommonAncestor`. The floor check and old-tip re-admission are correct, and INVALID/BODY_MISMATCH/UNCOVERED retries leave a consistent committed tip. `UpdateForReorg` runs on every production activation wrapper after the tip moves. Gap: an exception mid-reorg skips `UpdateForReorg` for steps already committed, and the skip is permanent → same issue.

**Items deferred**:
- (inside A, child) "Header MMR and cumulative work" and its grandchild "Work defined only over spec-valid targets": I checked only the C++ side (`chain.cpp:GetBlockProof`, `pow.cpp`, `validation.cpp` reject negative, overflow or zero compact targets). I did not read the Rust fold decoder (`target_from_nbits`/`work_from_target`/`add_work`). Suggest a narrow re-dispatch on the C++/Rust compact-target and work-decoder parity only. A as a whole is reported audited because its coin, bridge, ring and history legs and root-comparison legs close. This child is not argued.
- (inside A, child) "Bridge registry, nullifier set and reserves" with regard to the *ledger value gate* (`specie_ledger_check_block_view`) seeing same-block registrations: the gate receives only the pre-block registry. I did not read the vendored C ABI implementation to confirm how it recognizes same-block registrations. Suggest a re-dispatch scoped to `ledger_abi.cpp` and the vendored `validate_block` against `ApplyBlock` ordering.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside B: `Exception-safety of the commit path`. Every exception class (not just returned statuses) raised after any store mutation in connect or disconnect is unwound to the parent (or still-committed) state and then latched fatal. Outcome: gap, filed.
- Inside D: `Off-root reorg effects run under exceptional exit`. `UpdateForReorg` (and the dropped `pending_events`) must run whenever the committed tip moved, even if activation exits by exception. Outcome: gap, filed (same issue).
- Inside A: `Coin-state allocator is consensus-irrelevant`. Allocator state (h, free, holes, pending) affects only producer placement (`PeekCreates`/`AssignPlacement`) and internal ENSURE aborts, never block validity (spec companion: "`S` carries no consensus allocator state"; P1-P9 are checked against tree occupancy). Outcome: holds. Allocator drift can only cause a fail-closed abort or an invalid self-mined block, never a silent consensus divergence.
- Inside C: `Bridge snapshot keyed by child hash stores the parent state`. `SnapshotFor(bh)` runs before `Connect` while the live bridge equals the parent state. That invariant is *not* checked at snapshot time; it is enforced at the next connect (BRIDGE_MISMATCH → `OurBridgeProvenSoundBeforeCondemn` → halt) and at restore (the parent bridgeRoot check). Outcome: holds by later detection.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; `security-properties.md` (full).
- Specs: `node/specs/DURABLE-WRITE-ORDERING.md`, `REORG-EFFECTS.md`, `RESTART-RECOVERY.md`; CSM-STATE-MACHINE.md disconnect/invalidate paragraphs; spec-statements entries `#no-payload-reconstruction-from-body`, `#no-invariant-r1`, `#no-reorg-choreography`, `#no-fatal-error-halt`, `#ds-placement-p2-p3`, `#ds-placement-p8-reorg`, the companion text on allocator state (spec-statements line ~1231), `def:bridgeroot` and the exact-inversion rule (line ~1009).
- Code read in full: `ledger/i_coin_state.hpp`, `ledger/coin_state.{hpp,cpp}`, `consensus/indexed_engine_inc.hpp`, the `LedgerAllocator` part of `consensus/indexed_ledger.hpp`, `LdbBackend` poison/overlay in `consensus/state_engine.hpp`, `chainstate/block_commit.{hpp,cpp}`, `chainstate/coin_state_commit_sink_graft.{hpp,cpp}`, `chainstate/bridge_state.{hpp,cpp}`, registry/nullifier journal code in `consensus/registry_tree.hpp` and `nullifier_tree.hpp`, `chainstate/coinbase_ring.hpp`, `chainstate/block_transition.hpp`, `chainstate/state_recovery.cpp`, `chainstate_manager.cpp` (ActivateBestChain, ValidateReorg, DisconnectToFork, ConnectFromFork, InvalidBlockFound, TrySwitchToNewTip, ConnectTip, DisconnectTip, InvalidateBlock, ReconsiderBlock), `node/history_accumulator.hpp`, `history_service.hpp`, `history_worker.hpp`. From `node/node_context.cpp`: Startup wiring, RebuildBridgeTo, BridgeMatchesCommittedRoot, DeriveCheckedEffects, VerifyBlockRootsForAdmission, Reconstruct/VerifyPendingPayload, ComputeRingTransition, DeriveV9Transition, GetBlockBody, IndexConfirmedBlock, UpdateForReorg (head) and every `ActivateBestChain` call site. Also `body_store.cpp:WriteBody` and `net_processing.cpp:ProcessMessages`.
- Failure modes used as a checklist: the whole "Per-block transition divergence", "Coin state tree and allocator divergence", "Coinbase maturity ring divergence", "Bridge registry ... diverge", "History ... diverge", "Failed or rejected connect leaves partial state", "Disconnect does not exactly invert connect", "Reorganization choreography breaks state consistency" and "Deep-reorg or restart rebuild is not faithful" sections.

## Argument summary

### A. Per-block transition exactness

Claim (strongest reading): for every connected block B with parent P, against a miner, a peer or the environment: post-connect coin tree, allocator, maps, ring, bridge registry/nullifier/reserves/reg words/i_next and history equal replay(P-state, B), and every header-committed value equals the header field.

1. **Inputs are bound to the header and parent.** `CoinStateCommitSink::OnConnect` gets the body and effects only through `GetPayload`. Pending entries are re-derived by `VerifyPendingPayload`, and cache misses by `ReconstructConnectPayload`; both go through `NodeContext::DeriveCheckedEffects`. That function checks the following against `index` (the PoW-committed header; `block.hpp`: every field is inside the PoW preimage):
   - `ComputePayloadRoot(bb) == index.payloadRoot`;
   - ring and exec roots via `DeriveV9Transition(index.pprev, index.nHeight, ...)`, so the ancestry is the block's own parent chain, not the active tip;
   - `ringRoot == index.ringRoot` and `executionRoot == index.executionRoot`;
   - `index.baseFee == RequiredBaseFee(index.pprev)`.

   An unavailable payload maps to BODY_MISMATCH (park), never to an empty block (`GetPayload` sets `effects=4 zero bytes` only with outcome ≠ Ok, and `OnConnect` returns before `Connect`). This satisfies `#no-payload-reconstruction-from-body` and `#no-invariant-r1`.
2. **Coin state.** `OnConnect` first checks `m_state.Root() == index.pprev->stateRoot`, which anchors the live state to the parent header. `BlockCommit::Connect` builds `PlacedBlock` from `BuildBlockOps(matured_cb, bb, height)`. That op list also feeds `ComputeExecutionRoot`, which folds `op.index` (the slot) and was already matched to the header, so the slots and order are header-bound. `IncIndexedState::apply_block_placed` enforces P2/P3:
   - `spend_at_placed`: index < CAP, not consumed, not created, and the commitment's index list contains i;
   - `create_at_placed`: nonzero canonical commitment, not consumed, key not present;
   - then `finish_block` promotes pending frees, so slots freed in B are reusable only from B+1.

   `RootEq(computed, expected_state_root32)` runs before `WriteJournal`, `WritePendingConnect` and `Checkpoint` (`block_commit.cpp:242-266`).
3. **Allocator (off-root).** Every allocator primitive is journaled (`alloc_apply` → `AllocJournal`) and staged to the same LevelDB batch (`stage_alloc`). `H` is written at commit. The allocator is not consensus state: P1-P9 are checked against tree occupancy, and the companion says "`S` carries no consensus allocator state". A drifted allocator can only make `place_at`/`defer_free` SPECIE_ENSURE abort (fail-closed; `SPECIE_ENSURE` is `abort()`) or give the producer a bad slot through `PeekCreates`. Its exactness is verified on revert by `validate_placed_undo` (journal regeneration equality) and on recovery roll-forward by `PlacedJournalEq`/`AllocJournalEq`. Cheap and deep `CheckConsistency` cover startup.
4. **Ring.** It is stateless (`coinbase_ring.hpp` header comment) and re-derived by `ComputeRingTransition` from `parent` ancestry bodies. The matured set (body at h-N) is bound by `executionRoot`, because matured inserts are ops with commitments, and by `stateRoot`. The h-N+1..h window is bound by `ringRoot`. `bb.matured_slots.size() == n_matured` is checked in `Connect`. Genesis and early heights give an empty popped list (the loop stops at the null pprev, and genesis has an empty body).
5. **Bridge.** `ApplyBlock` runs registrations and locks in tx order, then releases over the running trees (`apply_releases` after locks). `BridgeRoot(bd)` is compared to `index.bridgeRoot` before the coin-state apply (`block_commit.cpp:193-196`). `bd` comes from the body itself (`BridgeOpDigestFromBody`). Off-root pieces:
   - `H` (i_next): journaled (revert sets `H = new_index`), and `Decode` enforces `leaves.size()==H` with contiguous indices.
   - Reg words: `m_reg_words[cid] = t.reg_params` where `cid = RegParamsChainId(params)` hashes all five words and the config, so the words are bound to the registry leaf's `chain_id`, which the registry root commits. `Decode` re-checks the derivation and `LoadBound` checks completeness.
   - Nullifier key index: rebuilt in `Decode`/`RevertTo` and incrementally on success.
6. **History.** It is not header-committed. It is driven from a captured header ancestry (`HistoryService::Drive`). `ExtendsCompletedLocked` checks only leaf C-1, but block ids hash `hashPrevBlock` (PoW-committed), so a matching last leaf implies a matching prefix. `OnConnect`/`OnReorg` drop `m_ready` before mutating and restore it only after the persist succeeds. Serving requires `m_ready` (`BuildReceipt`, `AuthenticatedRootAt`), and `Recover` rebuilds from headers. Archive RAM/store coherence holds through the `m_ready` gate.
7. **Caches.** `BridgeState` generation counters: every mutation path (`RegisterChain`, `CreditReserve`, a successful `apply_releases`, `RevertTo` with a change, `Decode`, `Reset`) bumps `m_state_gen` from a monotone counter. `RestoreTo` reassigns a snapshot's own older gen only to the identical decoded state, so gen → state stays a function and the same-generation shortcut is sound. The root caches are reset with the gen. The single exception is the mid-`Decode` throw (issue).

Conclusion: closes, except the deferred cross-implementation work-decoder child.

### B. Atomicity of a failed or rejected connect

Claim: any failure (verdict, local fault, exception) leaves every store, in RAM and on disk, at P.

1. Bridge: `BridgeUnwindGuard` (an RAII destructor) runs `RevertTo(mark)` on every exit, including exceptions, unless `committed` is set. That flag is set only after `CommitConnect` returns (`block_commit.cpp:280`). `ApplyBlock` also reverts internally on error. `RevertTo` restores trees via journals, erases reg words of chains no longer registered, rebuilds the key index and invalidates caches. `OnConnect` removes the pre-connect snapshot on non-OK.
2. Coin state on REJECTED: `apply_block_placed`'s `fail` lambda runs `revert_placed_unchecked` (tree, map and allocator undo, plus staged inverses). Each op checks every precondition before mutating, so a reject leaves no half-op. After that, `OurStateProvenSoundBeforeCondemn` runs and the result is REJECT_INVALID.
3. Coin state on a root mismatch: `RevertPlaced`; if that fails, STATE_MISMATCH_POISONED → `Reopen` → FATAL.
4. Coin state on a fault: a `StorageError` poisons the backend (`LdbBackend::fault/corrupt`). Other `std::exception` and `...` are explicitly poisoned (`coin_state.cpp:524-529`). The sink then runs `RecoverCoinState()` → `Reopen` (a fresh engine from the last durable checkpoint) for COINSTATE_ERR, STATE_MISMATCH_POISONED and DB_WRITE_FAIL, and returns ENGINE_POISONED → `ConnectStatus::FATAL` → `ConnectFromFork` `EmitFatalError` (`LatchFatalError`).
5. Durable residue on failure: only a synced orphan body (`WriteBody` fsyncs, `body_store.cpp:123-131`) and possibly a journal record. Both are harmless: the journal is keyed by (height, hash), and the tip is not moved.
6. RAM index: `make_entry` sets `nFile/nDataPos/HAVE_DATA` before the outcome is known. These are true facts, because the body is already synced, so I count this as benign.
7. **Gap: exceptional exits.** `RevertPlaced` decodes outside its `try`; `OnDisconnect` calls `RestoreTo` and `m_verify_bridge_root` outside `try`; `Decode` is not atomic; `make_entry`'s `EncodeDiskIndex` throw leaves VALID_SCRIPTS; `ConnectTip`'s post-commit `m_coverage_latched.insert` comes before `SetActiveTip`. These exceptions reach `ProcessMessages`, which swallows them with no fatal latch. Filed (Low; allocation failure only).
8. Cross-store unwind order: bridge is applied before coin state, and coin state is mutated last before the durable writes. On any later failure the guard unwinds the bridge, and the coin state is reverted or reopened. No store is left ahead (except in the exception gap).

### C. Disconnect exactly inverts connect

1. Undo binding: `ReadJournal(height, block_hash)` is synced on write and never pruned (`block_db.hpp:8`). The bridge snapshot is keyed by block hash and holds the pre-block state.
2. Coin state: `RevertPlaced` → `validate_placed_undo`. That function checks that the allocator is well-formed, applies `scratch.undo(aj)`, requires pending to be empty, regenerates the journal forward from scratch, and requires the result to equal both the current allocator and the recorded `aj`. Only then does `revert_placed_unchecked` run, and `Disconnect` compares the result to `parent_state_root32` before `Checkpoint` and `CommitTip`.
3. Bridge: `RestoreTo(bh)`, then `BridgeMatchesCommittedRoot(*parent)`. If that fails, or no snapshot exists, `RebuildBridgeTo(parent)`, which checks the root at each bridge-op block and at the target. If that fails, `restore_pre_bridge` and ENGINE_POISONED. Reg words and `H` are exact for the reasons in A.5.
4. Ring is stateless. History is rewound by `Drive` (`FindForkLocked`, then `OnReorg`).
5. The connect-disconnect-connect round trip is exact because the journal, snapshot and index rows are overwritten idempotently. One residue survives a disconnect: `m_coverage_latched` and `BLOCK_VALID_SCRIPTS`. Both are facts about the block itself, so I count them as benign.
6. Failure handling follows CSM-STATE-MACHINE ("DisconnectTip returning failure MUST raise a fatal error"): `DisconnectToFork`, `InvalidateBlock` and the failed-tip rollback all `EmitFatalError`. On DB_WRITE_FAIL after the checkpoint, RAM equals the durable coin checkpoint (the parent), and restart recovery returns REPAIRED_BEHIND. Exception gap as in B.

### D. Reorganization correctness

1. `TrySwitchToNewTip`: fork = `LastCommonAncestor`; `ValidateReorg` refuses a fork below the floor (`fork->nHeight < floor` exactly matches "no disconnect at or below the floor"); the old tip is re-admitted as a candidate before any disconnect; `DisconnectToFork` and `ConnectFromFork` move one committed step at a time.
2. Failure handling:
   - INVALID: `InvalidBlockFound` → retry. The tip stays on a valid prefix of the new branch, and the old tip remains a candidate.
   - BODY_MISMATCH: park → retry.
   - UNCOVERED: stalled → retry.
   - FATAL: halt.

   Every intermediate tip is a committed consistent state.
3. Rebuild fidelity: `RebuildBridgeTo` replays the target's own ancestry (`pprev` walk), with the same fee function (`BurnedFeeAt(idx->baseFee, height)`) and height. Root checks run at bridge-op blocks and at the target, and primed snapshots are keyed by block hash. It omits the verifier and require flags, which only gate; they do not change effects. History rebuilds from headers.
4. Off-root effects: every production activation wrapper (`NodeContext::ActivateBestChain`, `SubmitBlock`, mint, `Invalidate`/`Reconsider`, aggregate adoption, coverage retry, startup) compares the tip before and after and calls `UpdateForReorg`. `ChainstateManager::ProcessNewBlockHeader` activates without it but has no production caller. Moved-and-back tips are a net no-op. **Gap:** an exception skips `UpdateForReorg` and drops `pending_events` (issue).

## Issues filed
- `audits/state-consistency/issues/plausible/exception-escaping-connect-disconnect-swallowed-without-fatal-latch.md`: Low.

## Unanchored findings
- None.

## Out-of-scope observations
- Writing the body before the coin-state apply means every REJECT_INVALID block from a peer leaves a synced orphan body in `blk*.dat`. This is a disk-growth DoS (node-liveness), not divergence.
- `OurStateProvenSoundBeforeCondemn` memoizes success (`m_state_self_checked`) until the next `Reopen`. This is the acknowledged stale-pass window (`#csm-deep-check-memo-stale-window`), belonging to the single-verdict-authority subtree.
- The registry and nullifier undo journals are never trimmed while the process runs (unbounded RAM). This is liveness.

## Items to add to enumeration lists
- **To `security-properties.md`**: under "Atomicity of a failed or rejected connect": `Exception safety of the commit path: every exception raised after any store mutation in OnConnect/OnDisconnect/ConnectTip/DisconnectTip is unwound and latched fatal, never swallowed by a caller loop.` Under "Reorganization correctness / Off-root reorg effects reconciled": `UpdateForReorg runs for every committed tip move, including when activation exits by exception.`
- **To `failure-modes.md`**: `Caller loop swallows exceptions from chain activation (p2p ProcessMessages, RPC server) without latching a fatal error, so a partly unwound store or skipped reorg effect persists for the session.` Also: `Snapshot or blob decode replaces live trees before rebuilding derived indexes and caches, so a throw mid-decode leaves trees, reg words and cached roots from different states.`
- **To `code-locations.md`**: `node/src/p2p/net_processing.cpp::PeerManagerImpl::ProcessMessages` (exception swallow at lines 4269-4282); `node/src/chainstate/disk_index_codec.hpp::EncodeDiskIndex` (allocating encode inside `make_entry`); `node/src/node/node_context.cpp::ComputeRingTransition` and `DeriveCheckedEffects` (the ring/exec/payload/baseFee binding at connect), if not already listed.
- **To `spec-statements.md`**: NODE-ORCHESTRATION §7 "#no-fatal-error-halt" is already present. Add the companion statement "`S` carries no consensus allocator state ... nodes must restore both the bridge tree roots and their `i_next` counters" as the anchor for the off-root-state child of A, if not already linked to it.

## Missing from targets
- None needed for this batch. Rust fold decoders exist in-tree; I did not read them (deferred, not missing).

## Ambiguities / uncertainties
- Severity of the filed issue depends on whether the operator treats allocation failure as realistic in production. The property paragraph says it is in scope, so I filed at Low. Would have asked: is a process-wide `std::set_new_handler` → abort intended (none is installed)?
- I did not confirm by test that no peer-controlled input can make the listed statements throw something other than `bad_alloc`. If one exists, the issue becomes peer-triggerable and should be re-rated.
- Known and pending (operator): the fold VK / verifier-profile mismatch (23/59/62). I did not encounter it on this path.
