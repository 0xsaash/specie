# Sub-property Audit Run: separate-mutex coherence, history receipts, membership/confirmations, active-aggregate serving

**Batch**: security-properties.md — Commit-path serialization and consistent snapshots / Coherence across separate mutexes; Light-client served state matches the active chain / {History receipts against header-rebuilt roots, Membership and confirmation data, Serve only the active aggregate}

**Items audited**:
- A (Coherence across separate mutexes): the argument closes. Every component whose RAM state and store sit under a mutex other than `cs_main` keeps both under that one mutex: HistoryService `m_mtx` with HistoryStore `m_mu` nested inside it, FrontierFollower `m_mtx`, anchor conflicts `m_anchor_conflict_mu`, and the producer trailing state (confined to the producer thread). In each, the RAM copy is never served while it disagrees with its store: history clears `m_ready` before mutating and restores it only after persistence, and the follower holds `m_mtx` across apply, checkpoint and file write. The aggregate store has no mutex of its own, but every write, erase, epoch bump and RAM cursor or memo update happens under `cs_main`. The remaining disagreements are restart-only and already filed (anchor-conflict RAM-first persist; follower revert without checkpoint, which is covered by the trailing-revert issue). No new issue.
- B (History receipts against header-rebuilt roots): the argument closes by construction, not by the named check. The RAM archive is only ever rebuilt or extended from captured `CBlockIndex` ancestry ids, and it is never loaded from the store (`LoadFromNodes` has no production caller). The `expected_root` comparison in `BuildReceipt` compares the archive with itself, so it is vacuous. Authenticity therefore rests on the invariant "every archive prefix is the ancestry of its last leaf", which only `Drive` maintains, plus the optional aggregate check. Filed `history-receipt-root-check-is-self-referential-archive-ancestry-invariant-unchecked` (Info).
- C (Membership and confirmation data): confirmations close. `GetConfirmedTx` requires `ActiveChain().Contains`, `GetBlockHeaderInfo` reports confirmations only when the block is on the active chain (-1 otherwise), and both run under one `cs_main` acquisition in `getrawtransaction`. Membership has two gaps, both already filed: the label is read from the active chain in a separate lock acquisition (`membership-proof-and-blockhash-read-under-separate-locks-mix-branches`), and the follower can serve an unchecked reverted height when the forward apply after a revert is blocked (`trailing-replica-revert-not-checked-against-parent-header-root`). No new variant.
- D (Serve only the active aggregate): the argument closes for branch selection. `ActiveAggregateBytes` (light `/aggregate`), `ActiveAggregate` (P2P GETAGGTIP), `CoverageHeight` and `GetAggproofStatus` all walk back from `ActiveTip()` under `cs_main` and never read `m_agg_active` or the producer pointer. The RAM cursors are used only in `CoverageForBranch`, filtered by `OnSameBranch`. Not verified-only: the served bytes are "highest stored on the active branch", which may be an unverified producer aggregate (already filed as `producer-commit-stores-unverified-aggregate-counted-as-coverage`). No new issue.

**Items deferred**:
- (none)

**Items skipped with reason**:
- (none)

**Sub-leaves identified**:
- Inside A: `History archive RAM/store coherence` (HistoryService `m_mtx` over archive, tip id and store) — closes.
- Inside A: `Membership follower RAM/store coherence` (FrontierFollower `m_mtx` over FrontierState, trailing CoinState and `frontier_height` file) — closes at runtime. On restart, `Reconcile` handles a lagging file through its probe or a rebuild.
- Inside A: `Anchor-conflict RAM/record coherence` (`m_anchor_conflict_mu`) — the mutex discipline closes, but the persist is RAM-first and a failure is only logged. Already filed.
- Inside A: `Aggregate-store files vs cs_main-guarded cursors, marks and memos` — closes. The epoch is bumped before the write, but both happen under `cs_main`, and every memo reader also holds `cs_main`. Off-lock readers see atomic-rename files.
- Inside A: `Producer coverage memo (NodeProducerEnv::Cov) vs gap epoch` — safe, but only by accident. Every `Has` is preceded by an `ActiveBlockId` that takes `cs_main`, and that is what orders it after an `Erase`.
- Inside B: `RAM archive is header-derived, never store-loaded` — closes.
- Inside B: `Archive is the ancestry of its last leaf` — closes for `Drive`. Open for the public `OnConnect`/`OnReorg` bypass entry points (test-only callers today). Filed (Info).
- Inside B: `Receipt independently checked against a header-input-verified aggregate` — closes when an aggregate is stored and a verifier is wired, which includes every `VerifyServedHistoryReceipt` call. Skipped for explicit tips with no stored aggregate (by design, `agg_available=false`).
- Inside C: `Confirmations only for active-chain blocks` — closes.
- Inside C: `Membership label is the proof's own block` — gap (filed earlier).
- Inside C: `Membership served only at a root-checked height` — gap in the blocked-apply-after-revert case (filed earlier). The `FrontierFollower::OnReorg`→`OnConnect` split in `DriveFrontier` opens no unchecked window, because `FrontierFollower::OnReorg` already runs `OnTipAdvanced` under the same `m_mtx` hold.
- Inside D: `Default-path selection from the active tip` — closes.
- Inside D: `Branch-filtered use of RAM cursors` — closes.
- Inside D: `Served active aggregate is the verified agg_active` — does not hold literally (spec `#ph-serving-agg-active-only`). Covered by the existing producer issue; recorded under ambiguities.

**Context loaded**:
- Code:
  - `node/history_service.hpp`, `node/history_accumulator.hpp`, `node/history_archive.hpp` (all).
  - `node/frontier_follower.cpp`, `node/frontier_state.hpp`, `node/node_durable_blocks.hpp`, `node/node_producer_env.hpp` (Cov, Assemble, Commit).
  - `node/node_context.cpp`:
    - `FrontierRootOfAncestry`/`FrontierRootAt` (1137-1202);
    - follower wiring in `Startup` (561-592);
    - anchor-conflict record/clear (1387-1484) and `SubmitBtcHeaders` (1559-1597);
    - `GetAggproofStatus` (1675-1721), `GetBridgeMembership` (1750-1844), `GetBlockHeaderInfo` (1846-1894);
    - tx index, `GetConfirmedTx` and `GetBlockBody` (3075-3190);
    - `NoteAggregateAdopted` through `CommitAggregate` (4088-4663);
    - `CBlockIndexAncestry`, `NotifyHistory`, `DriveHistoryOnce`, `DriveFrontier` (4735-4788) and the producer LCA hand-off (4810-4816);
    - `UpdateForReorg` (5066-5177);
    - the serving helpers 5179-5368;
    - the activation call-site list.
  - `node/node_context.hpp` member and lock declarations.
  - `rpc/node_rpc.cpp`: `getaggregate`, `getaggregatebytes`, `getrawtransaction`, `gethistoryproof`, `getmembershipproof`, `BuildMembershipResponse`, `getfrontierinfo`.
  - `rpc/light_serve.cpp` routes.
  - `node/peer_stack.cpp` signal sink; `chainstate/chainstate_manager.cpp` `DispatchNotifications` and the lock state at dispatch.
  - `consensus/fold/history_receipt_verifier.hpp`; `prover/fold/specie-fold/src/abi.rs` `specie_verify_history_receipt`.
- Failure modes: "Coverage cursors and aggregate storage" (203-221), "Auxiliary or scratch state instances" (253-264), "Commit-path serialization" (265-271), "Light-client served data" (272-277).
- Spec: `#reorg-effect-tx-index`, `#reorg-effect-agg-cursor`, `#reorg-effect-frontier`, `#reorg-effects-test-gap-tx-index`, `#rr-frontier-follower`, `#rr-history-archive`, `#ph-branch-currency`, `#ph-serving-agg-active-only`, `#ph-r2-notfound-semantics`, `#ds-hist-receipt-verification`.
- Prior research: the parent run `finality-floor-isolation-serialization-light-client.md`, `scratch-trailing-exclusive-store-single-acquisition.md`, `selection-shell-bridge-coverage.md`; issues on membership labelling, the tx index, aggregate adoption and coverage, producer commit, and trailing revert.

## Argument summary

### A — Coherence across separate mutexes

Claim (strongest reading): for every component C that has an in-RAM copy R and a durable store S, where R and S are mutated under a lock other than `cs_main`, no other component (including a restarted node) can observe R ≠ S and act on it. In particular, R is never served unless S agrees with it, or S is re-checked before use.

Inventory of locks (node_context.hpp:802-975, frontier_follower.hpp:109, history_store.hpp:102, release_admission.hpp):
- Guarded by `cs_main`: `m_bridge`, `m_agg_active`/`m_agg_acquiring`, `m_agg_verified_ancestors`, mempool, release mempool, staged releases, the SPV chain (every `m_btc_spv` access sits inside `LOCK(cs_main)`: `SubmitBtcHeaders` 1560, `BtcAnchorDepth` etc.), the finality floor, the tx-location index and `m_blockindex` (all callers lock `cs_main`), `m_frontier_root_cache` (`AssertLockHeld`), and the coverage and negative memos (only touched inside `CoverageHeight`/`ActiveAggregate` under `LOCK(cs_main)`).
- Separate mutexes:
  1. **HistoryService** `m_mtx` over `m_adapter` (archive, `m_ready`), `m_tip_id`, `m_degraded` and `m_store`. `HistoryStore::m_mu` is nested inside it, and the store is reached only through the adapter. Writes:
     - `OnConnect` and `OnReorg` set `m_ready=false` before mutating (accumulator.hpp:93, 123). They restore it only after `PersistAppend`/`PersistReorg`/`PersistRewrite` succeeds.
     - `Recover` clears `m_ready` first and installs the rebuilt archive only after the store has been reconciled.
     - `RunDriveLocked` publishes `m_tip_id` only on success. Any failure with `!Ready()` sets `m_degraded`.
     - The store is read only in `Recover`, under `m_mtx`, and only for comparison (`StoredPrefixMatches`).

     Readers are `ServeProofAtTip`/`RootAtCount`. They take `m_mtx` with `try_lock` and refuse when degraded or `!m_ready`. So R is served only when R and S agree. Lock order is `cs_main` → `m_mtx` (try_lock in `FrontierRootOfAncestry`); `Drive` never takes `cs_main` while holding `m_mtx`, because `CBlockIndexAncestry` uses lock-free `GetAncestor` on immutable index nodes. **Closes.**
  2. **FrontierFollower** `m_mtx` over FrontierState (`m_height`, `m_cur_hash`, health), the trailing CoinState and the `frontier_height` file callback. Drives (`OnConnect`/`OnReorg`) hold `m_mtx` for the whole step, under `cs_main` (`DriveFrontier`, AssertLockHeld). Within a step the order is apply → Checkpoint → file write, so the file never leads the engine. A file-write failure makes it lag, and `Reconcile` handles that: root match, else a 16-block probe, else rebuild. Readers (`ServeMembership`, `GetStatus`, `Root`, `Height`) take `m_mtx`, so they never see the engine between apply and checkpoint.

     The one case where served RAM ≠ store is the off-branch revert loop followed by a blocked `ApplyOne`. That path returns before the final checkpoint and root check. The reverted state is served, unchecked and not checkpointed (already filed as the trailing-revert issue). On restart the durable engine is the pre-revert state, `Reconcile` sees a root mismatch on the new branch, and it rebuilds — fail-closed. **Closes, modulo the filed issue.**
  3. **Anchor conflicts** `m_anchor_conflict_mu` over `m_anchor_conflicts` and the BlockDB record write. `RecordAnchorConflict` and `ClearAnchorConflict` both hold the mutex across persist, so two writers cannot reorder disk writes against RAM. Record is RAM-first with a log-only failure; Clear is disk-first. The only reader of the record is `Startup` (700). The runtime disagreement is visible to no other component; the restart divergence is already filed (`anchor-conflict-latch-held-in-ram-when-persist-fails-lost-on-restart`). **Closes for the mutex claim; restart gap already filed.**
  4. **AggregateStore** has no mutex; it is a directory of atomically renamed files. Every mutator runs under `cs_main`: `VerifyStoreAggImpl` (4578-4600), `CommitAggregate` (4639-4662) and `EraseProvablyBadAggregateAt` (AssertLockHeld). Each bumps `m_agg_store_epoch` before the file operation, but inside the same `cs_main` hold, and the `CoverageHeight`/`ActiveAggregate` memos are read only under `cs_main`, so a memo can never be keyed to an epoch whose file state it did not see.

     Off-lock readers re-read by hash:
     - `ActiveAggregateBytes` and `HeldAggregateForBlockHex` see the selected block's file, possibly replaced or erased since. A replaced file is still for the same block; an erased one gives a transient NOTFOUND.
     - `LatestAggregateTip` verifies the bytes it read.
     - `VerifyHistoryReceiptForTip` verifies again inside the ABI.

     **Closes.**
  5. **Producer** (`m_producer_wake_mtx` and thread confinement): the trailing CoinState and producer pointer are touched only on the producer thread (`ProduceBundleUpTo`, `NodeProducerEnv`). The reorg hand-off `m_producer_reorg_lca` is min-combined with CAS (4810-4816), so two reorgs before consumption keep the lower LCA. `Cov()`'s memo is keyed on (tip, gap epoch). An erase bumps the gap epoch before erasing, under `cs_main`. A producer that reads the new epoch can only reach its next `Has` after an `ActiveBlockId` call, which takes `cs_main` and therefore waits for the erase to finish. Safe, but through that incidental ordering. A reorg-away-and-back within one `Cov()` walk could carry another branch's covered prefix under the same tip key. It needs two tip changes inside a short loop; this is a producer hint whose results are re-bound by hash (Assemble/Commit), so it is recorded, not filed.
- Shim `m_best_header` copy: written in `OnUpdatedBlockTip`, which `DispatchNotifications` calls from `ActivateBestChain` under `cs_main`, the same lock net_processing reads it under. Staleness after invalidate/reconsider is already filed.

Failure mode checked: "Two mutexes protecting overlapping state … leave a window where one component's RAM state and its store disagree." No instance found beyond the filed ones.

### B — History receipts against header-rebuilt roots

Claim: every served receipt's path and root are derived from the header ancestry of the tip it names, and no step takes a root (or nodes) from `HistoryStore` as authoritative.

1. Source of the archive. `HistoryAccumulator::m_archive` is assigned only in `Recover`, which rebuilds it from `m_reads.id_at`. In production `m_reads.id_at` is `CBlockIndexAncestry::IdAt`, i.e. `GetAncestor(h)->GetBlockHash()` on one captured `CBlockIndex*` (node_context.cpp:4735-4750). Otherwise the archive only changes through `Append` of ancestry ids (`OnConnect`) or `TruncateTo` plus `Append` (`OnReorg`). `LoadFromNodes` has no production caller (grep). The store's `Load` result is used only in `StoredPrefixMatches`, to decide whether to extend or rewrite the store. → The RAM archive is header-derived.
2. Binding to the requested tip. `ServeProofAtTip` requires `LeafAt(count-1) == hist_leaf(want_tip_id)` (history_service.hpp:127-131). Together with invariant (I) — every prefix of the archive is the ancestry of its last leaf — the leaf at any `h < count` is `hist_leaf` of the tip's ancestor at `h`. (I) is maintained by `Drive`:
   - `OnConnect` only when `ExtendsCompletedLocked` (the leaf at C-1 equals the target id at C-1);
   - `OnReorg(fork)` where `fork` is the largest prefix whose last leaf matches the target;
   - `Recover` from scratch;
   - every failed mutation drops `m_ready`, which forces the next drive into `Recover`.
3. The `expected_root` check. `AuthenticatedRootAt(count)` is `m_archive.FrontierAt(count).root()`, and `BuildReceipt` compares that with `m_archive.FrontierAt(count).root()` → vacuous. The comments claim independence (accumulator.hpp:9-13, archive.hpp:172-173). **Gap → filed (Info).** The public `HistoryService::OnConnect`/`OnReorg` bypass the `Drive` selection and could break (I). Their only callers are unit tests.
4. External check. In `gethistoryproof`, when an aggregate file exists for the tip and a verifier is wired, `VerifyHistoryReceiptForTip` re-derives the tip header, height, cum_work and genesis inputs under `cs_main` from the index. It calls `specie_verify_history_receipt`, which runs `verify_aggregate_impl` on the stored bytes with those inputs and then checks the path against the proof's public inputs (abi.rs:250-285). The claimed header is read from `AncestorHashHex(tip_hex, h)`, keyed to the same tip. `VerifyServedHistoryReceipt` always does this. The default tip, `LatestAggregateTip`, is an active-ancestry block whose aggregate verified off-lock with header inputs captured under `cs_main`.
5. Reorg and failure behaviour. A failed reorg drive leaves the archive at the old tip (`m_tip_id` unchanged). A request for a new-branch tip then fails the last-leaf check → "unavailable". An explicit request for an abandoned-branch tip still in the archive is served, labelled with that tip and checked against that tip's aggregate. That is the client's explicit choice; the receipt never claims the tip is active.
6. Failure modes: "Receipt or proof built against a store-loaded root" — not present. Neighbouring variant (AUDIT-GUIDE §9) — "receipt checked against a root derived from the same object it authenticates": present, and filed.

### C — Membership and confirmation data

Claim: (i) a membership answer is computed from a follower state that was reconciled and whose root equals the header `stateRoot` at the reported height on the active chain, labelled with that block. (ii) Any confirmation count or "confirmed" status names a block on the active chain at answer time.

(i) Membership:
- `ServeMembership` refuses unless `!m_unavailable && CanServe()` (health Ok and not reconcile-deferred), and returns `m_height` under the same `m_mtx`.
- `CanServe` stays false until `EnsureReconciled`. `Reconcile` accepts only when the engine root equals the active header root at the checkpoint height (and the stored hash matches the active hash, if present). Otherwise it uses the 16-height probe or rebuilds.
- Every forward step `ApplyOne` requires `applied_root == header_root(h)`. `OnTipAdvanced` ends with a root check at `m_height`.
- Gaps (both already filed):
  - Blocked `ApplyOne` after the off-branch revert loop returns before the final root check, with health Ok (`trailing-replica-revert-not-checked-against-parent-header-root`).
  - The RPC labels the proof with `BlockHashAtHeightHex(height)` taken in a later `cs_main` acquisition (`membership-proof-and-blockhash-read-under-separate-locks-mix-branches`).
- I checked whether `DriveFrontier`'s `OnReorg` and `OnConnect` being two separate `m_mtx` acquisitions opens a further unchecked window. It does not: `FrontierFollower::OnReorg` already runs `OnTipAdvanced` (with its final root check) inside its own hold.
- I also checked every activation call site in node_context.cpp. All of them call `UpdateForReorg`→`DriveFrontier` (or `DriveFrontier` directly) after a tip move: 853/857, 2104-2116, 2352-2390, 2419-2450, 2970, 3017, 4566, 4606, 4722, 4945.

(ii) Confirmations:
- `getrawtransaction` holds `cs_main` for the whole handler. `GetConfirmedTx` requires `ActiveChain().Contains(*idx)` for the indexed block, then re-derives the txid from the body at that block's height. The `confirmations` value comes from `GetBlockHeaderInfo`, which computes it only when `IsOnActiveChain` (else -1).
- `getblock` and `getblockheader` use the same `GetBlockHeaderInfo`.
- The light `/header` route calls `getblockheader` with verbose=false, so it carries no confirmation field.
- The mempool hit reports 0 confirmations. `UpdateForReorg` removes connected-block txs from the mempool under `cs_main`, so a tx is never reported both pending and confirmed.
- **Closes.** The opposite direction (a confirmed tx reported absent) is the existing tx-index issue.

### D — Serve only the active aggregate

Claim: any aggregate or coverage value served without an explicit block hash is selected by walking the current active chain, so a stale `m_agg_active`, `m_agg_acquiring` or producer pointer that names an abandoned block can never be served or reported as coverage.

- `/light/aggregate` → `getaggregatebytes` → `ActiveAggregateBytes` (4333-4357). Under `cs_main` it computes `CoverageHeight()`, the walk from `ActiveTip()` using `Has` (≤256), and `tip->GetAncestor(cov)`. It then reads the file by that hash. It never consults `m_agg_active`.
- P2P GETAGGTIP → `ActiveAggregate` (4414-4436): the walk from `ActiveTip()` under `cs_main`. The negative memo is keyed on (tip, store epoch). An ACQUIRING aggregate is by definition not `OnSameBranch` as the tip, so it is not in the active ancestry and is never served, as `#ph-serving-agg-active-only` requires.
- `getaggproofinfo` → `GetAggproofStatus`: `coverage_height = CoverageHeight()`. `blocking_coverage_height = BranchCoverage(best header)`, which unions `CoverageForBranch` (RAM cursors filtered by `OnSameBranch`) with `CoverageHeight` when the branch is the active one.
- Inv handling (`CoverageForAnnouncement`) uses `OnSameBranch`-filtered cursors. A stale cursor can only under-report coverage, which triggers an extra pull — benign.
- `UpdateForReorg` (5110-5125) re-targets `m_agg_active` after any disconnect. Serving does not depend on that re-targeting.
- **Closes** for branch selection, matching `#ph-branch-currency` ("derive these by walking the active chain from the tip").
- Not closed: "serve `agg_active`" (verified). The walk counts presence, so an unverified producer aggregate, or a stored aggregate that no longer verifies under the current VK, is what gets served. This is the existing producer-commit issue plus the earlier out-of-scope note; no new filing.
- Explicit `?hash=` serves any held aggregate, including one on an abandoned branch, with hash and height but no `on_active_chain` marker. That is not selection, so not filed (same call as the parent run).

## Issues filed
- `/workspace/audits/state-consistency/issues/plausible/history-receipt-root-check-is-self-referential-archive-ancestry-invariant-unchecked.md` (Info)

## Unanchored findings
- (none)

## Out-of-scope observations
- The two default-path serving routes behave differently on an unreadable stored aggregate. `ActiveAggregate` (P2P) skips an unreadable file and keeps walking. `ActiveAggregateBytes` (light) selects by `Has` and returns NOTFOUND when the `Read` of that one file fails, even if a lower readable aggregate exists on the active branch. This affects serving liveness and `#ph-r2-notfound-semantics`, not derived-state divergence.
- `NodeProducerEnv::Cov()` could carry a covered prefix across a reorg-away-and-back that completes inside one walk (A, item 5). It is a producer hint and is re-bound by hash.

## Items to add to enumeration lists
- **To `security-properties.md`**: under Light-client served state / History receipts, add "Receipt path bound to the named tip's full ancestry — the node checks each served receipt against a value not computed from the archive that produced it (index-derived ancestor id at the claimed height, or a separately computed root), and no public entry point can extend the archive with ids that do not descend from its last leaf."
- **To `failure-modes.md`**: "Self-referential binding check: a receipt or proof is 'checked' against an expected root computed from the same in-memory structure that produced it, so the check is vacuous and authenticity rests on an unstated construction invariant." Also: "Incremental-extend entry point that trusts its caller: an append-only update path is publicly callable without the prefix-match precondition its dispatcher enforces."
- **To `code-locations.md`**:
  - `node/src/node/history_service.hpp` public `OnConnect`/`OnReorg` lines 72-81, which bypass the `Drive` selection (test-only callers today).
  - `node/src/node/node_producer_env.hpp` `Cov()` lines 55-77: memo keyed on (tip, gap epoch), with the walk interleaving `cs_main` acquisitions.
  - `node/src/chainstate/chainstate_manager.cpp` `DispatchNotifications` lines 223-239: the shim signal sink runs under `cs_main`.
  - `prover/fold/specie-fold/src/abi.rs` `specie_verify_history_receipt` lines 250-285: verifies the aggregate with node-derived inputs before the receipt path.
- **To `spec-statements.md`**: `RESTART-RECOVERY.md` "History accumulator archive" is already extracted. Add, if present in the node specs, any statement defining what root a served history receipt must be checked against node-side (I did not find one beyond `def:histproof`'s client-side checks).

## Missing from targets
- None.

## Ambiguities / uncertainties
- D: `#ph-serving-agg-active-only` says "Serve `agg_active`". The implementation serves "the highest stored aggregate on the active ancestry". I read D as the branch-selection claim in its wording, which holds. If the stricter reading (serve only the verified cursor) is intended, the existing producer-commit issue is the instance.
- B: the sub-property's "independently established root" can be read two ways. Read as "not store-loaded", it holds. Read as "checked against something other than the archive itself", it holds only through the optional aggregate check; that gap is filed at Info.
- Risks settled statically, with how to confirm them:
  - B: the unit scenario in the filed issue (`history_service_tests`: public `OnConnect` with a forked ancestry, then `ServeProofAtTip` below the fork).
  - A: crash-inject a failure of `HistoryStore::PersistAppend` (fail-next-append test hook) and confirm `ServeProofAtTip` refuses until `Recover`. Fail `WriteCheckpoint` for the follower repeatedly (>16 blocks), restart, and confirm `Reconcile` returns NeedRebuild rather than serving.
  - C: a functional test that reorganizes deeper than AGG_LAG while polling `/light/membership` (for the label issue). A test that removes the body of block fork+1 during a reorg (for the unchecked-revert issue).
