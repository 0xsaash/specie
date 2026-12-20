# Sub-property Audit Run: Partial or mixed datadirs detected

**Batch**: `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/recovery-procedure-discipline/operator-repair-procedures/partial-or-mixed-datadirs-detected`

Items audited:
- A (Partial or mixed datadirs detected): the argument closes for the consequence (reconcile or refuse) for every store except the coin state. The wording does not hold: most stores carry no network tag. The network binding is transitive, through the genesis hash in the block index and block hashes in the other stores. The coin state is tied to the index by root equality alone, and roots can recur on a chain, so a restored older `coinstate/` can be adopted IN_SYNC with a stale allocator. Filed as Info: `coin-state-store-bound-to-tip-only-by-root-restored-backup-adopted-in-sync-with-stale-allocator`. The body-store gap (`blocks/` restored or copied) and the presence-only aggregate coverage gap are already filed; they are referenced below and not re-filed.

Items deferred:
- (none)

Items skipped:
- (none)

**Sub-leaves identified** (each argued below):
- Inside A: `Network binding — a store from another network's datadir is refused or rebuilt` — closes transitively (genesis hash in `RebuildBlockTreeFromSubstrate`; block-hash bindings elsewhere). No store carries an explicit network tag.
- Inside A: `Chain-identity binding per store — each store is tied to the committed tip by block identity, not by a value that can recur (height, root)` — closes for blockdb, bridge.dat, frontier (hash path), history, aggregates. Gap for coinstate (root only), filed. Producer pointer is root-at-height at load, with the hash enforced later in `CatchUpTo`; this fails closed by stalling (liveness only).
- Inside A: `Absence of one store beside present others is never read as fresh` — closes. Each store's absence either triggers a rebuild from the chain or, for coinstate/blockdb, a refusal unless the pair is provably fresh or identical (pre-maturity genesis root).
- Inside A: `Body store bound to the index` — framing-only at startup. Already filed (`receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies`, `served-block-bodies-not-rebound-to-payload-root-and-read-faults-reported-as-absent`).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (first half), SECURITY-ISSUE-TEMPLATE; property paragraph and the "Recovery procedure discipline" subtree; `context/specie/TARGET.md`.
- Failure modes: "Operator repair, backup restore or copied stores leave a mixed datadir" (all three children, especially "Stores lack a network or chain-identity binding"), "Corrupt, missing or torn stores taken for valid or fresh ones at startup", "Detection gated off by default".
- Spec statements: RESTART-RECOVERY table rows `#rr-coin-state-recovery`, `#rr-body-store-repair`, `#rr-blockdb-format-marker`, `#rr-block-index-reload`, `#rr-bridge-snapshot`, `#rr-frontier-follower`, `#rr-finality-floor`, `#rr-history-archive`, `#rr-aggregate-store`, `#rr-ram-state-and-auxiliary`; `#csm-content-hash-not-header-binding`; `#code-bridge-binding-persist-load`.
- Code read: `node/init.cpp` (datadir selection, `GetDataDirNet`), `bitcoin_shell/common/args.cpp:328-345`, `node/node_context.cpp` `Startup` 416-890, `RebuildBridgeTo` 925-1030, `GetBlockBody` 3153-3190, `DeriveCheckedEffects`/`VerifyBlockRootsForAdmission`/`ReconstructConnectPayload` 3840-3975, `GetConfirmedStateRoot(ByHash)` 3318-3420, `BuildProducerEnv` 4018-4050; `storage/block_db.cpp` key bands and `CheckFormatVersion`; `chainstate/chain_persistence_graft.cpp` (full); `chainstate/state_recovery.cpp` (full); `chainstate/recovery.cpp` `RepairBodyStore`; `chainstate/body_store.cpp` (constructor, `RepairTail`); `chainstate/coin_state_commit_sink_graft.cpp` 60-140, 189-420; `chainstate/chainstate_manager.cpp` 520-540, 790-805; `chainstate/chainparams.cpp` genesis pins; `ledger/coin_state.cpp` `OpenDurableInto`, `Checkpoint`, `CheckConsistency`; `node/producer_pointer.hpp`, `node/producer_trailing.hpp`, `node/node_producer_env.hpp` 30-130; `node/frontier_state.hpp` 1-260; `node/frontier_follower.cpp` 20-175; `node/history_accumulator.hpp` 1-200; `consensus/ledger.hpp` 296-303, 516, 600-720; `consensus/indexed_ledger.hpp` `place_at`.
- Prior runs and issues: `failclosed-evidence-fresh-vs-lost-reactivation-repair-store-sets.md`, `detection-precedes-reliance.md` (frontier probe note), `coinroll-position-identity-...`, and the issues `reset-instructions-name-inconsistent-store-sets-...`, `receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies`, `served-block-bodies-not-rebound-...`, `coin-state-recovery-classifies-behind-by-root-before-consulting-marker`, `interrupted-recovery-repair-reruns-in-sync-...`, `spv-persisted-headers-not-bound-to-checkpoint-...`, `startup-checkpoint-floor-raise-persists-bare-record-...`, `producer-commit-stores-unverified-aggregate-counted-as-coverage`, `startup-aggregate-reverify-failure-not-acted-on-...`, `trailing-replica-revert-not-checked-against-parent-header-root`.

## Argument summary

### Claim (strongest reading)

Take any datadir produced by deleting, restoring from backup, or copying in from another node or another network any subset of the stores `{blocks, blockdb, coinstate, bridge, history, aggregates, frontierstate, producerstate}`, where `blockdb` also holds the recorded external inputs `AF`, `AC`, `S…` and `F…`. Startup in the default configuration either refuses, or rebuilds or reconciles every store so that it equals the replay of the active chain (with recorded inputs). It does this before any store is used, served or relied on. The adversary here is the environment plus an operator following, or deviating from, repair procedures. Ambiguity: the leaf's wording says every store "carries a binding to the network". I read that as requiring the consequence (reconcile or refuse) and judged literal tags separately; see "Wording" below.

### Step 0: datadir layout

`NodeMain` uses `args.GetDataDirNet()` (`init.cpp:712`), which appends the per-network subdirectory (`args.cpp:328-345`, `BaseParams().DataDir()`). Mainnet is refused pre-launch (`init.cpp:256`). So a cross-network mix requires an operator to copy directories between network subdirs or datadirs. That is in the leaf's model ("copied from another node or network").

### Step 1: blockdb (index, tip, journals, marker, floor, conflicts, SPV, failed marks)

- Format: `CheckFormatVersion` (`block_db.cpp:128ff`) checks a version marker only. It has no network field.
- Network and chain binding, path 1 (non-fresh): `RebuildBlockTreeFromSubstrate(db, bm, m_params.GenesisBlock().GetHash())` (`chain_persistence_graft.cpp:41-136`). It refuses unless this network's genesis hash is a row. Each row must hash to its key (`:70-72`). The tip pointer `(height, hash, root)` must resolve to a reachable index entry with equal height and `stateRoot` (`:124-133`). Genesis hashes are pinned per network and differ (`chainparams.cpp:35-42, 158-227`). A foreign-network blockdb therefore fails the rebuild, and `Startup` refuses (`node_context.cpp:624-630`, with the misleading message "unreadable/corrupt").
- Path 2 (fresh): `RecoverCoinState` returns FRESH only if there is no tip key, no index entry, and the coin root equals the genesis root (`state_recovery.cpp:68-78`). Genesis is then created from this network's params.
- Recorded external inputs travel inside the same LevelDB as the index. They cannot be mixed independently of it short of key-level surgery, which is out of the leaf's model. Within that:
  - The floor identity is checked against the active chain at the floor height (`node_context.cpp:668-695`). A bare record without identity is a separate filed issue (`startup-checkpoint-floor-raise-persists-bare-record-...`).
  - SPV headers are not bound to the configured checkpoint (filed: `spv-persisted-headers-not-bound-to-checkpoint-...`).
  - Conflicts and failed marks are records of this index.
- Holds.

### Step 2: coinstate (main)

- It records only the tree and allocator (`coin_state.cpp:436-470, 639-662`). It has no height, no hash and no network.
- Its binding to the blockdb is root equality: IN_SYNC if `Re == P.root`, REPAIRED_BEHIND if `Re == parent(P).root` and the forward journal replays with the recorded allocator journal, REPAIRED_AHEAD through the marker, and otherwise LAST_RESORT, which refuses (`state_recovery.cpp:65-128`).
- Cross-network: equal root implies equal tree, so a foreign coinstate is adopted only if it is identical (for example, both at the genesis root before maturity). That is harmless.
- Gap: within one chain, roots can recur. `validate_placement` (`ledger.hpp:644-656`) allows re-creating a spent commitment at its old slot, and the creator chooses `commitment_12(amount, owner, salt)`. A miner can also spend each matured coinbase. Recurrence leaves the allocator different. A coinstate restored from a backup at X, beside a tip T with `root(T) == root(X)`, is adopted IN_SYNC with only the cheap check (`node_context.cpp:526`). The deep check would pass anyway, because the backup is internally consistent. `place_at` (`indexed_ledger.hpp:168-200`) accepts peer-indexed placements against either allocator, so blocks keep connecting. The off-root allocator and journals then silently differ from a replay. **Issue filed (Info).** In practice this needs adversarial construction plus an operator restoring at exactly X.
- Absence: `OpenDurableInto` on a missing directory gives an empty tree with no metadata, which the recovery decides. With the tip present, the outcome is LAST_RESORT unless the tip root is the genesis root (pre-maturity), in which case the stores are genuinely identical. Holds.

### Step 3: blocks (body files)

- The magic `0x55434244` is network-independent (`body_store.hpp:32`). The startup checks are:
  - `RepairBodyStore`: committed positions in the active file only must have a frame within file size; a committed file beyond the append cursor is refused (`recovery.cpp:23-55`, `body_store.cpp:235-300`);
  - tip body `ReadBody` (framing + SHA-256) (`node_context.cpp:648-659`).
- No startup check binds a body to `payloadRoot`. Coinbase-only bodies have identical sizes, so a copied or restored `blocks/` can align record offsets and pass.
- Downstream: connect re-binds (`DeriveCheckedEffects` → Mismatch → BODY_MISMATCH → park, `chainstate_manager.cpp:797-802`), and so do admission (TORN) and `RequiredBaseFee` (io_err → fatal). However, `SubmitBlock`'s receipt-time ring check condemns honest blocks, and serve paths do not re-bind.
- **Already filed**: `receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies` (cites this leaf and this exact restore/copy scenario) and `served-block-bodies-not-rebound-to-payload-root-...`. Not re-filed.
- Older `blocks/` beside a newer index is refused (end > size, or file count). Newer `blocks/` beside an older index leaves orphan tail records, which are never referenced. Holds.

### Step 4: bridge (bridge.dat)

- The header binds `(height, block_hash, root)`. `Startup` requires the tip height and hash, plus `BridgeRoot(bd_tip) == tip->bridgeRoot` and complete reg words. At genesis it requires the file to be absent (`node_context.cpp:802-835`). Anything else triggers `RebuildBridgeFromChain`.
- The rebuild checks per-block bridge roots on blocks with ops, on the prime window and at the target (`:1009-1020`), and refuses on failure.
- A block hash is network- and chain-specific, so foreign, stale or restored files are rebuilt. Holds.
- Note: `bd_tip` is computed from an unbound tip body. A wrong body makes the check fail, which leads to a rebuild and then a refusal. That is fail-closed.

### Step 5: history

`HistoryAccumulator::Recover` always rebuilds the archive from the header ancestry. `StoredPrefixMatches` authenticates stored nodes against it, and anything else is rewritten (`history_accumulator.hpp:43-75`). Leaves are block ids, which bind network and chain. Holds.

### Step 6: aggregates

- Keyed by block hash. Restoring `agg_active` re-verifies against the node's own index, using the genesis id and root (`node_context.cpp:781-800`). Foreign-network files are never looked up.
- RESTART-RECOVERY says aggregates are auxiliary and "their absence must not change consensus validity". Deletion therefore only lowers coverage, which is re-sourced from peers.
- Presence-only `Cov()` (`node_producer_env.hpp:55-75`) counts unverified copied files. Already filed (`producer-commit-stores-unverified-aggregate-counted-as-coverage`, `startup-aggregate-reverify-failure-not-acted-on-...`). Holds otherwise.

### Step 7: producerstate (trailing replica and pointer)

- At load, `BuildProducerEnv` checks `GetConfirmedStateRoot(pointer_height) == trailing.Root()` and otherwise wipes (`node_context.cpp:4018-4041`). The pointer hash is not compared at load.
- `ProducerTrailing::CatchUpTo` first reverts while `!OnActiveChainAt(m_height)`. For a hash not in our index, `GetRevertJournal` fails, the replica latches Stalled, and the producer stops (`producer_trailing.hpp:63-70, 171-176`). That is liveness only.
- A missing pointer reads as height 0, which means a wipe unless the trailing root is the genesis root (identical).
- The root-only load check shares the recurrence caveat of step 2, but an abandoned-branch hash in our index reverts through journals (the revert root check gap is already filed as `trailing-replica-revert-not-checked-against-parent-header-root`). Holds with the filed caveats.

### Step 8: frontierstate (follower)

- `frontier_height` stores `(height, hash)`. `Reconcile` requires `m_height <= tip`, and if the root equals the root at `m_height`, the stored hash must equal the active hash, otherwise NeedRebuild. A root mismatch leads to a probe of the next 16 heights by root alone, otherwise NeedRebuild, which wipes and replays from 0 (`frontier_state.hpp:178-212`, `frontier_follower.cpp:123-152`).
- A foreign-network or other-branch checkpoint fails the hash check and is rebuilt. A missing or malformed checkpoint gives height 0 with a null hash, which leads to the probe or a rebuild.
- Each applied block's root is checked against the header, so served membership proofs come from a root-checked tree.
- The probe-by-root note was already recorded in `detection-precedes-reliance.md`. Holds for served data.

### Step 9: composition and ordering

The order is: body repair, then coin recovery, then the consistency check, then the index rebuild with the genesis check, then the tip-body check, then the floor identity check, then aggregate restore with re-verify, then the bridge reconcile, then re-activation, then frontier and history drives. P2P and RPC start only after `Startup` returns (`node_context.cpp:416-890`). Every store is reconciled or refused before any serving or consensus use. The exceptions are the body binding (filed) and the coin-state identity (filed now).

### Failure-mode cross-check

- "Stores lack a network or chain-identity binding": the network binding is transitive through the genesis hash and block hashes. The chain-identity gap is in coinstate (filed), and the body files' gap was already filed.
- "Operator-directed repair leaves a mixed datadir": the store sets in the messages are filed (`reset-instructions-...`). Every mix those messages produce reconciles, as argued in that issue and re-checked here: a fresh blockdb with stale others leads to a bridge rebuild, a frontier rebuild, a producer wipe and a history rewrite.
- "Operator-directed repair deletes recorded external inputs": filed (`reset-instructions-...`).
- "Missing store treated as fresh": FRESH requires both an empty index and a genesis root. Every auxiliary store's absence leads to a rebuild, never to adopting genesis over existing state. Holds.
- "Detection gated off by default": the deep check is opt-in on IN_SYNC, but here it would not catch a restored backup anyway, so the gap is the missing identity record, not the gating.

### Wording

As written, "every store carries a binding to the network" is false. No store has a network tag:
- The blockdb format marker is a version only.
- The body magic is constant.
- The coinstate has none.

The required consequence nonetheless holds for cross-network copies. Every store other than coinstate and blocks is tied to block hashes, which descend from the per-network genesis. Coinstate and blocks can only be adopted beside a foreign blockdb if that blockdb passes the genesis check, which it cannot. I recommend rewording the leaf to "...is bound, directly or through the block index's genesis, to the network, and by block identity to the committed tip...".

## Issues filed
- `/workspace/audits/state-consistency/issues/plausible/coin-state-store-bound-to-tip-only-by-root-restored-backup-adopted-in-sync-with-stale-allocator.md` (Info)

Referenced, not re-filed (same root cause already covered):
- `receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies` (blocks/ restored or copied → honest block condemned)
- `served-block-bodies-not-rebound-to-payload-root-and-read-faults-reported-as-absent`
- `producer-commit-stores-unverified-aggregate-counted-as-coverage`, `startup-aggregate-reverify-failure-not-acted-on-bad-copy-stays-served-and-blocks-replacement`
- `reset-instructions-name-inconsistent-store-sets-and-silently-discard-recorded-external-inputs`
- `spv-persisted-headers-not-bound-to-checkpoint-silently-dropped-when-checkpoint-changes`, `startup-checkpoint-floor-raise-persists-bare-record-dropping-backing-metadata-ram-keeps`
- `trailing-replica-revert-not-checked-against-parent-header-root`

## Unanchored findings
- (none)

## Out-of-batch findings / out-of-scope observations
- The refusal for a foreign-network blockdb says "block index is unreadable/corrupt ... Delete the derived stores and resync" (`node_context.cpp:624-630`). The real cause is the wrong network or genesis, and following the advice destroys the other network's records if the operator pointed `-datadir` at the wrong place. This is operator UX, not divergence, so it is not filed.
- For `coin-state-recovery-classifies-behind-by-root-before-consulting-marker`, which was open: `validate_placement` (`ledger.hpp:644-656`) does accept re-creating a previously spent commitment at its old slot, so that issue's construction is reachable by a key holder.
- The known, pending fold VK/profile mismatch (23/59/62) was not encountered.

## Missing from targets
- (none). Every store opener and startup path needed was present.

## Items to add to enumeration lists
- **To `security-properties.md`**: under "Partial or mixed datadirs detected", add the child `Coin state bound to the committed tip by block identity — the coin-state checkpoint records the (height, hash) it describes and recovery classifies by that identity, so a restored or copied store whose root recurs elsewhere on the chain is not adopted.` Also consider rewording the leaf as in "Wording" above.
- **To `failure-modes.md`**: under "Stores lack a network or chain-identity binding", add `Root-recurrence adoption: a store tied to the index only by state-root equality (coin state, trailing replicas) is adopted at a different height whose root recurs (spent commitments re-created at the same slot), carrying off-root state (allocator, journals) from that height.`
- **To `code-locations.md`**: `node/consensus/indexed_ledger.hpp` — `LedgerAllocator::place_at` (accepts peer-indexed placements against any allocator consistent with the tree, which is why allocator divergence is silent), and `rebuild_from` (re-derives the allocator from the live index set; possible repair primitive). `node/src/bitcoin_shell/common/args.cpp` — `GetDataDirNet` (per-network subdirectory, the first line of network separation).
- **To `spec-statements.md`**: none found. RESTART-RECOVERY's coin-state row says only "recovered root must match the tip's `stateRoot`", which is the root-only binding. Consider extracting it as a statement that the spec under-specifies coin-state identity.

## Ambiguities / uncertainties
- The leaf's literal "every store carries a binding to the network" versus its consequence: I judged the consequence and reported the literal gap under "Wording".
- Whether deleting `aggregates/` alone, while keeping a tip that was connected under coverage, breaks "a deterministic function of the active chain and recorded inputs". A replay from genesis with no recorded aggregates would stall at AGG_LAG, but the node keeps its tip. RESTART-RECOVERY declares aggregates auxiliary, and says their absence must not change consensus validity. I took that as the design answer (the gate is a connect-time admission, not a re-checked invariant) and did not file. The user may want to confirm.
- Confirming tests (static reading only):
  - (a) Copy `blockdb`+`coinstate` from a testnet datadir into a regtest datadir: expect refusal at the index rebuild.
  - (b) Copy `bridge.dat` from a testnet datadir at the same height into regtest: expect "bound to a different block", then a rebuild.
  - (c) Restore an older `history/` beside a newer chainstate: expect `StoredPrefixMatches` → extend or rewrite.
  - (d) Replace `frontierstate/frontier_height` with another branch's `(h, hash)`: expect NeedRebuild.
  - (e) Restore an older `producerstate/`: expect a wipe or a Stalled replica.
  - (f) The coinstate root-recurrence test in the filed issue's Reproduction section.
  - (g) Copy `blocks/` from another regtest node with coinbase-only blocks: expect startup to succeed, which is the filed receipt-time issue.
