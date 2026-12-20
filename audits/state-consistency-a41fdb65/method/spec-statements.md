# Spec Statements

## node/specs/DURABLE-WRITE-ORDERING.md — Overview and per-operation write-order table

- [ ] #dwo-stores-not-atomic-tip-defines-chain {Normative overview, DURABLE-WRITE-ORDERING.md intro}

  > "The node writes block bodies, coin state, block indexes and bridge state to separate stores. A batch in one store does not make writes to the others atomic. The committed tip pointer defines the visible chain; startup reconciles the other stores to it before serving."

- [ ] #dwo-connect-order {Write order and crash handling for `block_commit.cpp::Connect`, DURABLE-WRITE-ORDERING.md table}

  > "Body (unless already stored) → mutation journal → pending-connect marker → coin-state checkpoint → one BlockDB batch for index, tip and marker removal." — "The tip batch commits the block. Before that batch, recovery can use the marker and journal to roll the coin state back to the old tip. After it, recovery uses the committed tip. Exercised by `crash_matrix_test`."

- [ ] #dwo-disconnect-order {Write order and crash handling for `block_commit.cpp::Disconnect`, DURABLE-WRITE-ORDERING.md table}

  > "Coin-state checkpoint → BlockDB tip batch." — "If the checkpoint lands without the tip move, recovery reapplies the block's journal to match the still-committed tip. Exercised by `crash_matrix_test`."

- [ ] #dwo-invalidateblock-order {Write order and crash handling for `ChainstateManager::InvalidateBlock`, DURABLE-WRITE-ORDERING.md table}

  > "Persist the target block's failed index entry and failed-set mark in one batch → disconnect the active tip to the target's parent." — "A failed mark write stops the disconnect. After a crash, startup sees the failed target and rolls back a tip still on its subtree. Exercised by the invalidate crash-window test in `node_context_tests`."

- [ ] #dwo-reconsider-order {Write order and crash handling for `OnReconsiderBlock`, DURABLE-WRITE-ORDERING.md table}

  > "Persist the cleared index entry → remove the failed-set mark." — "If the second write is lost, reload uses the persisted entry's status; the stale set mark does not restore the failed verdict. Exercised by `chain_persistence_graft_tests`."

- [ ] #dwo-txlocations-auxiliary {Write order for `PersistTxLocations`, DURABLE-WRITE-ORDERING.md table}

  > "Erase **or** write tx-location entries; the two calls are on exclusive branches." — "This is an auxiliary, unsynced lookup index. Write failures are caught, and confirmed-transaction lookup checks the active chain. The scanner includes this function because it sees both call names; it does not establish that two writes execute in one call."

- [ ] #dwo-startup-fresh-store {Write order for `node_context.cpp::Startup`, DURABLE-WRITE-ORDERING.md table}

  > "On a fresh store only: coin-state checkpoint → genesis index and tip in one BlockDB batch." — "A committed store is recovered or refused; it is not reinitialized as genesis. Exercised by `crash_matrix_test`."

## node/specs/DURABLE-WRITE-ORDERING.md — Operations composed through helpers, bridge persist and CI scope

- [ ] #dwo-bridge-hooks-order {Ordering for connect/disconnect bridge hooks, DURABLE-WRITE-ORDERING.md §"Operations composed through helpers"}

  > "The block's tip batch precedes the `bridge.dat` snapshot. Startup compares the snapshot's block binding and root with the committed chain and rebuilds a stale or invalid snapshot. `bridge_restart_reconcile_tests` covers startup reconciliation."

- [ ] #dwo-reconsiderblock-no-tip-move {Ordering for `ReconsiderBlock`, DURABLE-WRITE-ORDERING.md §"Operations composed through helpers"}

  > "Clears failed status through `OnReconsiderBlock` for affected entries. It does not move the tip; a later activation selects a chain again."

- [ ] #dwo-reorg-one-tip-move-at-a-time {Ordering for `TrySwitchToNewTip` and `ActivateBestChain`, DURABLE-WRITE-ORDERING.md §"Operations composed through helpers"}

  > "A reorg disconnects old blocks, then connects new blocks, one committed tip move at a time. Startup can resume fork choice from the last committed tip. `crash_matrix_test` covers crash points during reorgs."

- [ ] #dwo-recovercoinstate {Contract of `RecoverCoinState`, DURABLE-WRITE-ORDERING.md §"Operations composed through helpers"}

  > "Reconciles a checkpoint ahead of or behind the committed tip using the mutation journal, then clears the pending-connect marker. It refuses an unrecoverable state."

- [ ] #dwo-submitblock-aux-after-tip {Ordering for `SubmitBlock` and `UpdateForReorg`, DURABLE-WRITE-ORDERING.md §"Operations composed through helpers"}

  > "Body storage and chain activation precede auxiliary tx-location updates. Failure of that index does not undo a committed tip move."

- [ ] #dwo-bridge-persist-atomic-rename {`BridgeState::Persist` write protocol, DURABLE-WRITE-ORDERING.md}

  > "`BridgeState::Persist` writes a temporary file, commits its contents, renames it to `bridge.dat`, then commits the directory. The loader checks the stored binding and root. `crash_matrix_test` exercises crashes around the rename."

## node/specs/REORG-EFFECTS.md

- [ ] #reorg-effects-outside-roots {Overview, REORG-EFFECTS.md intro}

  > "The node reverses or reconciles local state when its active branch changes. The six registered effects below are outside the state and bridge roots, so a root comparison does not by itself verify their local behavior."

- [ ] #reorg-effect-mempool {Reorg behaviour of `mempool` effect, REORG-EFFECTS.md table}

  > "Reconsider transactions from disconnected blocks, remove transactions spent by the new branch, and sweep pooled transactions whose inputs are no longer live. A crash during invalidation also needs re-add on restart."

- [ ] #reorg-effect-tx-index {Reorg behaviour of `tx-index` effect, REORG-EFFECTS.md table}

  > "Unindex disconnected blocks. A stale durable location may remain, so `GetConfirmedTx` checks that the named block is on the active chain before reporting confirmation."

- [ ] #reorg-effect-reg-words {Reorg behaviour of `reg-words` effect, REORG-EFFECTS.md table}

  > "Restore the bridge registration parameters for the adopted branch from the snapshot or chain rebuild. These words are not individually committed by `bridgeRoot`."

- [ ] #reorg-effect-agg-cursor {Reorg behaviour of `agg-cursor` effect, REORG-EFFECTS.md table}

  > "Observe coverage on the new branch; serving and coverage-height queries select from the active branch even if an old cursor names an abandoned block. An uncovered heavier branch does not force a disconnect."

- [ ] #reorg-effect-frontier {Reorg behaviour of `frontier` effect, REORG-EFFECTS.md table}

  > "Revert the optional trailing membership follower to the fork and reconcile it to the new tip."

- [ ] #reorg-effect-failed-payloads {Reorg behaviour of `reorg-failed-payloads` effect, REORG-EFFECTS.md table}

  > "Clear and repopulate the mining guard for blocks invalidated in this branch change, so automatic mining does not rebuild the same failed payload."

- [ ] #reorg-effects-test-gap-tx-index {Coverage caveat, REORG-EFFECTS.md}

  > "The `tx-index` storage test shows that stale records can remain; the functional test checks that an orphaned transaction is not reported as confirmed after a reorg. That functional case does not force a retained stale record through `GetConfirmedTx`, so it does not isolate the reader's active-chain check."

## node/specs/RESTART-RECOVERY.md

- [ ] #rr-coin-state-recovery {Recovery of coin-state tree and checkpoint, RESTART-RECOVERY.md table}

  > "Coin-state tree and checkpoint | `CoinState::Reopen`, then `RecoverCoinState` reconciles it to the committed tip | `CheckConsistency`; recovered root must match the tip's `stateRoot`"

- [ ] #rr-body-store-repair {Recovery of framed block bodies, RESTART-RECOVERY.md table}

  > "Framed block bodies (`blk*.dat`) | `RepairBodyStore` protects committed positions and removes an uncommitted torn tail; `BodyStore::ReadBody` reads by indexed position | Every read checks frame magic, length and trailing SHA-256. Validation and reconstruction paths separately compare the computed `payloadRoot` with the header; `ReadBody` itself does not."

- [ ] #rr-blockdb-format-marker {BlockDB format marker check, RESTART-RECOVERY.md table}

  > "BlockDB format marker | `CheckFormatVersion` runs before recovery; a fresh empty store is stamped | Unversioned populated, malformed and unsupported stores are refused"

- [ ] #rr-block-index-reload {Reload of committed tip and block-index rows, RESTART-RECOVERY.md table}

  > "Committed tip and all block-index rows | `ReadTip` and `RebuildBlockTreeFromSubstrate` load the full tree, including off-main rows; recovery seeds fork-choice candidates and attempts activation | Index entry is bound to its key; inconsistent tip or incomplete index scan is refused"

- [ ] #rr-failed-marks-reload {Reload of failed-block marks, RESTART-RECOVERY.md table}

  > "Failed-block marks and descendant status | `ReadFailedMarks` / `ReloadFailedBlocks`; full-tree recovery propagates failure to descendants | The mark and failed index entry are written together by `MarkFailedAtomic`; failed branches cannot be selected"

- [ ] #rr-journal-pending-connect {Mutation journals and pending-connect marker, RESTART-RECOVERY.md table}

  > "Mutation journals and pending-connect marker | `ReadJournal` on disconnect or repair; `ReadPendingConnect` identifies an interrupted connect | `RecoverCoinState` reconciles the checkpoint, journal and committed tip; uncertain repairs refuse to serve"

- [ ] #rr-tx-location-index {Transaction-location index read path, RESTART-RECOVERY.md table}

  > "Transaction-location index | `ReadTxLocation` on demand | Reader checks that the named block remains on the active chain; the auxiliary index is not a consensus commitment"

- [ ] #rr-bridge-snapshot {Bridge-state snapshot and registration words, RESTART-RECOVERY.md table}

  > "Bridge-state snapshot and registration words | `BridgeState::LoadBound`; startup reconciles the loaded state with the tip or rebuilds it from the chain | Height/hash binding and `bridgeRoot` are checked. Registration words are not individually committed by that root and need their reopen tests."

- [ ] #rr-frontier-follower {Optional trailing frontier state, RESTART-RECOVERY.md table}

  > "Optional trailing frontier state | `FrontierFollower` reopens and reconciles its trailing coin state, or rebuilds it | Serves no membership proof while unavailable or stalled; root and height are checked against the recovered chain"

- [ ] #rr-finality-floor {Bitcoin-anchored finality floor (`AF`), RESTART-RECOVERY.md table}

  > "Bitcoin-anchored finality floor (`AF`) | `ReadFinalityFloor` seeds the chainstate guard, taking the maximum with the configured checkpoint; `RaiseFinalityFloor` persists before updating RAM | A present but malformed record refuses startup rather than silently lowering the floor"

- [ ] #rr-history-archive {History accumulator archive, RESTART-RECOVERY.md table}

  > "History accumulator archive | `HistoryStore::Load` through `HistoryAccumulator::Recover`; the history worker reconciles it after startup | Rebuilt header ancestry authenticates stored nodes, not just the stored marker; a mismatch is rebuilt before receipts are served"

- [ ] #rr-aggregate-store {Stored aggregate proofs, RESTART-RECOVERY.md table}

  > "Stored aggregate proofs | `AggregateStore::Read` on demand by ancestor identifier | `Read` checks file shape and size; acceptance paths verify the proof against derived inputs. An absent or unreadable copy can be re-sourced."

- [ ] #rr-ram-state-and-auxiliary {RAM state and auxiliary-store rule, RESTART-RECOVERY.md}

  > "The mempool, fork-choice candidate set and bridge snapshot cache are RAM state; their restart behavior is reconstruction or re-admission, not a durable-record reload. The transaction-location index and stored aggregates are auxiliary: their absence must not change consensus validity."

## node/specs/NODE-ORCHESTRATION.md — Components and ownership (§1)

- [ ] #no-scope-sequencing-invariants {Scope statement, NODE-ORCHESTRATION.md intro}

  > "This document specifies the sequencing and the invariants between subsystems; a violation can corrupt state or serve a wrong root even when every subsystem is individually correct."

- [ ] #no-o1-one-engine-csm-owned {Normative invariant O1, NODE-ORCHESTRATION.md §1}

  > "**O1 — one engine, CSM-owned.** All state-engine access is serialized behind the single chain lock (`::cs_main`). No component reads the engine except through the CSM under that lock."

- [ ] #no-o2-mempool-never-touches-engine {Normative invariant O2, NODE-ORCHESTRATION.md §1}

  > "**O2 — the mempool never touches the engine.** The mempool (`src/mempool/`) reads confirmed-state membership only through an injected oracle that the CSM backs; the engine stays private to the CSM and the read is serialized against the connect path."

- [ ] #no-o3-single-threaded-lifecycle {Normative invariant O3, NODE-ORCHESTRATION.md §1}

  > "**O3 — single-threaded lifecycle.** Startup and every connect run under `::cs_main`; one node per process."

- [ ] #no-one-engine-instance {Component definition, NODE-ORCHESTRATION.md §1}

  > "**State engine** — the durable SMT (`CSM-STATE-MACHINE.md` §6). A live node runs exactly one engine instance."

## node/specs/NODE-ORCHESTRATION.md — Startup sequence and recovery-to-live handoff (§2–§3)

- [ ] #no-startup-ordering-is-correctness {Startup ordering preamble, NODE-ORCHESTRATION.md §2}

  > "`Startup` runs the steps below in order, under `::cs_main`. The ordering constraints noted in steps 2, 4, 6 and 10 are correctness dependencies."

- [ ] #no-startup-step2-engine-first {Startup step 2, NODE-ORCHESTRATION.md §2}

  > "Build the state engine — its constructor crash-recovers to its last checkpoint (`CSM-STATE-MACHINE.md` §6, the recovered root = the persisted root). The engine MUST exist before the commit path, which captures it by reference."

- [ ] #no-startup-step4-body-repair {Startup step 4, NODE-ORCHESTRATION.md §2}

  > "Repair the body store: drop a torn or surplus trailing body record from a crash mid-append. This MUST run before any new body is appended and before recovery reads bodies."

- [ ] #no-startup-step5-reconcile-engine {Startup step 5, NODE-ORCHESTRATION.md §2}

  > "Reconcile the engine to the committed-tip pointer (`CSM-STATE-MACHINE.md` §6, the ±1 roll to `P`). An unrecoverable result (last resort) MUST abort startup."

- [ ] #no-startup-step6-torn-state {Startup step 6, NODE-ORCHESTRATION.md §2}

  > "Torn-state detection (`CSM-STATE-MACHINE.md` §6a). This MUST run after step 5, because it inspects the recovered state. The deep check runs when recovery performed a ±1 repair or on operator demand. A non-`Ok` verdict MUST abort startup, so the node never serves a possibly torn root. The check is skipped when recovery reports a fresh datadir (no committed checkpoint exists)."

- [ ] #no-startup-step7-8-csm-mempool-pow {Startup steps 7-8, NODE-ORCHESTRATION.md §2}

  > "Build the CSM and the mempool (the mempool's membership oracle is the CSM's confirmed-state lookup). [...] Select the proof-of-work mode (verify real PoW, or skip on a no-PoW regtest) before any block is connected or served."

- [ ] #no-startup-step10-sink-after-recovery {Startup step 10, NODE-ORCHESTRATION.md §2}

  > "Wire the commit sink into the CSM and route the CSM's fatal conditions to the halt path (§7). The sink MUST be wired only after recovery or bootstrap completes, so the first connect it sees is a live one."

- [ ] #no-startup-failure-no-serve {Startup failure rule, NODE-ORCHESTRATION.md §2}

  > "If any step fails irrecoverably (last-resort recovery, torn state, genesis init failure), `Startup` MUST return failure and the node MUST NOT begin serving."

- [ ] #no-rebuild-path-seed-fork-choice {Recovery-to-live rebuild path, NODE-ORCHESTRATION.md §3}

  > "**Rebuild path** (existing datadir): reconstruct the in-memory block index and active chain from the substrate, then seed the fork-choice state (tip candidates and best-header). Without the seed, a restarted node has a height but no best-header, and the next competing header violates the block-index invariant and breaks fork choice."

- [ ] #no-genesis-bootstrap-checkpoint {Genesis bootstrap rule, NODE-ORCHESTRATION.md §3}

  > "**Genesis bootstrap** (fresh datadir): initialize the genesis block, then checkpoint the engine in lockstep with the genesis tip pointer; the engine checkpoint precedes the pointer commit (`CSM-STATE-MACHINE.md` §7, checkpoint-before-pointer). Genesis carries no state, but its engine checkpoint MUST be written so the committed tip has a well-formed durable state; otherwise a restart recovers in sync at genesis over a store that the torn-state check reads as damaged."

- [ ] #no-handoff-postcondition {Recovery-to-live postcondition, NODE-ORCHESTRATION.md §3}

  > "Crash recovery restores the durable state — the engine to its checkpoint and the committed-tip pointer (`CSM-STATE-MACHINE.md` §6). Bringing up a live chain then requires reconstructing the in-memory chain state, which recovery does not do: [...] After this step the in-memory chain agrees with the durable tip, and the node is ready to connect blocks."

## node/specs/NODE-ORCHESTRATION.md — Block submission, payload reconstruction, reorg and halt (§4–§7)

- [ ] #no-submitblock-single-entry {Block submission entry rule, NODE-ORCHESTRATION.md §4}

  > "`SubmitBlock` is the single entry for accepting a block, from both the P2P layer and the submit RPC. It holds `::cs_main` across the whole connect."

- [ ] #no-height-from-parent {Block height derivation rule, NODE-ORCHESTRATION.md §4 step 3}

  > "Derive the block's height as parent height + 1. Height MUST be taken from the block's own parent, never from the active tip: a competing-fork block arriving during a reorg does not extend the tip, and a tip-relative height would mis-derive its effects and wrongly reject the heavier chain."

- [ ] #no-recompute-bindings-from-parent {Header/body binding recomputation, NODE-ORCHESTRATION.md §4 step 4}

  > "Recompute the header↔body/state bindings from the block's own parent and height, before acceptance, and reject a mismatch as consensus-invalid (the sender's fault): `payloadRoot` from the body (`src/tx` body codec; conformance `producer_body_kats.json`); and the state transition — `stateRoot`, `ringRoot`, `executionRoot`, and `bridgeRoot` — from the decoded body over (parent, height). These are the node's CheckBlock-equivalent gate, recomputed at the one point where both the parsed header and the full body are in hand."

- [ ] #no-pending-payload-keyed-by-hash {Pending payload registration, NODE-ORCHESTRATION.md §4 step 5}

  > "Register the block's `(body, effects)` as the pending payload keyed by block hash, so the commit that follows persists exactly the bytes whose roots were just verified."

- [ ] #no-outcome-classification {Outcome classification, NODE-ORCHESTRATION.md §4 step 7}

  > "Classify the outcome by the resulting state, not by a boolean: `SYSTEM_ERROR` — a local node fault (engine poison / I/O). Never a peer penalty. `INVALID` — consensus-invalid (header rejected, or the block marked failed by a bad signature/value/state mismatch). The sender's fault. `ORPHAN` — parent unknown (step 2). `CONNECTED` — accepted; if it moved the tip, the reorg choreography (§6) runs."

- [ ] #no-valid-non-tip-acceptance {Acceptance without tip move, NODE-ORCHESTRATION.md §4}

  > "A valid block that does not become the active tip is still a valid acceptance — it simply did not move the tip."

- [ ] #no-payload-reconstruction-from-body {Connect-payload reconstruction rule, NODE-ORCHESTRATION.md §5}

  > "On a reorg that re-connects an already-known block whose pending entry was consumed on its first connect, the cache misses. The node MUST then reconstruct the payload from the durable body, not default to an empty block: read the block's body from the body store (it is retained across a disconnect to the prune depth); decode it and re-derive the state transition from the block's own parent and height, as in §4.3/§4.4."

- [ ] #no-invariant-r1 {Invariant R1, NODE-ORCHESTRATION.md §5}

  > "**Invariant R1:** the reconstructed effects MUST reproduce the block's committed `stateRoot` — it is the same derivation that validated the block at submission, so re-execution from the durable body is exact. A block with no durable body re-executes to the empty default (a genuinely empty block). The durable body, never the consumed cache, is the source of truth for re-execution."

- [ ] #no-reorg-choreography {Reorg choreography phases, NODE-ORCHESTRATION.md §6}

  > "When a submission moves the tip, the node updates the mempool and the session index across the (possibly multi-block) tip change, in three ordered phases: collect the disconnected branch's transactions and unindex its blocks; `RemoveForBlock` and index each connected block; then re-accept the collected transactions. The phase order ensures that a transaction the new branch also mined fails re-acceptance and is dropped, while an orphaned one returns to the pool."

- [ ] #no-fatal-error-halt {Fatal-error halt rule, NODE-ORCHESTRATION.md §7}

  > "The CSM's unrecoverable conditions (engine poison, I/O failure, commit failure) are routed to a fatal-error notification that trips the same shutdown path as an external terminate signal. The node halts rather than continue on damaged state. A `SYSTEM_ERROR` block outcome (§4.7) is one such node fault and MUST NOT penalize the peer that relayed the block."

## node/specs/CSM-STATE-MACHINE.md — Conformance, persisted status and side-band sets (§Conformance, §1–§1b)

- [ ] #csm-code-spec-disagreement-is-defect {Conformance rule, CSM-STATE-MACHINE.md §Conformance}

  > "A behavior asserted here that no test exercises is unverified and MUST be treated as a requirement still to be pinned, not as established fact. Where this document and the code disagree, the discrepancy is a defect in one of them and MUST be resolved, not tolerated."

- [ ] #csm-disposition-three-parts {Normative rule, CSM-STATE-MACHINE.md §1}

  > "A block's disposition is the product of its persisted status, the transient side-band sets, and its derived body-resolution state. An implementation MUST represent all three; none alone is sufficient."

- [ ] #csm-failed-valid-subtree {Definition of `BLOCK_FAILED_VALID`, CSM-STATE-MACHINE.md §1a table}

  > "`BLOCK_FAILED_VALID` | condemned; invalid to every node. MUST be set on the block and every descendant."

- [ ] #csm-valid-scripts-meaning {Definition of `BLOCK_VALID_SCRIPTS` and reserved levels, CSM-STATE-MACHINE.md §1a table}

  > "`BLOCK_VALID_TRANSACTIONS` (3), `BLOCK_VALID_CHAIN` (4) | reserved; never stamped. Defined for upstream parity; `IsValid(TRANSACTIONS)` / `IsValid(CHAIN)` are satisfied transitively by a `SCRIPTS` block, never by a distinct stamped level" — "`BLOCK_VALID_SCRIPTS` | fully connected at least once: passed value, signatures, and `apply()==header.stateRoot`" — "`BLOCK_HAVE_DATA` | the body is durably stored"

- [ ] #csm-validity-ladder-ntx {Validity ladder rule, CSM-STATE-MACHINE.md §1a}

  > "The validity ladder is exactly `UNKNOWN → TREE → SCRIPTS`; no other level is stamped. The transaction count (`nTx`) is stamped by `ReceivedBlockTransactions` independently of the validity level and MUST NOT be treated as one — a counted but body-less block stays at `BLOCK_VALID_TREE`."

- [ ] #csm-scripts-persist-not-raised {`BLOCK_VALID_SCRIPTS` persistence and recovery rule, CSM-STATE-MACHINE.md §1a}

  > "`BLOCK_VALID_SCRIPTS` is the level at which a block MAY be served off the active chain. A block that reached this level MUST persist at it, so that recovery can distinguish a genuinely-connected block from a received-but-never-connected one; recovery MUST NOT raise a block to `BLOCK_VALID_SCRIPTS` that did not earn it."

- [ ] #csm-sideband-unlinked-strand {Side-band sets `m_blocks_unlinked` and `m_counted_bodyless_strand`, CSM-STATE-MACHINE.md §1b}

  > "`m_blocks_unlinked` (parent → child) | in-memory, persists within a run; not persisted, starts empty at restart | a block whose parent's body has not yet arrived, parked pending the gap" — "`m_counted_bodyless_strand` | in-memory, persists within a run; not persisted, starts empty at restart | children stranded because a counted-but-bodyless parent could not connect when they were selected"

- [ ] #csm-sideband-reconstruct-failed {Side-band set `m_reconstruct_failed`, CSM-STATE-MACHINE.md §1b}

  > "`m_reconstruct_failed` | in-memory, session-scoped: survives activations; erased per-block only by `ReconsiderBlock` (the parked-block rescue); dropped at restart | a block whose stored body did not reproduce its header"

- [ ] #csm-sideband-coverage-stalled-latched {Side-band sets `m_coverage_stalled` and `m_coverage_latched`, CSM-STATE-MACHINE.md §1b}

  > "`m_coverage_stalled` | in-memory, per-activation: cleared at the top of every `ActivateBestChain` | a block whose coverage flipped covered→uncovered during a reorg" — "`m_coverage_latched` | in-memory, session-scoped: populated on `ConnectTip` and seeded from the recovered active chain in `SeedCandidatesAfterRecovery` | a block that has already connected under the coverage gate; satisfies `PassesCoverageGate` without re-querying the live gate so a mid-reorg verifier outage never strands below the prior tip (invariant 2)"

- [ ] #csm-sideband-admission-matched {Side-band set `m_admission_matched`, CSM-STATE-MACHINE.md §1b}

  > "`m_admission_matched` | in-memory, session-scoped: dropped at restart | a block whose parent-relative roots (`execRoot`/`ringRoot`/`baseFee`) the selection-time admission verdict confirmed MATCH; a positive memo so the `FindMostWorkCandidate` walk does not re-derive an already-cleared block each pass. Only MATCH is memoized (terminal for a block's lifetime); a non-MATCH verdict is recomputed each pass so a repaired or newly-available body re-clears without a restart"

## node/specs/CSM-STATE-MACHINE.md — Body resolution and candidate admission (§1c)

- [ ] #csm-body-resolution-states {Body resolution definition, CSM-STATE-MACHINE.md §1c}

  > "The implementation MUST derive a single body-resolution state per block — the four states are mutually exclusive, evaluated as a first-match precedence chain `Pending` > `Durable` > `CountedBodyless` > `Absent` — and MUST make connectability a function of it alone, as in the table below." — "`Pending` | a staged pending payload exists (mint path, body in hand) | yes; `Durable` | `BLOCK_HAVE_DATA` (on-disk body) | yes; `CountedBodyless` | `HaveNumChainTxs()` (`m_chain_tx_count != 0`) but neither of the above | no; `Absent` | none of the above (header only, or `nTx` stamped but not yet chain-counted) | no"

- [ ] #csm-body-resolution-rationale {Explanatory passage on body resolution, CSM-STATE-MACHINE.md §1c}

  > "`Pending` outranks `Durable` so that a just-staged mint payload is used directly rather than read back from disk; a block carrying both a staged payload and `BLOCK_HAVE_DATA` resolves `Pending`. `CountedBodyless` keys on `HaveNumChainTxs()` (the propagated cumulative count), not on `nTx`. [...] A *body-first orphan* parked in `m_blocks_unlinked` has its own body written (`BLOCK_HAVE_DATA`) but no propagated count (its parent's is missing); it resolves `Durable` (it is connectable; only its ancestry is not). The `Absent` case is a block whose body write was torn — `nTx` stamped but `BLOCK_HAVE_DATA` never set — which has neither a durable nor a pending body."

- [ ] #csm-candidate-door-and-bypasses {Candidate admission and bypass paths, CSM-STATE-MACHINE.md §1c}

  > "The normal door (`TryAddBlockIndexCandidate`) gates three things: the own body (`Absent`/`CountedBodyless` is refused), the coverage predicate (invariant 7; §4 `ABORT_UNCOVERED`), and work ≥ the current tip. [...] Some re-add paths bypass the door by calling `AddTipCandidate` directly: the reorg old-tip re-add, recovery's leaf-scan, the parent after an `InvalidateBlock` disconnect, the parent after a FAILED-tip rollback, and genesis at `Initialize`. (`InvalidateBlock`'s re-add of the *fork* candidates uses the door, `TryAddBlockIndexCandidate`, so the live gates re-apply.) A body-less block can thus enter the set via a bypass, so ancestry connectability is enforced at selection (the missing-data walk + re-park), with `ConnectTip`'s `HasConnectableBody` guard as the own-body backstop at connect — never as a verdict. Because of the bypass paths, the `CheckBlockIndex` completeness check MUST NOT assert that every candidate is connectable."

- [ ] #csm-admission-verdict-select-only-match {Parent-relative root admission rule, CSM-STATE-MACHINE.md §1c}

  > "Because every insertion door, bypasses included, funnels into `FindMostWorkCandidate`, the block's parent-relative consensus roots (`executionRoot`, `ringRoot`, `baseFee`) are verified there too, at selection, before the block is ever chosen: a lazy per-block verdict `{MATCH, TORN, LIE, DEFER}` [...] computed the first time selection considers a block and memoized in `m_admission_matched`. It re-derives those three roots from the block's body and its authenticated ancestry (`DeriveV9Transition` + `RequiredBaseFee`) and compares them to the header without committing. It does not check `stateRoot`, which needs the parent coin-state positioned at the parent, i.e. connect. Selection MUST NOT select any block whose verdict is not MATCH (it can never connect as-is), so an unconnectable heavier leaf is refused before the tip is unwound toward it, rather than being selected and then parked at connect."

- [ ] #csm-admission-nonmatch-retained {Non-MATCH retention rule, CSM-STATE-MACHINE.md §1c}

  > "A non-MATCH candidate MUST be retained in the candidate set and merely skipped for the current selection pass (a pass-local skip, never a candidate-set removal). Removing it would strand a possibly-valid heavier branch (no re-park covers a verdict drop, and a later plain `ActivateBestChain` cannot retry a candidate no longer in the set) and trip `CheckBlockIndex`'s fork-choice-stall assert (which requires a heavier connectable block to be present). A non-MATCH verdict is never memoized, so the next activation re-evaluates it and connects the branch once the cause clears, with no resubmission. The drop polarity is the same as the connect-time park (§4): a non-MATCH block is dropped from selection, never condemned (`BLOCK_FAILED_VALID`) from the verdict."

- [ ] #csm-admission-verdict-definitions {Definitions of MATCH/LIE/TORN/DEFER, CSM-STATE-MACHINE.md §1c}

  > "The four verdicts: MATCH = the three roots re-derive to the header (eligible; memoized); LIE = `payloadRoot` matches and every consumed ancestor body authenticates, yet a PoW-committed root misses (a lying header, still only dropped); TORN = this block's stored body does not reproduce its own header (a wrong or torn local body); DEFER = an ancestor body the derivation needs is not usable yet. The TORN-vs-LIE split rests on authenticated ancestry: the verdict re-checks each maturity-window ancestor body's `payloadRoot` against its own header, so a present-but-wrong ancestor yields TORN/DEFER (our fault) and can never mis-condemn an honest child as LIE. Ancestor availability splits by the ancestor's `BLOCK_HAVE_DATA`: a merely absent ancestor DEFERs silently (normal out-of-order arrival); a corrupt local ancestor (flag set yet unreadable) DEFERs too but emits a throttled warning — retry-friendly, not a node halt (the unrecoverable disconnect-through-corruption case still halts at `DisconnectTip`). The connect-time reconstruct check (§4) remains the backstop for a body that rots between a MATCH verdict and connect, and it is where `stateRoot` is checked."

## node/specs/CSM-STATE-MACHINE.md — Events and disposition polarity (§2–§3)

- [ ] #csm-events-table {Event entry points, CSM-STATE-MACHINE.md §2}

  > "receive header | `AcceptBlockHeader`; receive body | `ReceivedBlockTransactions`; select | `FindMostWorkCandidate`; connect | `ConnectTip` → sink `OnConnect` → `BlockCommit::Connect`; disconnect | `DisconnectTip` → sink `OnDisconnect`; invalidate | `InvalidateBlock`; reconsider | `ReconsiderBlock`; coverage advance | `ReconsiderCoverage`; restart | `RebuildBlockTreeFromSubstrate` + `SeedCandidatesAfterRecovery`"

- [ ] #csm-mutators-require-activate {Re-activation obligation, CSM-STATE-MACHINE.md §2}

  > "`InvalidateBlock`, `ReconsiderBlock`, and `ReconsiderCoverage` mutate index and/or side-band state (e.g. `ReconsiderBlock` also clears the block from `m_reconstruct_failed`, which is not index state) but MUST NOT be relied upon to re-activate. A caller that invokes any of them MUST subsequently run `ActivateBestChain`; the node-level wrappers do this."

- [ ] #csm-polarity-three-classes {Disposition polarity rule, CSM-STATE-MACHINE.md §3}

  > "The CSM MUST classify every non-success connect outcome into exactly one of three polarities, and MUST act according to that polarity"

- [ ] #csm-polarity-block-invalid {Block-invalid polarity, CSM-STATE-MACHINE.md §3 item 1}

  > "**Block-invalid.** The block is invalid to every node (bad structure, signature, value rule, tx-expiry, bridge root, or a state-root mismatch with the local state proven sound). The CSM MUST mark the block and its subtree `BLOCK_FAILED_VALID`, and MUST punish the originating peer where one exists (the P2P receive path). The mint and RPC paths have no peer to punish; the durable condemnation still applies."

- [ ] #csm-polarity-local-fault {Local-fault polarity, CSM-STATE-MACHINE.md §3 item 2}

  > "**Local-fault.** The failure is attributable to local storage, engine, or configuration, not to the block (a torn body read, a coin-state I/O fault, a failed in-memory revert, a required verifier unavailable). The CSM MUST NOT condemn the block and MUST NOT punish the peer. It MUST either halt (recovering durable state to its last checkpoint first) or park the block for later re-evaluation. Condemnation is durable and propagates to the subtree; condemning on a local fault therefore permanently rejects a valid chain, and MUST NOT occur."

- [ ] #csm-polarity-not-yet-available {Not-yet-available polarity, CSM-STATE-MACHINE.md §3 item 3}

  > "**Not-yet-available.** The block may be valid, but a transient prerequisite is missing (an aggregate not yet produced, a body not yet arrived, a verifier mid-operation). The CSM MUST withhold the block without condemning it, and MUST re-evaluate it when the prerequisite arrives. Coverage and body availability are live predicates that MAY change from available to unavailable and back; the CSM MUST treat them as availability state, never as a verdict on the block."

- [ ] #csm-disambiguation-deep-check {Disambiguation requirement, CSM-STATE-MACHINE.md §3}

  > "**Disambiguation requirement.** When a connect outcome could be either block-invalid or local-fault, the CSM MUST NOT condemn until it has established that the local state is sound. Specifically, before condemning on a value-rule or state-root failure, the CSM MUST run a deep coin-state consistency check at least once per process; if that check fails, the outcome MUST be treated as local-fault (halt), not block-invalid."

- [ ] #csm-deep-check-memo-stale-window {Scope of the deep check and stale-pass window, CSM-STATE-MACHINE.md §3}

  > "The deep check is `O(live coins)`, so running it on every condemnation would let an attacker force repeated full scans by streaming crafted bad-`stateRoot` blocks. It is therefore memoized for the process: once the coin state verifies clean, later condemnations trust that result. This leaves a stale-pass window: if the coin state corrupts after a passing check, a subsequent value/state-root failure on an honest block is condemned on a stale result. Ordinary mid-run corruption surfaces on read as `COINSTATE_ERR` (its own local-fault → halt path), and startup corruption is caught by the deep fsck only when recovery performed a ±1 repair (or `-checkstatedb` is set; see §6a). An unclean shutdown that lands in-sync (coin state already equals the committed tip) performs no repair and skips the fsck, so a corruption present in that window is caught only by `-checkstatedb`. [...] An implementation MAY tighten the bound by resetting the memo on any detected fault (so the next condemnation re-verifies), but MUST NOT make the check unconditional per condemnation, which reopens the DoS."

## node/specs/CSM-STATE-MACHINE.md — Connect disposition table (§4)

- [ ] #csm-sink-single-authority {Single authority for condemn-vs-poison verdict, CSM-STATE-MACHINE.md §4}

  > "The single authority for the condemn-versus-poison verdict is the sink's `CommitResult → Result` mapping (§8); `BlockCommit` does not decide disposition, it reports evidence. On a plain `STATE_MISMATCH` (`apply != stateRoot`, and the in-memory revert succeeded) the engine is still functional, so the cause is ambiguous; the sink resolves it by running the deep soundness check. `STATE_MISMATCH_POISONED` is the same mismatch whose revert then failed. A well-formed revert of the journal `Apply` just emitted cannot fail unless the engine itself is broken, so this is a fast-path engine-fault signal, not an independent verdict: it tells the sink the fault is already known to be local, and the sink maps it straight to `ENGINE_POISONED`."

- [ ] #csm-commitresult-mapping-table {Required `CommitResult` → sink `Result` → `ConnectStatus` mapping, CSM-STATE-MACHINE.md §4 table}

  > "`OK` | success | `COMMITTED` | `CONNECTED` (advance tip; raise `BLOCK_VALID_SCRIPTS`); `STRUCTURE_FAIL` / `SIGNATURE_FAIL` / `EXPIRED_FAIL` | block-invalid | `REJECT_INVALID` | `INVALID`; `BRIDGE_MISMATCH` | block-invalid iff local bridge sound | `REJECT_INVALID`; `ENGINE_POISONED` if the bridge check fails | `INVALID` / `FATAL`; `COINSTATE_REJECTED` / `VALUE_FAIL` / `STATE_MISMATCH` | block-invalid iff local state sound | `REJECT_INVALID`; `ENGINE_POISONED` if the self-check fails | `INVALID` / `FATAL`; `STATE_MISMATCH_POISONED` / `COINSTATE_ERR` / `RELEASE_VERIFY_UNAVAILABLE` | local-fault | `ENGINE_POISONED` | `FATAL`; `BODY_WRITE_FAIL` | local-fault (C1 blk*.dat append/fsync failed — disk full / I/O) | `ENGINE_POISONED` | `FATAL`; `DB_WRITE_FAIL` | local-fault (a leveldb durable write on C2/C4/C5 threw) | `ENGINE_POISONED` | `FATAL`; `JOURNAL_MISSING` | local-fault (disconnect: journal absent within depth D) | `ENGINE_POISONED` | `FATAL`"

- [ ] #csm-io-faults-never-verdict-exhaustive-switch {I/O faults rule and exhaustive switch, CSM-STATE-MACHINE.md §4}

  > "`BODY_WRITE_FAIL`, `DB_WRITE_FAIL`, and `JOURNAL_MISSING` are local disk/I/O faults, never a verdict on the block. The sink's `CommitResult → Result` switch is exhaustive with no `default:`, and is compiled with `-Werror=switch` (a missing case is otherwise only a warning), so a newly-added `CommitResult` fails the build rather than silently taking a punish polarity. `RELEASE_VERIFY_UNAVAILABLE` is always `ENGINE_POISONED` (halt): the node does not skip-and-connect an unbacked mint, and there is no runtime degrade path"

- [ ] #csm-ws-checkpoint-miss {Weak-subjectivity checkpoint miss disposition, CSM-STATE-MACHINE.md §4}

  > "**Weak-subjectivity checkpoint miss** (an installed `anchor_checkpoint_gate_` rejects the block — `root_at(H0) != R0` at the anchored floor height): `ConnectTip` MUST return `INVALID` (block-invalid). Dormant unless a checkpoint ships; when one does, it fires before the commit sink runs."

- [ ] #csm-bodyless-connecttip-fatal {Body-less block at `ConnectTip`, CSM-STATE-MACHINE.md §4}

  > "**Body-less block reaching `ConnectTip`** (a candidate with no connectable body slipped past selection): the own-body backstop MUST return `FATAL`. This is a should-not-happen guard against programmer error, not a verdict on the block, and never a condemn. ⚠ No test drives a body-less block through selection to `ConnectTip`"

- [ ] #csm-reconstruct-failure-park {Reconstruct failure disposition, CSM-STATE-MACHINE.md §4}

  > "**Reconstruct failure** (the stored body did not reproduce the header): the sink MUST return `BODY_MISMATCH` and `ConnectTip` MUST return `ABORT_BODY_MISMATCH`, recording the block in `m_reconstruct_failed`. The block MUST NOT be condemned. A torn *local* body is a different failure from a body that reads cleanly and does not reproduce the header: the read fault is classified a local I/O fault, `OnConnect` returns `ENGINE_POISONED` rather than `BODY_MISMATCH`, and the outcome MUST therefore be `FATAL`. The two are mutually exclusive at the sink: `ConnectTip` decides from the sink's result alone and consults no fatal latch, because a process-global latch would let a prior, unrelated fatal turn an honest block's verdict fatal."

- [ ] #csm-content-hash-not-header-binding {What reaches the reconstruct park, CSM-STATE-MACHINE.md §4}

  > "The body store content-hashes every body read (`ReadBody` verifies a trailing `sha256(body)` written beside the record [...]). A bit-rotted or crash-torn record therefore fails the read → fatal error (→ `FATAL`, halt), never a silent wrong-bytes read. But that hash is record self-integrity, not a binding to the header's `payloadRoot`: it proves the bytes match the hash next to them, not that they are the body this index entry committed to. A content-hash-valid read can still be the wrong object: a rotted `nFile`/`nDataPos` or a substituted well-framed record points this block (or an ancestor) at a different, hash-valid body. `DeriveCheckedEffects` re-checks this block's `payloadRoot` first, then `ringRoot`/`execRoot`, then `baseFee`, but does not re-check the parent's or the ancestors' `payloadRoot`."

- [ ] #csm-no-condemn-unbound-body {Normative no-condemn rule for unbound bodies, CSM-STATE-MACHINE.md §4}

  > "A `BODY_MISMATCH` park therefore covers three shapes: (a) a lying header [...]; (b) a wrong ancestor or parent object [...]; (c) a wrong own object [...]. Only (a) is invalid; (b) and (c) are local faults over an honest block. A conforming implementation MUST NOT condemn at the reconstruct/connect step a block whose body, and every ancestor or parent body its derivation reads, it has not proven bound to the committed `payloadRoot`. This MUST NOT applies to the connect step only; the receipt path is described below. Isolating (a) requires a per-input `payloadRoot` re-check; the content hash does not provide it, so it MUST NOT be used as grounds for mapping `BODY_MISMATCH` to `BLOCK_FAILED_VALID`."

- [ ] #csm-known-limitation-receipt-condemn {Known limitation (receipt path), CSM-STATE-MACHINE.md §4}

  > "**Known limitation (receipt path).** When the parent is already counted, `SubmitBlock` derives `ringRoot`/`execRoot` (`DeriveV9Transition`, reading ancestor bodies through the same content-hash-only path) and durably marks the block `BLOCK_FAILED_VALID` on a mismatch, without re-checking ancestor `payloadRoot`s. After a restart (session cache empty), a content-hash-valid but wrong ancestor record (case (b)) can therefore cause an honest block to be condemned at receipt. This does not conform to the connect-time rule above. It requires local record corruption and in-order arrival (out-of-order arrival parks instead), is bounded by proof of work, and is cleared by restart."

- [ ] #csm-uncovered-withheld {Uncovered disposition, CSM-STATE-MACHINE.md §4}

  > "**Uncovered** (the coverage predicate is false): `ConnectTip` MUST return `ABORT_UNCOVERED`. The block MUST be withheld and MUST NOT be condemned."

- [ ] #csm-connectstatus-actions {Required `ActivateBestChain` actions per `ConnectStatus`, CSM-STATE-MACHINE.md §4 table}

  > "`CONNECTED` | continue the connect loop; `INVALID` | mark the block + subtree `BLOCK_FAILED_VALID`, then re-find the next-best chain; `ABORT_BODY_MISMATCH` | drop the reconstruct-failed block from selection and reconnect the best remaining chain; `ABORT_UNCOVERED` (after a disconnect) | record the block coverage-stalled, then re-select within the same activation (see note) so the best covered chain wins; `ABORT_UNCOVERED` (linear extension) | leave the tip at the connected prefix (a *deferred halt*; see note); `FATAL` | emit a fatal error and halt"

- [ ] #csm-selection-frontruns-body-mismatch {Selection front-running rationale, CSM-STATE-MACHINE.md §4}

  > "The selection-time admission verdict re-derives `execRoot`/`ringRoot`/`baseFee` and drops a non-MATCH block before it is chosen, so in the common case a lying or torn block never reaches `ConnectTip`. The reconstruct check remains the backstop, for a body that rots between the MATCH verdict and connect, and because it is the sole site of the `stateRoot` check. The polarity is identical either way: dropped or parked, never condemned."

- [ ] #csm-deferred-halt {Deferred halt definition, CSM-STATE-MACHINE.md §4}

  > "**A deferred halt is a forward-progress stop, not a process halt.** On a linear `ABORT_UNCOVERED` the chain stops advancing at its last covered block: the tip stays valid and the node keeps running, serving and relaying that tip. The chain cannot extend past `AGG_LAG` without an aggregate. Nothing escalates this to `FATAL` [...]. It is cleared by availability alone: when the awaited aggregate lands, `ReconsiderCoverage` re-admits the withheld blocks and the next activation advances the tip."

- [ ] #csm-retry-within-activation {Retry semantics for coverage stall, CSM-STATE-MACHINE.md §4}

  > "**Retry means re-select within the current `ActivateBestChain`, not re-enter it.** `m_coverage_stalled` is cleared exactly once, at the top of `ActivateBestChain`, before the activation loop begins — not once per retry. The `ABORT_UNCOVERED`-after-disconnect action MUST loop back to candidate selection (`FindMostWorkCandidate`) inside the same activation, where the just-recorded coverage-stall entry is still live, so the uncovered branch is dropped and the previous tip reconnects. An implementation that instead re-entered `ActivateBestChain` for the retry would re-run the top-of-function clear, lose the record, reselect the same uncovered branch, and livelock; that reading is non-conforming. The recorded entry survives only to the end of the current activation; the next activation clears it and re-admits the branch, so once its aggregate lands it is retried."

## node/specs/CSM-STATE-MACHINE.md — Non-connect event dispositions (§4a)

- [ ] #csm-receive-header-no-condemn {Receive-header layer rule, CSM-STATE-MACHINE.md §4a}

  > "A receive-time rejection is a distinct layer from the §3 connect polarities: §3 classifies connect outcomes, and at receive no index entry exists yet (except the duplicate short-circuit), so a receive rejection never condemns anything. A rejection MAY carry a peer penalty, and that penalty is one of two kinds, which MUST NOT be conflated."

- [ ] #csm-header-noncanonical-null-id {Receive-header step 1, CSM-STATE-MACHINE.md §4a}

  > "A non-canonical header (one whose derived id is the null id) MUST be rejected (`high-hash`), before the id is used as a lookup key. *(block-invalid.)*"

- [ ] #csm-header-duplicate-shortcircuit {Receive-header step 2, CSM-STATE-MACHINE.md §4a}

  > "A hash already indexed MUST short-circuit: if the existing entry has failed (`IdxFailed` = `BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD`, the same gate as step 6; `BLOCK_FAILED_CHILD` is never written, so the behavior equals `BLOCK_FAILED_VALID`), reject it as cached-invalid (punish outbound peers only, spare inbound); otherwise return the existing entry unchanged. *(block-invalid.)*"

- [ ] #csm-header-pow-genesis {Receive-header steps 3-4, CSM-STATE-MACHINE.md §4a}

  > "Proof of work MUST be re-checked; failure rejects (`high-hash`). *(block-invalid.)* [...] A header claiming to be genesis MUST be rejected — genesis enters only via `Initialize`."

- [ ] #csm-header-unknown-parent {Receive-header step 5, CSM-STATE-MACHINE.md §4a}

  > "An unknown parent MUST be rejected (`prev-blk-not-found`): the block cannot be connected or validated without it. This is not a verdict that the block is invalid (it may be valid to a peer holding the parent), and no index entry is created, so nothing is condemned."

- [ ] #csm-header-failed-parent-descendants {Receive-header step 6 and descendant-failure derivation, CSM-STATE-MACHINE.md §4a}

  > "A parent that has failed MUST be rejected (`bad-prevblk`); no index entry is created. *(block-invalid: the invalidity is inherited and universal.)* The gate is `IdxFailed` (`BLOCK_FAILED_VALID` or `BLOCK_FAILED_CHILD`), so a parent that is itself a failed descendant is refused too [...]. This is why §1a's \"every descendant\" rule needs no separate stamping pass for headers that arrive after their ancestor is condemned: they are refused entry, so an unstamped descendant is never admitted. Descendants already indexed at condemnation time are stamped by `invalidate` (below); on restart the flag is re-derived from the persisted parent's status during tree reconstruction."

- [ ] #csm-header-contextual {Receive-header step 7 and admission result, CSM-STATE-MACHINE.md §4a}

  > "Contextual header checks MUST pass. Difficulty is deterministic from the parent chain (*block-invalid* on mismatch); a timestamp at or below the parent's median-time-past is *block-invalid*, but a timestamp too far in the future is the not-necessarily-invalid class (it may become valid as clocks advance) and is not penalized. [...] A header surviving every step is admitted as a body-less `BLOCK_VALID_TREE` index entry."

- [ ] #csm-receive-body-bookkeeping {Receive-body disposition, CSM-STATE-MACHINE.md §4a}

  > "**receive body (`ReceivedBlockTransactions`).** This event is bookkeeping and admission only; it performs no body-vs-header validation, and it MUST NOT mark any block failed. The body's structural binding to the header — `payloadRoot` [...] — MUST already have been verified by the receive caller (`SubmitBlock`), which rejects a mismatch as block-invalid before this event is reached, so a body that does not match its own header never arrives here. [...] Given a bound body, this event MUST: record `nTx`; then, if the block's whole ancestry has data, propagate the cumulative transaction count and admit the block together with every body-first descendant parked waiting on it; otherwise park the block under its still-data-less parent, to be admitted when the gap fills."

- [ ] #csm-disconnect-local-fault-only {Disconnect disposition, CSM-STATE-MACHINE.md §4a}

  > "**disconnect (`DisconnectTip` → sink `OnDisconnect`).** Every disconnect failure is local-fault: the block was already validated when it connected, so no disconnect outcome is ever a consensus verdict, and none MUST condemn a block or punish a peer. The sink maps any non-OK commit result to `ENGINE_POISONED`. The one exception, a null parent returning `REJECT_INVALID`, is unreachable: `DisconnectTip` never disconnects genesis (it asserts a parent), and the outcome is a halt regardless."

- [ ] #csm-disconnect-bridge-rebuild-to-parent {Missing bridge-rewind snapshot rule, CSM-STATE-MACHINE.md §4a}

  > "A missing bridge-rewind snapshot (a reorg deeper than the snapshot depth, or across a restart) MUST be recovered by rebuilding the bridge to the *parent* — fail-closed against the parent's committed `bridgeRoot` — or, if that cannot reproduce it, `ENGINE_POISONED`. `DisconnectTip` returning failure MUST raise a fatal error and halt after recovering durable state to its last checkpoint."

- [ ] #csm-invalidate-disposition {Invalidate disposition, CSM-STATE-MACHINE.md §4a}

  > "**invalidate (`InvalidateBlock`).** First refuses to invalidate a block at or below the finality floor (that history is anchor-final; invalidating it would wedge the node — the manual analogue of the reorg refusal of invariant 9). It then stamps the target block `BLOCK_FAILED_VALID` durable-first, before moving the tip, records the best-invalid tip, and disconnects the now-failed tip itself, down to the nearest non-failed ancestor, re-admitting the exposed fork candidates via the door (`TryAddBlockIndexCandidate`). The descendant subtree is also marked `BLOCK_FAILED_VALID` (this is the pass that condemns already-indexed descendants), but only in memory, after the disconnect; the descendants' durability is re-derived on restart from the persisted parent's failed status (§6), not written per descendant here. The durable-first-before-tip guarantee is therefore the target's alone. It MUST NOT re-activate; per §2 the caller (the RPC wrapper) then runs `ActivateBestChain` to re-find the next-best chain [...]. The disconnect is `InvalidateBlock`'s, not `ActivateBestChain`'s."

- [ ] #csm-reconsider-disposition {Reconsider disposition, CSM-STATE-MACHINE.md §4a}

  > "**reconsider (`ReconsiderBlock`).** MUST clear `BLOCK_FAILED_VALID` from the target, its subtree, and its failed ancestors (a `reconsiderblock` un-fails the whole failed lineage, matching upstream's `ResetBlockFailureFlags`), and re-admit the newly eligible blocks as candidates. It also erases the reconsidered subtree and ancestry from `m_reconstruct_failed`, the one path that clears that session set, so a `BODY_MISMATCH`-parked block (which carries no FAILED bit, and which nothing else un-parks) gets a fresh connect attempt, typically after the operator re-fetched a torn body. Like `invalidate`, it MUST NOT be relied on to re-activate."

## node/specs/CSM-STATE-MACHINE.md — Invariants (§5)

- [ ] #csm-invariants-quiescent-scope {Scope of invariants, CSM-STATE-MACHINE.md §5 preamble}

  > "The following MUST hold in every quiescent state: every state outside an in-flight commit or disconnect (§7), and every state after restart recovery has completed (§6, §6a). They are not required to hold at the intermediate durable points within a commit: the ordered writes of §7 pass transiently through crash-reachable states in which, for example, the checkpointed coin-state root is one block ahead of the committed tip pointer (a C4→C5 crash window). Recovery reconciles every such state back to a quiescent one before the node serves (§6a); an implementation that leaves a quiescent state violating any invariant is non-conforming even if the mappings in §4 are satisfied."

- [ ] #csm-inv1-candidate-completeness {Invariant 1, CSM-STATE-MACHINE.md §5}

  > "**Candidate completeness.** Every block that is fully connectable (own body and whole ancestry to genesis bodied), available (covered, and parked neither as reconstruct-failed nor coverage-stalled), forking at or above the finality floor (invariant 9), and carrying at least as much work as the active tip MUST be in the candidate set. A block failing any of these (a body-less ancestor, uncovered, reconstruct-parked, coverage-stalled, or below the floor) is legitimately absent; `CheckBlockIndex` exempts exactly those cases. The demand is only that no available, connectable, ≥-tip block is silently missing, which would stall fork choice."

- [ ] #csm-inv2-best-chain-tip {Invariant 2, CSM-STATE-MACHINE.md §5}

  > "**Best-chain tip.** The active tip MUST be the chain of maximum cumulative work among chains that are fully bodied, not failed, covered, and above the finality floor. Here \"covered\" is latched at connect: coverage is a forward gate (invariant 7), so a block that connected while covered counts as covered for this invariant thereafter, even if the aggregate's live verdict later flaps to uncovered. Coverage withholds extending past the covered prefix (the deferred halt, §4 `ABORT_UNCOVERED`); it never retreats an already-connected tip, so an uncovered-live tip that connected covered does not violate this invariant."

- [ ] #csm-inv3-engine-tracks-tip {Invariant 3, CSM-STATE-MACHINE.md §5}

  > "**Engine tracks tip.** The durable coin-state root MUST equal the active tip's committed `stateRoot`."

- [ ] #csm-inv4-no-tip-on-failed {Invariant 4, CSM-STATE-MACHINE.md §5}

  > "**No tip on a failed subtree.** The active tip MUST NOT lie within a `BLOCK_FAILED_VALID` subtree."

- [ ] #csm-inv5-connectability-gate {Invariant 5, CSM-STATE-MACHINE.md §5}

  > "**Connectability gate.** A block MUST NOT be *connected* while any ancestor is not connectable. (Candidate membership is not gated on ancestry connectability; the normal admission door does gate the block's own body, and re-add paths may bypass even that; see §1c.)"

- [ ] #csm-inv6-cumulative-count {Invariant 6, CSM-STATE-MACHINE.md §5}

  > "**Cumulative-count integrity.** A block's cumulative transaction count MUST be either unset or exactly the sum of its own and its parent's counts. A stale value indicates upstream corruption of the count and MUST be handled as a local integrity fault (§3 local-fault): the implementation MUST halt and MUST NOT condemn the block or punish a peer. This implementation enforces it with a consistency assertion (an abort; assertions are on in production), which is a fail-fast halt, never a block verdict."

- [ ] #csm-inv7-availability-not-verdict {Invariant 7, CSM-STATE-MACHINE.md §5}

  > "**Availability is not a verdict.** Coverage and body availability MAY transition available→unavailable and back. A transition to unavailable MUST NOT condemn a block."

- [ ] #csm-inv8-bridge-derived-cache {Invariant 8, CSM-STATE-MACHINE.md §5}

  > "**Bridge as derived cache.** The bridge reserve is a function of the active chain: it MUST rewind when a crediting block leaves the active chain, re-apply when it returns, and be reconstructable from the chain on restart."

- [ ] #csm-inv9-finality-floor {Invariant 9, CSM-STATE-MACHINE.md §5}

  > "**Finality floor.** A reorganization whose fork point is at or below the anchored finality floor MUST be refused, even if the competing chain carries more work. The best valid chain forking above the floor MUST still be adopted."

- [ ] #csm-inv10-order-independence {Invariant 10, CSM-STATE-MACHINE.md §5}

  > "**Order independence (distinct work).** For a set of inputs whose fully-connectable chains carry pairwise distinct cumulative work, the settled tip MUST be independent of the order in which blocks, headers, and bodies arrive. Chains of equal cumulative work are exempt: they resolve first-seen (invariant 11) [...]. Restart convergence is a separate, stronger guarantee that holds unconditionally: recovery reloads the persisted tip (§6) and stickiness rejects equal-work siblings, so a node re-settles on the exact tip it held before restart."

- [ ] #csm-inv11-equal-work-stickiness {Invariant 11, CSM-STATE-MACHINE.md §5}

  > "**Equal-work stickiness — among eligible candidates, while the tip stays eligible.** *Eligible* here means fully bodied, not failed, and above the finality floor: the invariant-2 predicate minus coverage. [...] While the current tip is eligible, the active tip MUST NOT switch to another eligible candidate carrying less than or equal cumulative work; a switch between eligible candidates requires strictly greater work. [...] It is not a prohibition on required reorgs: when the current tip becomes ineligible — condemned by InvalidateBlock or otherwise marked into a `BLOCK_FAILED_VALID` subtree (invariants 2, 4) — the CSM MUST re-find the best remaining eligible chain per invariant 2 and adopt it, even if it carries strictly less work than the now-ineligible former tip. Coverage and body availability are handled by invariant 7, not here: losing coverage never retreats an already-connected tip, and a coverage flip encountered mid-reorg reconnects the prior tip (equal or greater work) rather than dropping to a lighter chain"

## node/specs/CSM-STATE-MACHINE.md — Restart recovery and partial-commit recovery (§6–§6a)

- [ ] #csm-restart-reconstruct-tree-verbatim {Restart recovery preamble, CSM-STATE-MACHINE.md §6}

  > "On restart the implementation MUST reconstruct the full block tree from durable storage and MUST restore each block's persisted status verbatim."

- [ ] #csm-restart-scripts-level {Restart: `BLOCK_VALID_SCRIPTS` restoration, CSM-STATE-MACHINE.md §6}

  > "A block persisted at `BLOCK_VALID_SCRIPTS` MUST be restored at that level; recovery MUST NOT raise other blocks to it. Consequently a received-but-never-connected block MUST return below `BLOCK_VALID_SCRIPTS` and MUST NOT be served off-chain."

- [ ] #csm-restart-failed-marks {Restart: failed marks, CSM-STATE-MACHINE.md §6}

  > "Durable `BLOCK_FAILED_VALID` marks MUST be restored (re-deriving descendant marks from the persisted fork root), so a condemned chain remains condemned across restart."

- [ ] #csm-restart-sidebands-empty {Restart: side-band sets start empty, CSM-STATE-MACHINE.md §6}

  > "All four in-memory side-band sets of §1b — `m_reconstruct_failed`, `m_coverage_stalled`, `m_blocks_unlinked`, and `m_counted_bodyless_strand` — are unserialized maps of live block-index pointers; they MUST start empty on restart and MUST NOT be assumed to survive it (nor may pending payloads or header-only blocks with no durable body). Recovery does not rebuild the two body-first-orphan sets [...], and correctness MUST NOT depend on their being rebuilt: candidate re-seeding scans every non-failed leaf of the reconstructed tree, and `select` (`FindMostWorkCandidate`) independently withholds any candidate whose ancestry still lacks a durable body [...]. Any block whose situation cannot yet be resolved MUST be re-evaluated from scratch. ⚠ No test shows that the four sets start empty."

- [ ] #csm-restart-bridge-reconstructable {Restart: bridge state reconstructable, CSM-STATE-MACHINE.md §6}

  > "The bridge state MUST be reconstructable from the recovered active chain; a stale or missing derived bridge file MUST NOT be fatal."

- [ ] #csm-restart-reload-committed-tip {Restart: reload committed tip pointer, CSM-STATE-MACHINE.md §6}

  > "The implementation MUST reload the committed tip pointer (the durable pointer written in the C5 batch, §7) as the starting active tip, and MUST reconcile the coin state to it per §6a. Invariant 10's restart-convergence guarantee depends on this reload: a node re-settles on the exact tip it committed."

- [ ] #csm-restart-rollback-failed-tip {Restart: roll back a committed tip in a failed subtree, CSM-STATE-MACHINE.md §6}

  > "A restored committed tip that lies within a `BLOCK_FAILED_VALID` subtree MUST be rolled back. The invalidate ordering (§4a: the target's FAILED mark is durable before the disconnect completes, the subtree is in memory) makes a crash reachable in which the durable tip pointer still names a block inside a now-failed subtree. `FindMostWorkCandidate` only ever moves the tip toward more work, so it will not roll a heavier-but-failed tip back on its own; the startup activation MUST therefore explicitly disconnect the failed tip down to the nearest non-failed ancestor (reconciling the coin state per §6a's disconnect direction, and re-admitting that ancestor via the §1c bypass \"the parent after a FAILED-tip rollback\"), completing the interrupted invalidate. Without this, invariant 4 is violated in a quiescent post-recovery state."

- [ ] #csm-restart-reseed-activate {Restart: re-seed and activate, CSM-STATE-MACHINE.md §6}

  > "After reconstruction the implementation MUST re-seed the candidate set and `m_best_header`, then activate the best chain (which performs the rollback above when needed)."

- [ ] #csm-6a-tip-pointer-authoritative {Partial-commit recovery principle, CSM-STATE-MACHINE.md §6a}

  > "The §7 commit is not atomic across its steps; a crash can stop between any two. Recovery MUST reconcile the durable state to a single quiescent point — the committed tip pointer written at C5, which is the linearization point — by rolling the coin state either forward or back to it. The committed tip pointer is authoritative; the coin-state checkpoint is reconciled to it, never the reverse."

- [ ] #csm-6a-idempotent {Recovery idempotence, CSM-STATE-MACHINE.md §6a}

  > "Recovery handles three cases, in this order. Only cases 2–3 consult a durable artifact (the coin-state checkpoint root vs the committed tip, disambiguated by the connect-intent marker); case 1 (the orphan body) uses no marker and is resolved by body-store integrity alone. All of this MUST be idempotent: running recovery again on an already-reconciled datadir is a no-op (`RepairTail` finds no torn tail, `RecoverCoinState` returns `IN_SYNC`), so a crash during recovery is itself recoverable by re-running it."

- [ ] #csm-6a-case1-orphan-body {Recovery case 1: surplus / orphan body, CSM-STATE-MACHINE.md §6a}

  > "**Torn trailing record** (a crash during the C1 write — magic present, content incomplete, or the content-hash fails): `RepairTail` truncates it and resets the body-store append point to the end of the last intact record. **Complete unreferenced record** (C1 finished and fsync'd but C5 never landed; likewise the receipt-time body of a fork block that never won fork choice): it is retained. `ScanValidLength` counts it as a valid framed record, so the append point lands past it; it is neither overwritten nor garbage-collected. [...] it is inert by construction, because no committed index entry references it and `RebuildBlockTreeFromSubstrate` ignores it. [...] The recovery guarantee is an inertness invariant (no surplus body is ever treated as a connected block), met whether the tail was truncated (torn) or retained (complete); it is not a MUST-drop obligation."

- [ ] #csm-6a-case2-ahead-by-one {Recovery case 2: coin state one ahead, CSM-STATE-MACHINE.md §6a}

  > "**Coin state one block ahead of the tip pointer (C4→C5 crash).** The checkpoint (C4) captured the child's root while the tip flip (C5) did not land, so the durable coin-state root is the child's while the committed tip is still the parent: the transient state that momentarily violates invariant 3. The connect-intent marker recorded at C2 names exactly this surplus block (the one at `tip.height + 1`). Recovery MUST roll back: revert that block's journal, require the reverted root equals the committed tip's `stateRoot`, and checkpoint. The block returns to not-yet-connected and re-connects normally on the following activation."

- [ ] #csm-6a-case3-behind-by-one {Recovery case 3: coin state one behind, CSM-STATE-MACHINE.md §6a}

  > "**Coin state one block behind the tip pointer (disconnect crash).** The symmetric case: the tip pointer moved but the coin-state checkpoint did not. Recovery MUST roll forward: re-apply the committed tip block's effects, require the result equals the committed tip's `stateRoot`, and checkpoint. This reads the tip block's own mutation journal (C2). The node keeps all block bodies and mutation journals; it has no depth-`D` pruning path or reorg-depth cap. A missing journal is a local fault (`JOURNAL_MISSING` → `ENGINE_POISONED`, §4), not an expected result of reaching a retention horizon. The bridge-snapshot horizon is a separate depth (`kSnapshotDepth`)."

- [ ] #csm-6a-fail-closed-outside-pm1 {Fail-closed outside ±1 and post-repair fsck, CSM-STATE-MACHINE.md §6a}

  > "If the coin-state root matches none of {in-sync, one-ahead-of, one-behind} the committed tip, the state is outside the ±1 crash model — recovery MUST fail closed (a clean startup failure), never reconcile to a guessed root. After a roll-forward or roll-back repair — not after every unclean shutdown — the implementation MUST run a deep coin-state consistency check before serving; a device-durability tear (a lying fsync) is detected there and the derived state is reindexed, never repaired in place or served. An unclean shutdown that lands in-sync (no ±1 repair needed) does not trigger this fsck, which is why §3's residual window exists: a checksum-preserving corruption present in that in-sync window is caught only by `-checkstatedb`."

- [ ] #csm-6a-clear-marker {Pending-connect marker clearing, CSM-STATE-MACHINE.md §6a}

  > "The connect-intent marker MUST be cleared once recovery reaches a quiescent state, so a subsequent clean restart does not re-interpret a stale marker. The code calls this the *pending-connect* marker."

## node/specs/CSM-STATE-MACHINE.md — Commit protocol and one authority per verdict (§7–§8)

- [ ] #csm-7-commit-order {Commit protocol order, CSM-STATE-MACHINE.md §7}

  > "`BlockCommit::Connect` MUST perform the durable writes in the execution order below (body → apply → journal → checkpoint → pointer). The `C`-numbers are role labels, not a sequence: in particular C3 (apply) runs before C2 (journal), because the journal is the output of `Apply` [...]. If the process stops between any two steps, the resulting durable state MUST be reconcilable to the committed tip pointer by §6a; the ordering exists so that every crash-reachable state is one of §6a's three decidable cases."

- [ ] #csm-7-commit-steps {Commit protocol steps C1-C5, CSM-STATE-MACHINE.md §7}

  > "C1  write the body durably (blk*.dat, fsync) — BODY_WRITE_FAIL on failure; OR reuse the prewritten receipt-time position (no re-write) body-on-receipt path / C3  apply the transition → computed root + the mutation journal; require RootEq(computed, header.stateRoot) / C2  write the journal durably (effects ‖ journal) + record the connect intent / C4  checkpoint the coin state durably / C5  one synced batch: index entry (at BLOCK_VALID_SCRIPTS) + tip pointer + erase the connect-intent marker — the linearization point (committed + no-surplus as one atomic fact)"

- [ ] #csm-7-c2-purpose {Role of C2 journal and connect intent, CSM-STATE-MACHINE.md §7}

  > "C2 serves recovery, not the connect itself: the journal is the revert-undo that rolls an ahead-by-one coin state back (and whose forward effects roll a behind-by-one state forward), and the connect intent names the surplus block so a C4→C5 crash is reconciled to the exact block to revert (§6a case 2)."

- [ ] #csm-7-scripts-durable-at-c5 {Commit requirement: index status durable only at C5, CSM-STATE-MACHINE.md §7}

  > "The index entry's persisted status MUST reflect `BLOCK_VALID_SCRIPTS`, and MUST become durable only at C5, so that any entry that reaches durable storage has passed every gate through C3 (which, per the order above, precedes C2/C4/C5)."

- [ ] #csm-7-unwind-bridge-on-failure {Commit requirement: unwind bridge on non-success, CSM-STATE-MACHINE.md §7}

  > "On any non-success return, this block's bridge operations MUST be unwound before the call returns; the tip MUST NOT be advanced."

- [ ] #csm-7-disconnect-reverse {Commit requirement: disconnect reverses transition, CSM-STATE-MACHINE.md §7}

  > "Disconnect MUST reverse the transition (revert the coin state, require the reverted root equals the parent's `stateRoot`, checkpoint, flip the tip pointer) with the same recoverability guarantee."

- [ ] #csm-8-one-authority-per-verdict {Design rule, CSM-STATE-MACHINE.md §8}

  > "Each disposition verdict — connectability, coverage, prover result, condemn-versus-park — MUST have a single authority. An implementation MUST NOT decide the same verdict independently in more than one place: divergent copies of a decision rule will drift. New behavior MUST extend the existing authority for a verdict rather than introduce a second. ⚠ Not enforced by a test or CI gate."

- [ ] #csm-8-admission-verdict-chain {Admission verdict authority chain, CSM-STATE-MACHINE.md §8}

  > "The admission verdict has one authority, reached through a chain. Four sites produce `AdmissionVerdict` values; only one decides it: `ChainstateManager::AdmissionVerdictFor` — memoizer: cache hit → MATCH, no sink → MATCH, else delegate. `CoinStateCommitSink::VerifyRootsForAdmission` — forwarder: calls the admission verifier; unwired → MATCH. `NodeContext::VerifyBlockRootsForAdmission` — the classifier, the only site deriving a verdict from facts. `state_commit_sink.hpp`'s virtual default — returns MATCH."

## node/specs/PROOF-HANDLING-SPEC.md — Model (§1)

- [ ] #ph-single-retained-aggregate {Model definition of `agg_active` and `cursor`, PROOF-HANDLING-SPEC.md §1}

  > "The fold is IVC: `agg(k)` attests the genesis-anchored chain `0..k`, so a newer aggregate on a branch subsumes every older one on it. > A node retains exactly one aggregate: `agg_active`, the newest verified aggregate on its active chain. `cursor` is its height, or `none` if none is held. `none` compares below any height."

- [ ] #ph-acquiring-transient {Definition of `ACQUIRING`, PROOF-HANDLING-SPEC.md §1}

  > "Reorg coverage is transient, not retained state: > `ACQUIRING(target, agg?)` — at most one at a time. Holds an aggregate for a branch fork choice is currently targeting. On switch it becomes `agg_active`; on abandonment it is dropped. It is never a second long-lived slot."

- [ ] #ph-coverage-definition {Definition of `coverage(X)`, PROOF-HANDLING-SPEC.md §1 table}

  > "`coverage(X)` | derived: the maximum height among held aggregates — `agg_active` and any `ACQUIRING` object — that lie on branch X; `none` if neither does. At most two objects are ever consulted. Not stored state" — "`AGG_LAG` | = 6"

- [ ] #ph-gate-rule {Coverage gate, PROOF-HANDLING-SPEC.md §1}

  > "**Gate.** A block `B` at height `N` on branch `X` connects iff `coverage(X) ≥ N − AGG_LAG`. (Floor rule; §D1.)"

- [ ] #ph-gate-base-case {Genesis ramp base case, PROOF-HANDLING-SPEC.md §1}

  > "Base case (genesis ramp). The gate passes unconditionally when `N ≤ AGG_LAG`: the required height is clamped at `0`, and genesis needs no proof because it is the anchor every aggregate binds to. [...] D2's IBD exemption does not cover this case. Implementations MUST short-circuit before computing the floor, so the floor is `≥ 1` wherever the coverage comparison runs and `none` never satisfies the gate against a non-positive bound."

- [ ] #ph-gate-shared-prefix {Gate via `coverage(X)` rationale, PROOF-HANDLING-SPEC.md §1}

  > "The gate is stated via `coverage(X)` because an `agg_active` at or below the fork point is on the shared prefix and therefore on the target branch too, so it can cover target blocks with no `ACQUIRING` object at all."

- [ ] #ph-fork-choice-connectable-prefix {Fork choice with connectable prefix, PROOF-HANDLING-SPEC.md §1}

  > "**Fork choice.** A branch `X` is an activation candidate only if its connectable prefix outworks the active tip. The connectable prefix is the blocks whose bodies are present and which the gate would pass: `connectable_prefix(X) = min( highest CONTIGUOUS body height on X , coverage(X) + AGG_LAG )` > The body term is contiguous: a branch with blocks 1-10 and 12-20 has a connectable prefix of 10 regardless of its coverage. [...] > The gate and this formula MUST read the same `coverage(X)`. Consulting only the `ACQUIRING` object here yields an empty prefix whenever `ACQUIRING` is unset. > The gate is a second availability predicate alongside body-availability, evaluated fresh every pass."

- [ ] #ph-persistence-agg-active {Persistence of `agg_active`, PROOF-HANDLING-SPEC.md §1}

  > "**Persistence.** `agg_active` MUST survive a restart — both the bytes and the cursor that names them. It is one ~447 KB file. > Without persistence, a correlated restart while producers are down can lose the network's only copies of the newest aggregate. A node that persists the bytes but not the cursor cannot report coverage from an aggregate above the queried block, and so cannot adopt a branch it did not fold itself."

- [ ] #ph-restored-cursor-verified {Restored cursor verification, PROOF-HANDLING-SPEC.md §1}

  > "A cursor restored from disk MUST be verified before it is trusted, because the gate consults the cursor without re-checking. Restart is a re-adoption: one verify of the newest aggregate on the active chain, or, if the newest files are corrupt, failed verifies up to the startup walk bound."

- [ ] #ph-cursor-monotonicity {Cursor monotonicity, PROOF-HANDLING-SPEC.md §1}

  > "**Cursor monotonicity.** `agg_active` is replaced only by a verified aggregate of strictly greater height on the active chain, or by a successful `ACQUIRING` aggregate at a switch. It never regresses otherwise."

- [ ] #ph-branch-currency {Branch-currency of coverage reads, PROOF-HANDLING-SPEC.md §1}

  > "**Branch-currency.** Any read of coverage — for the gate, for serving, or for the pull trigger — MUST reflect the current active chain. A reorg can move `agg_active`'s block off the active chain without any adoption event. A stale read serves an aggregate for an abandoned branch (violating R2) and reports coverage that suppresses the pull the node needs on the new branch, which wedges the node until restart. Derive these by walking the active chain from the tip (an aggregate below the tip is reachable, an abandoned one is not), so branch-correctness holds by construction. The cursor is a valid fast path only where it is separately branch-checked, as in the gate's `coverage(X)`."

## node/specs/PROOF-HANDLING-SPEC.md — Requirements, wire, protocol and bounds (§2–§5)

- [ ] #ph-r4-verify-own-header-view {Requirement R4, PROOF-HANDLING-SPEC.md §2}

  > "**R4** | A node MUST verify against its own view of the header tree before adopting or re-announcing. Bad proof for a block we hold (`rc > 0`) → penalise. Ancestor unknown, nothing checkable (`rc < 0`), or not on the active chain / current acquisition target → discard silently, no penalty."

- [ ] #ph-r9-retain-not-invalidate {Requirement R9, PROOF-HANDLING-SPEC.md §2}

  > "**R9** | A block that cannot connect for want of coverage MUST be retained, not invalidated — never marked invalid, never marking descendants invalid, never penalising the sender. Gate outcomes MUST NOT be memoized per block."

- [ ] #ph-r2-notfound-semantics {Requirement R2, PROOF-HANDLING-SPEC.md §2}

  > "**R2** | A node MUST answer `GETAGGTIP` with an aggregate or `NOTFOUND`; silence is not permitted. `NOTFOUND` means *\"I retain nothing\"* and nothing weaker."

- [ ] #ph-coverage-compare-same-branch {General comparison rule, PROOF-HANDLING-SPEC.md §3}

  > "The comparison is `coverage(branch(A))`, not the bare `cursor`. During `ACQUIRING(T)`, a target-branch block at height `≤ cursor` but above `coverage(T)` is what the node needs, and `tip_target < cursor` is legitimate for a heavier-but-shorter branch after a difficulty step. > General rule: anywhere a height is compared to \"what we already have\", the right-hand side MUST be `coverage(X)` for the branch in question — `cursor` only when the branch is the active chain."

- [ ] #ph-adopt-table {Adoption decision table, PROOF-HANDLING-SPEC.md §4.1}

  > "verifies; on the active chain; `height(A) > cursor` | adopt: replace `agg_active`, re-announce, trigger §4.4's activation re-run; verifies; on the current acquisition target (§4.6); newer than that target's held aggregate | store into `ACQUIRING`; trigger §4.4's activation re-run; verifies; on neither, or not newer | discard; bytes are bad — the verifier rejected a proof for a block we hold and can check | penalise; we could not judge — ancestor unknown, or no VK pinned for this ruleset, or oversize | discard, no penalty" — "There is no proof store and no orphan-proof cache. Anything not adopted is dropped."

- [ ] #ph-serving-agg-active-only {Serving rule, PROOF-HANDLING-SPEC.md §4.3}

  > "**Serving (R2).** Serve `agg_active` if we retain one; else `NOTFOUND`. A node holding only an `ACQUIRING` aggregate therefore answers `NOTFOUND`, which is consistent with R2: by §1 an `ACQUIRING` object is not retained. The `ACQUIRING` aggregate is never served, even to a request hinting at that branch; it exists for our own switch decision. Once a switch completes it becomes `agg_active` and is served normally."

- [ ] #ph-miss-handling {Miss handling: retain, do not invalidate, PROOF-HANDLING-SPEC.md §4.4}

  > "A block failing the gate is retained and left unconnected: 1. MUST NOT mark the block or its descendants invalid. 2. MUST NOT loop within an activation pass: abort cleanly, retry when a cursor advances, on any new best header, or on any block-body arrival. [...] 3. Any adoption raising a cursor (§4.1) MUST trigger one activation re-run. That is the entire reconsideration mechanism — fork choice recomputes what is connectable. 4. Gate outcomes MUST NOT be memoized: they are recomputed every pass, never stored per block."

- [ ] #ph-reorg-no-disconnect-ordering {Reorg rule, PROOF-HANDLING-SPEC.md §4.6}

  > "Fork choice (§1) already forbids activating a branch whose connectable prefix does not outwork the active tip, so no disconnect-ordering rule is needed: a branch we cannot connect is not a candidate. When fork choice identifies a branch that outworks the active tip on full work but not on connectable work, the node sets `ACQUIRING(target)` and pulls with the target's tip as hint (§4.3). One target at a time. On a successful switch the acquired aggregate becomes `agg_active`."

## node/specs/PROOF-HANDLING-SPEC.md — Invariants, rationale and decisions (§6–§9)

- [ ] #ph-inv-i5-i6 {Invariants I5 and I6, PROOF-HANDLING-SPEC.md §6}

  > "I5 | A late proof does not invalidate a block | gate-fail a block, supply a newer aggregate — it MUST connect, MUST NOT have been marked invalid. Test MUST assert the body is still held, and MUST drive a second activation pass" — "I6 | Cursor monotonicity | feed older/equal aggregates; `cursor` MUST NOT regress"

- [ ] #ph-inv-i11-i12 {Invariants I11 and I12, PROOF-HANDLING-SPEC.md §6}

  > "I11 | Deep reorg followable end to end | fork a more-work branch below the cursor, offer its aggregate: node MUST acquire transiently, switch, and end holding exactly one aggregate" — "I12 | Reorg never strands, never loses work | (a) no aggregate obtainable → MUST NOT disconnect. (b) obtainable but covering only a lower-work prefix → MUST NOT switch"

- [ ] #ph-inv-i16-i20 {Invariants I16 and I20, PROOF-HANDLING-SPEC.md §6}

  > "I20 | Coverage/serving is branch-current | after a reorg deeper than the cursor's lag, serving MUST NOT offer the abandoned branch's aggregate and coverage MUST NOT report its height" — "I16 | Coverage survives a restart | adopt an aggregate, restart the node, then ask for coverage of a block below it on the same branch: MUST be unchanged"

- [ ] #ph-rationale-retain-have-data {Rationale for retaining gate-blocked blocks, PROOF-HANDLING-SPEC.md §7}

  > "**Retain, don't invalidate (R9/§4.4).** A `ConnectStatus` of only `{CONNECTED, INVALID, FATAL}` has no \"cannot yet\" outcome, so a gate miss would run through `InvalidBlockFound` and mark the block `BLOCK_FAILED_VALID` permanently, as for a bad stateRoot; a transient proof gap would fork the node off the network. Retain rather than drop because the body is written and stamped `BLOCK_HAVE_DATA` at receipt (`coin_state_commit_sink_graft.cpp`), and the download path skips anything carrying that flag (`FindNextBlocksToDownload` in `net_processing.cpp`). Dropping would require clearing the flag, deleting the body and clearing in-flight markers, and any omission leaves the node believing it holds data it discarded."

- [ ] #ph-rationale-no-memoization {Rationale for no memoization, PROOF-HANDLING-SPEC.md §7}

  > "**No memoization (§4.4.4).** A cached gate failure outlives its cause, so the block stays unconnectable after coverage arrives (I5). The check is one comparison, so caching saves nothing."

- [ ] #ph-rationale-shared-prefix-not-regated {Rationale: shared-prefix blocks never re-gated, PROOF-HANDLING-SPEC.md §7}

  > "No rule is needed for which of two held aggregates covers a block on the shared prefix: a reorg disconnects only above the fork point, so shared-prefix blocks are never re-gated. > It is not true, however, that `ACQUIRING` is the only thing consulted for target-branch blocks: an `agg_active` at or below the fork point is on the shared prefix, hence on the target branch, and can cover target blocks by itself [...]. This is why §1 defines the gate via `coverage(X)`."

- [ ] #ph-coverage-dependent-fork-choice {Coverage-dependent fork choice property, PROOF-HANDLING-SPEC.md §7}

  > "**Coverage-dependent fork choice (property, not a rule).** A node's tip is a function of the block tree and its own coverage, so two honest nodes with identical trees can sit on different tips while one's supply lags. Proof availability is therefore consensus-relevant. Divergence is transient and rests on I1: adoption implies re-announcement, so an aggregate propagates like a block, and once any reachable honest peer holds it the lagging node acquires it. A node fails to converge only under network-level eclipse."

- [ ] #ph-d2-ibd-gate-exemption {Decision D2, IBD gate exemption, PROOF-HANDLING-SPEC.md §9}

  > "**D2 — IBD scope: tip-only.** A syncing node needs exactly one proof, the newest. > Switch criterion: the gate is enforced once out of initial sync (`IsInitialBlockDownload`), and always for any block at a height above the best-known header, regardless of that signal. D2 does not replace §1's base case [...]. > An inexact criterion is safe because the fold is IVC: a node that re-executed history ungated still cannot extend without coverage, and the first aggregate it adopts attests `0..k`, covering everything it validated without a proof (comparable to `assumevalid`, with a proof as the anchor)."

- [ ] #ph-d4-retention-policy {Decision D4, retention is policy, PROOF-HANDLING-SPEC.md §9}

  > "Retention beyond `agg_active` is policy, not consensus; pruning older aggregates is consensus-safe by IVC subsumption."

## node/specs/FOLD-PRODUCER-STATE-MACHINE.md — State, polarity, FOLD call and producer transitions (§1–§5)

- [ ] #fp-state-owned {State the node owns, FOLD-PRODUCER-STATE-MACHINE.md §1 table}

  > "aggregate store | block hash | durable | which aggregates exist, and their verified-ness (§1b); CoinState (state SMT + ring + registry + nullifier) | — | durable | the ledger state at every connected height; the witness source (§7); active branch `B` | — | derived from the block index | the branch coverage is measured against"

- [ ] #fp-no-mutable-coverage-scalar {Normative rule on coverage keying, FOLD-PRODUCER-STATE-MACHINE.md §1}

  > "The node MUST NOT keep a mutable coverage-height scalar. The aggregate store is keyed by block hash, never by height: an aggregate is correct for its block regardless of which branch is active. The node holds no copy of the fold VK or the daemon's state; those are the daemon's (out of scope)."

- [ ] #fp-cov-derivation {Definition of derived `cov(B)`, FOLD-PRODUCER-STATE-MACHINE.md §1a}

  > "`cov(B)` for the active branch `B` is the highest height `H` such that the aggregate store holds a verified aggregate for `B`'s block at `H`, contiguously covered from `B`'s base. It is computed by walking `B`'s blocks and probing the store by block hash, the same branch-aware predicate the coverage gate applies (`OnSameBranch` / `CoverageForBranch`). The node MUST re-derive `cov(B)` whenever `B` changes (tip advance or reorg); it MUST NOT carry it as a mutable integer and MUST NOT compute a reorg's new value by arithmetic such as `min(cov, fork_h)` (§8a)."

- [ ] #fp-only-verified-stored {Verified-ness rule, FOLD-PRODUCER-STATE-MACHINE.md §1b}

  > "An aggregate is verified if it was checked by the fold verifier before being stored, either by the peer-relay path (`VerifyAndStoreAggregate`) or by the producer's own produce-time verify. The node MUST treat only stored, verified aggregates as coverage or as a fold input, and MUST NOT store or fold on an unverified aggregate."

- [ ] #fp-never-condemn {Never-condemn rule, FOLD-PRODUCER-STATE-MACHINE.md §3}

  > "**Never condemn.** No producer result, including a permanent HALTED, MAY mark a block `BLOCK_FAILED_*` or condemn a branch. A block the node cannot cover is withheld, not condemned: the coverage gate leaves it unconnected and retriable when coverage arrives from a peer or a repaired producer. `BLOCK_FAILED_VALID` originates only from CSM connect-time consensus checks (`InvalidBlockFound`), never from the producer. Coverage is a live availability predicate (CSM §3, not-yet-available), never a verdict."

- [ ] #fp-success-commit-before-covered {Success polarity, FOLD-PRODUCER-STATE-MACHINE.md §3 item 3}

  > "**Success (rc = 0).** The node MUST durably commit the aggregate (§6/I5) before treating its height as covered."

- [ ] #fp-prev-agg-from-store {Node-supplied `prev_agg` and witness preconditions, FOLD-PRODUCER-STATE-MACHINE.md §4}

  > "`prev_agg` — `agg(H-1)`, taken only from the aggregate store (§1b); empty for the base step. Specie genesis is height 0; the first fold is height `H==1`, whose `prev_agg` is empty [...], so there is no `agg(0)` and the node MUST NOT expect or store one. The node MUST NOT supply un-vetted bytes from any other source. [...] `witness_bundle` — [...] The node MUST ensure the bundle was extracted against the CoinState whose root equals block `H-1`'s committed `stateRoot` (§7b) before issuing the call."

- [ ] #fp-reorg-transition-inflight {Reorg and restart transitions, FOLD-PRODUCER-STATE-MACHINE.md §5}

  > "`*           --reorg(B')-->                 IDLE          // B:=B'; cov re-derives on B' (§8a); an in-flight FOLD runs to completion and COMMITs (I7)` / `*           --restart-->                   COLD          // resume from the store (§8); no re-fold of history`" — "`COMMIT(H)   --write_failed-->              COMMIT(H)     // node's own fault: retry; persistent -> SYSTEM_ERROR halt`"

## node/specs/FOLD-PRODUCER-STATE-MACHINE.md — Invariants (§6)

- [ ] #fp-i1-store-derived-cursor {Invariant I1, FOLD-PRODUCER-STATE-MACHINE.md §6}

  > "**I1 (store-derived, branch-relative cursor).** The node MUST re-derive `cov(B)` from the durable aggregate store against the active branch — never a cached scalar, never decremented by arithmetic. A daemon restart MUST NOT move `cov`; a reorg MUST re-derive it. Re-derivation is a correctness property (`cov` is a function of the store and the branch); it does not require re-scanning the whole branch per event. An implementation MAY memoize per branch epoch and bound the walk to the uncovered suffix, as the `CoverageHeight` / `kServeWalkLimit` walk does."

- [ ] #fp-i5-durable-before-advance {Invariant I5, FOLD-PRODUCER-STATE-MACHINE.md §6}

  > "**I5 (durable-write-before-advance).** `cov(B)` MUST advance past `H` only after `agg(H)` is confirmed durable in the store. A failed store write is the node's own fault (disk/IO), retried or halted as SYSTEM_ERROR; it MUST NOT mark the block failed and MUST NOT advance the cursor. A store/cursor desync would make the gate withhold a connectable chain."

- [ ] #fp-i6-liveness-only {Invariant I6, FOLD-PRODUCER-STATE-MACHINE.md §6}

  > "**I6 (producer faults are liveness-only).** No producer state — HALTED and STALLED included — MAY mark a block `BLOCK_FAILED_*` or condemn a branch (§3 never-condemn). Both withhold coverage and wait; neither is a verdict."

- [ ] #fp-i7-inflight-commits {Invariant I7, FOLD-PRODUCER-STATE-MACHINE.md §6}

  > "**I7 (an in-flight FOLD always commits).** A `FOLD(H)` that completes after a reorg made `B@H` non-active MUST be committed (obeying I5), never discarded or treated as stale. The aggregate is valid for its block, the store is hash-keyed, and ADOPT recovers it on a flip-back."

- [ ] #fp-i8-adopt-dont-refold {Invariant I8, FOLD-PRODUCER-STATE-MACHINE.md §6}

  > "**I8 (adopt, don't re-fold).** The node MUST treat a verified relayed aggregate and a self-produced one identically — both are coverage, both are valid `prev_agg`. It MUST NOT re-fold a height the store already covers on the active branch (ADOPT, §5)."

## node/specs/FOLD-PRODUCER-STATE-MACHINE.md — Witness bundle, restart, reorg and design rules (§7–§10)

- [ ] #fp-7b-pinned-trailing-view {Extraction against pinned `R_{H-1}` view, FOLD-PRODUCER-STATE-MACHINE.md §7b}

  > "The pinned view MUST be `R_{H-1}`, and `H−1` is generally below the tip (coverage lags by up to `AGG_LAG`). A leveldb snapshot created now (`GetSnapshot()`) pins the KV state as of the live tip (`R_tip`); it does not reconstruct `R_{H-1}`. An as-of-`R_{H-1}` view comes from one of: a producer-trailing CoinState whose current root is `R_{H-1}` by construction (it applies `H`'s effects only after `agg(H)` commits, mirroring the FrontierFollower; the node uses this); a versioned engine that can serve a past root; or a snapshot retained from when `H−1` was connected. A view of the live tip MUST NOT be used as `R_{H-1}`."

- [ ] #fp-7b-bundle-stale {Stale bundle rule, FOLD-PRODUCER-STATE-MACHINE.md §7b}

  > "If the tip advanced such that the pinned view is no longer `R_{H-1}`, the node MUST emit `bundle_stale`, discard the set, and re-assemble against the current parent. It MUST NOT issue a `FOLD` on a stale bundle. The node's pinned-root check is the primary defense; the daemon's fail-closed weld (prover spec) is a backstop."

- [ ] #fp-7c-sequential-bridge-execution {Sequential bridge execution within a block, FOLD-PRODUCER-STATE-MACHINE.md §7c}

  > "**Sequential bridge execution within a block.** A block's `K` bridge operations (`0 <= K <= MAX_BRIDGE_PROOFS = 32`) execute strictly in canonical block order: first the contiguous suffix of bridge transactions (`rule:bridgeposition`: `BRIDGE_LOCK` and `BRIDGE_REGISTER` in transaction order), then op-4 releases in batch and item order. Starting from `(R_0, N_0) = (registryRoot_{H-1}, nullifierRoot_{H-1})`, operation `i` authenticates against the roots `(R_i, N_i)` left by operation `i - 1` and produces `(R_{i+1}, N_{i+1})`, with `(R_K, N_K) = (registryRoot_H, nullifierRoot_H)`. A registration or lock earlier in the block can therefore fund a later lock or release in the same block, and two releases in one block with the same nullifier conflict on `N_i`."

- [ ] #fp-7c-native-running-state {Native connect validates against running state, FOLD-PRODUCER-STATE-MACHINE.md §7c item 1}

  > "**Native connect validates against the running state.** `BridgeState::ApplyBlock` MUST validate and apply each bridge operation in canonical block order against the running registry and nullifier state. Validating releases against the block's starting state while the bridge-block AIR executes sequentially would reject blocks the fold accepts, such as a lock funding a release in the same block or a registration followed by a lock."

- [ ] #fp-7c-canonical-order-suffix {Canonical order and suffix, FOLD-PRODUCER-STATE-MACHINE.md §7c item 3}

  > "**Canonical order and suffix.** Native connect and the emitter MUST both enforce `rule:bridgeposition` and apply bridge transactions in transaction order before releases in batch and item order. Any other order changes `(R_i, N_i)`, `executionRoot` and `bridgeOpDigest`, and native and fold disagree."

- [ ] #fp-8-restart-rederive {Restart recovery, FOLD-PRODUCER-STATE-MACHINE.md §8}

  > "On restart the node MUST re-derive `cov(B)` from the aggregate store and resume producing from `cov(B)+1` against the durable CoinState (§1a/I1). It MUST NOT re-fold history: a full node has already rebuilt the CoinState by ordinary block execution, and the aggregates below `cov(B)` are already stored. The node stays in COLD until the fold call is available and then resumes."

- [ ] #fp-8a-reorg-rederive-not-min {Reorg rule, FOLD-PRODUCER-STATE-MACHINE.md §8a}

  > "On a reorg to branch `B'` (fork at height `f`, any depth within the anchored-finality bound), the node MUST set the active branch to `B'` and re-derive `cov(B')` from the store (I1). It MUST NOT compute `min(cov, f)`: the store is hash-keyed and may already hold verified aggregates for `B'`'s blocks (relayed while `B'` was a side branch, or self-produced before an earlier bounce), so `cov(B')` MAY rise above `f`. Those aggregates MUST be adopted (ADOPT, I8) and the node folds only the uncovered suffix. Restart and a newly joining prover follow the same rule, with `cov` starting wherever the durable store and CoinState place it."

- [ ] #fp-10-one-authority {Design rule 1, FOLD-PRODUCER-STATE-MACHINE.md §10}

  > "**One authority per verdict.** The CoinState is the sole authority for chain state (and thus for witnesses); the aggregate store is the sole authority for coverage. The node MUST NOT duplicate either in the daemon or assume the daemon holds them."

## node/specs/BLOCK-BODY-WIRE-FORMAT.md

- [ ] #bbwf-genesis-no-body {Genesis body rule, BLOCK-BODY-WIRE-FORMAT.md §"Byte layout"}

  > "Genesis has no body. It is installed as a fixed anchor and identified by its hard-coded hash; its body is an empty byte buffer, and the rules in this document do not apply to it."

- [ ] #bbwf-matured-count-parent-ring {Matured count binding to parent ring, BLOCK-BODY-WIRE-FORMAT.md §"Decode and validity boundaries"}

  > "At parse time, `n_matured <= MAXCB`, each slot is below `CAPACITY`, `n_tx <= 0xFFFF`, each transaction length fits the remaining bytes and each transaction decodes at exactly that length. The matured count must also equal the count popped from the parent ring at connect time. [...] These checks are implemented in [`DeserializeBlockBody`](../src/tx/transaction.cpp); parent-relative validity and state application happen later."

- [ ] #bbwf-payloadroot-binding {`payloadRoot` binding of the matured section and header equality, BLOCK-BODY-WIRE-FORMAT.md §"`payloadRoot` item projection"}

  > "The matured section is one item, so its count and its slots are bound together: a body with an altered matured section has a different `payloadRoot` and therefore a different block hash. The transaction count, the release and batch-witness section counts and the outer transaction length prefixes are not items; they still affect parsing and validity. With no items, as for genesis, the payload root is `SHA256` of the empty byte string. The header's `payloadRoot` must equal the root recomputed from the decoded body."

## node/specs/BRIDGE-IN-RELAYER.md — Connect polarity, async release verification and release mempool (§4–§5)

- [ ] #bir-rc-negative-connect-not-condemn {C-ABI `rc < 0` connect polarity, BRIDGE-IN-RELAYER.md §4.3 table}

  > "`< 0` (`-1`, `-2`, `-3` caught panic, `-100` `RELEASE_VERIFIER_UNAVAILABLE`) | **Local verifier / ABI fault** (our bug or missing/unavailable verifier) | Reject locally **without** peer penalty and **without** caching | Return **`CommitResult::RELEASE_VERIFY_UNAVAILABLE`** — MUST NOT condemn block as consensus-invalid"

- [ ] #bir-rc-positive-connect-condemn {C-ABI positive-code connect polarity, BRIDGE-IN-RELAYER.md §4.3 table}

  > "`5` (`PiUnbound`) | PI mismatch (includes live-anchor mismatch when an honest peer is on a different tip) | **Tip-dependent reject** (`tip_reject_cache`, **NO** permanent blacklist, **NO** peer penalty) | **Condemn block as consensus-invalid** (anchor is fixed for that block)" — "`7` (`BelowFloor`) | [...] | **Condemn block as consensus-invalid** (height `h` is fixed for that block)" — "`1, 4, 6, 9` | Tip-independent structural / cryptographic fault [...] | If `cur_tip_hash == snap_tip_hash`: `permanent_reject_cache` + peer penalty [...]. If stale tip: drop without blacklist or penalty | **Condemn block as consensus-invalid**"

- [ ] #bir-release-mempool-tip-revalidation {Symmetric tip-change revalidation, BRIDGE-IN-RELAYER.md §5 item 3}

  > "**Symmetric tip-change revalidation helper (`RevalidatePoolAgainstTip(cur_tip_height, cur_bridge_state)`):** Called atomically under the tip + pool lock on **BOTH** `BlockConnected` and `BlockDisconnected`: Clear `tip_reject_cache`. **Evict an existing pooled batch if ANY of the following holds against the new tip:** 1. `cur_tip_height + 1 <= AGG_LAG`; 2. `chain_id` is no longer registered, or `RegWordsFor(chain_id)` / `AnchorFor(chain_id)` changed from the values verified at admission; 3. any `(chain_id, nf_j)` in the batch is now spent in tip `Nullifier`; 4. `Σ gross_j > cur_balance[chain_id]`; 5. any item fails `release_net(cur_tip_height + 1, gross_j)` (e.g., across a halving era fee-rate boundary). Retain all other pooled batches untouched, recomputing `total_fee = Σ release_fee(gross_j, cur_tip_height + 1)` for surviving batches if the halving era changed."

- [ ] #bir-release-mempool-disconnect {Release mempool on `BlockDisconnected`, BRIDGE-IN-RELAYER.md §5 items 5-6}

  > "**On `BlockDisconnected(B)` (reorg):** First run `RevalidatePoolAgainstTip(parent_tip_height, parent_bridge_state)` (evicting any already-pooled batch whose funding lock or registration was undone by disconnecting `B`). Then extract each `(WireBatchWitness, slice of b_cnt releases)` from `B` back into unplaced `ReleaseBatch` form and submit to the §4.2 admission pipeline against the new parent tip. **Durability:** The release mempool is volatile RAM state (matching the transaction mempool) and adds no store writes to [DURABLE-WRITE-ORDERING.md](DURABLE-WRITE-ORDERING.md)."

- [ ] #bir-phase-c-stale-tip-recheck {Phase C tip-identity check for async-verified release batches, BRIDGE-IN-RELAYER.md §4.2 Phase C item 7}

  > "Acquire the tip + release-mempool lock. Compare current `(cur_tip_hash, cur_tip_height)` with `(snap_tip_hash, snap_tip_height)`: [...] **If `cur_tip_hash != snap_tip_hash` (stale tip — tip moved during async FRI verify):** **If `rc > 0`:** **MUST NOT** add to `permanent_reject_cache` and **MUST NOT** penalize the sending peer. Drop cleanly. **If `rc == 0`:** Re-check current tip state under the lock: `cur_tip_height + 1 > AGG_LAG`, `chain_id` still registered, `RegWordsFor(chain_id) == reg_words`, `AnchorFor(chain_id) == live_anchor` (if anchor changed, re-run Phase B once against the new anchor), `release_net(cur_tip_height + 1, gross_j)` valid for all `j`, all `(chain_id, nf_j)` still unspent, `Σ gross_j <= cur_balance[chain_id]`. Recompute `total_fee = Σ release_fee(gross_j, cur_tip_height + 1)`."

- [ ] #bir-release-mempool-entry-schema {Release-mempool entry records admission-time values, BRIDGE-IN-RELAYER.md §5 item 1}

  > "Each pool entry persists: **`(batch_id, raw_bytes, decoded_batch, total_fee, reg_words, anchor, admission_tip_hash, admission_time)`** (so §5.3 revalidation can compare live `RegWordsFor`/`AnchorFor` against the exact values verified at admission)."

- [ ] #bir-release-mempool-volatile {Release mempool durability, BRIDGE-IN-RELAYER.md §5 item 6}

  > "**Durability:** The release mempool is volatile RAM state (matching the transaction mempool) and adds no store writes to [DURABLE-WRITE-ORDERING.md](DURABLE-WRITE-ORDERING.md)."

## node/specs/BRIDGE-IN-RELAYER.md — Bridge connect, unwind, witness storage and template assembly (§6)

- [ ] #bir-bridge-unwind-guard {Whole-block `BridgeUnwindGuard`, BRIDGE-IN-RELAYER.md §6.1 item 2}

  > "**Sequential connect pipeline in `BlockCommit::Commit` (`block_commit.cpp` + `ledger.hpp` + `bridge_state.cpp`):** Under the single whole-block `BridgeUnwindGuard`, which calls `m_bridge->RevertTo(bridge_mark)` on any return that does not commit"

- [ ] #bir-step-b-block-registered {Sequential ledger value gate with same-block registrations, BRIDGE-IN-RELAYER.md §6.1 Step B}

  > "As `validate_block` iterates `txs` strictly in block order, maintain a local `block_registered` set: valid v3 txs add `tx.chain_id` (rejecting duplicates against parent `registry` or `block_registered`), and v2 locks check `parent_registry.contains(tx.chain_id) || block_registered.count(tx.chain_id)`. Result: `[REGISTER(C), LOCK(C)]` passes, while `[LOCK(C), REGISTER(C)]` fails `BridgeLockUnregisteredChain` (ordinal 26)."

- [ ] #bir-step-c-sequential-apply {Unified sequential bridge connect, BRIDGE-IN-RELAYER.md §6.1 Step C}

  > "Release verification runs inside `ApplyBlock`: there is no separate verification pass and no pre-block snapshot. Executes strictly in canonical block order under one checkpoint: 1. For each `tx` in `bb.txs`: v3 `BRIDGE_REGISTER`: `CheckRegistration` → `RegisterChain(cid, anchor_genesis)` and `m_reg_words[cid] = t.reg_params` (making `RegWordsFor(cid)` and `AnchorFor(cid)` immediately available to subsequent ops in the same block). v2 `BRIDGE_LOCK`: `CreditReserve(t.chain_id, t.a_lock)` (rejects `NotRegistered` if `t.chain_id` is not registered yet). [...] Validate each release's `CheckRelease(height, gross)`, debit `m_registry` sequentially (`balance[cid] >= gross`), and insert `(cid, nf)` into `m_nullifier` sequentially (enforcing intra-block nullifier uniqueness). 3. Compute `m_bridge->BridgeRoot(bd)` and require equality with `expected_bridge_root48`."

- [ ] #bir-local-state-missing {Missing local registration metadata is a local fault, BRIDGE-IN-RELAYER.md §6.1 Step C}

  > "**Distinguish unregistered chain vs. missing local registration metadata:** check `IsRegistered(cid)` FIRST. If `!IsRegistered(cid)` ⇒ genuine consensus reject `ApplyError::NotRegistered` (`VALUE_FAIL`). If `IsRegistered(cid)` is `true`, look up live `RegWordsFor(cid)` and `AnchorFor(cid)` on `this` (seeing both prior-block and same-block registrations); if either is missing despite `IsRegistered(cid) == true`, return **`ApplyError::LocalStateMissing` → `CommitResult::RELEASE_VERIFY_UNAVAILABLE`** (a local state fault, which never condemns a valid block)."

- [ ] #bir-projection-scratch-copies-reg-words {Projection scratch state rule, BRIDGE-IN-RELAYER.md §6.1 Step C}

  > "**`BridgeState::ProjectionScratch()` MUST copy `m_reg_words`** alongside `m_registry` and `m_nullifier` so template projection calling `ApplyBlock` on a scratch state has full access to prior-block registrations' `(vk_commit, burn_contract)`."

- [ ] #bir-unwind-and-disconnect-reverse-order {Atomic rollback and disconnect order, BRIDGE-IN-RELAYER.md §6.1}

  > "On ANY failure in Step C or later in `Commit` (e.g., `stateRoot`/`ringRoot` mismatch, DB write error), `BridgeUnwindGuard` rolls back the entire block's `REGISTER`, `LOCK`, and `RELEASE` mutations atomically. `DisconnectBlock` rewinds all `K` sequential updates in exact reverse order."

- [ ] #bir-witnesses-not-pruned {Batch-witness storage rule, BRIDGE-IN-RELAYER.md §6.2}

  > "**Witnesses are not pruned:** full block bodies — including the complete `WireBatchWitness` section [...] — MUST be retained on disk alongside ordinary transactions. Because `specied` has no bounded reorg-depth cap yet, keeping full bodies intact guarantees that any arbitrarily deep reorg can disconnect and later reconnect a release-bearing block (and re-run native `specie_accept_batch_release_stateless` + `specie-proverd` folding) without needing a witness re-fetch protocol."

- [ ] #bir-template-clone-bridge-state {Template assembly steps a cloned bridge state, BRIDGE-IN-RELAYER.md §6.3 item 2}

  > "Clone tip `BridgeState` and step through the ordered v3/v2 suffix sequentially, dropping any v3 registration that duplicates an already-registered chain or any v2 lock whose `chain_id` is not registered in the running working `BridgeState` (so template assembly can never mint a connect-invalid block)."

## node/specs/BRIDGE-IN-RELAYER.md — Design notes (§10)

- [ ] #bir-static-anchor-rationale {Rationale on static anchors across reorg, BRIDGE-IN-RELAYER.md §10}

  > "Under current static-anchor consensus rules (`rule:staticanchor`), a registered `chain_id` fixes its anchor for its lifetime (a reorg can remove a registration rather than swap its anchor), while `BelowFloor` depends on `release_fee(h)` across halving boundaries. Treating `rc == 5` as a conservative tip-scoped relay reject with no peer penalty avoids false blacklisting on tip/registration races and stays future-proof when anchor advancement activates, while block connect strictly condemns both against the block's authenticated parent/height."

- [ ] #bir-release-verify-inside-applyblock-rationale {Design note: why release verification runs inside `ApplyBlock`, BRIDGE-IN-RELAYER.md §10}

  > "**Why release verification runs inside `BridgeState::ApplyBlock`:** A single block can contain `[REGISTER(C), LOCK(C), RELEASE(C)]`. Running the release verifier inside `ApplyBlock` (after applying `bb.txs` to `m_registry` + `m_reg_words`, under the single existing `BridgeUnwindGuard`) keeps the node in step with `BridgeBlock24Air` with atomic whole-block rollback."

- [ ] #bir-witnesses-kept-rationale {Design note: why batch witnesses are kept, BRIDGE-IN-RELAYER.md §10}

  > "**Why batch witnesses are kept:** `specied` has no bounded reorg-depth cap yet, so pruning raw `WireBatchWitness` bytes at `coverage - AGG_LAG` would break deep-reorg disconnect/reconnect. `payloadRoot` (`def:releaseleaf`) already keeps witnesses structurally prunable later with zero consensus changes."

## prover/fold/docs/fold-prover-interface.md

- [ ] #fpi-stateless-call {The fold call and its statelessness, fold-prover-interface.md §1}

  > "The fold prover extends the aggregate proof by one block. It holds no chain state: the node sends the previous aggregate, the block and a witness bundle with every chain-specific value the proof needs." — "`fold(VK; prev_agg, block_wire, witness_bundle) -> agg(H) or a failure reason` [...] `prev_agg`: the aggregate at height H−1, at most `MAX_AGG_SIZE` (512 KiB). It is the same object nodes relay and store. It is absent for the first block. [...] The return code is signed: `0` means the aggregate is valid and the node commits it, `rc < 0` means retry, `rc > 0` means stop producing (§6.1). Because the call holds no state, a failure leaves nothing to undo, and a retry can send the same inputs again."

- [ ] #fpi-height-and-new-roots-from-header {Where chain state lives in the call, fold-prover-interface.md §3}

  > "Chain state arrives in the bundle: state tree | an authentication path for every segment; coinbase ring | the slot `h % RING_SLOTS`: its old leaf and siblings; maturing coinbases | the preimages `(amount, owner, salt)` maturing at this height; registry and nullifier trees | the touched entries and paths, on bridge blocks only. The height comes from the block. The new state root and ring root are the header's claims and are not in the bundle (§6)."

- [ ] #fpi-one-bridge-op-per-block {Bridge aggregate: at most one bridge operation per block, fold-prover-interface.md §4 (disagrees with FOLD-PRODUCER-STATE-MACHINE.md §7c and `def:chainagg`, which allow up to `MAX_BRIDGE_PROOFS = 32` sequential operations)}

  > "The fold verifies a bridge aggregate on every block. A block may contain at most one bridge operation (`MAX_BRIDGE_PROOFS = 1`). The producer refuses a block with more, and the circuit cannot prove one, because the aggregate's operation digest must equal the block's and a single-operation aggregate cannot match a digest of two operations. **Block with a bridge operation:** the core builds the aggregate from the bridge witness in the bundle (§5.3.1). **Block without one:** the core uses an identity aggregate that leaves the registry and nullifier roots unchanged. It depends on those roots, so the core caches it by the pair (`identity_agg_for`)."

- [ ] #fpi-bridgeroot-abandoned-fork-check {Pre-prove `bridgeRoot` check, fold-prover-interface.md §4}

  > "Before proving, the core checks that the header's `bridgeRoot` equals the root derived from the aggregate's output registry and nullifier roots and the block's operation digest. A mismatch, for example a header carrying bridge state from an abandoned fork, fails as `HeaderCanonUnmet` rather than inside the circuit."

- [ ] #fpi-bundle-segment-order {Witness-bundle order and parent-root paths, fold-prover-interface.md §5}

  > "**Order.** The state-tree entries match the block's proof segments one to one, in the order the block is applied: `CoinbaseInsert`, then `MaturedCoinbaseInsert`, then the transaction segments (input deletes, output inserts, bridge segments), then class padding. Every segment carries a path, including coinbase, bridge and padding segments, not only those that touch a coin. **Which root the paths prove against.** The block circuit runs two folds over these segments: one proves each spent leaf is in the parent root R(H−1), the other computes the new root R′ from the parent root. [...] Only the parent-root siblings are sent; the prover rebuilds the changing ones by replaying the block's operations on a scratch tree."

- [ ] #fpi-reg-null-paths-against-parent-roots {Registry/nullifier paths prove against H−1 roots — no same-block visibility, fold-prover-interface.md §5 (disagrees with `#fp-7c-sequential-bridge-execution` and `#sc-bridge-sequential-visibility`)}

  > "**Registry and nullifier roots.** Registry and nullifier paths prove against the roots of the previous block, `registryRoot` and `nullifierRoot` at H−1, never against a root partway through the block. A later bridge operation in a block therefore does not see an earlier one's update: a lock cannot fund a release in the same block. With one bridge operation per block this follows automatically; the format fixes it as the rule."

- [ ] #fpi-maturing-coinbases-and-depths {Maturing coinbases and path depths in the bundle, fold-prover-interface.md §5}

  > "**Maturing coinbases.** For block `h` the bundle carries the coinbase preimages from ring slot `h % RING_SLOTS`, and the fold checks them against that slot's old leaf. **Depths.** State-tree paths have `STATE_DEPTH = 30` siblings on every network. Ring paths have `ring_depth` siblings: 7 on mainnet, 3 on regtest. The envelope records both, so a bundle built for the wrong depth is rejected cleanly instead of misread."

- [ ] #fpi-bundles-not-relayed {Bundles built locally from own state, fold-prover-interface.md §5.2}

  > "That is fine between a node and its own prover, but bundles never go over the peer network. Peers relay only blocks and aggregates, and each producer builds its own bundles from its own state."

- [ ] #fpi-native-prechecks-table {Core native pre-prove checks, fold-prover-interface.md §6 table}

  > "parent state root | the root rebuilt from a bundle path against the root in `prev_agg` | `SRootMismatch`; registry and nullifier | on a block without a bridge operation, the identity aggregate's roots against those in `prev_agg` | `StaleRegNull`; ring | the new ring root computed from the slot against the header | `StateRootUnreachable`; release (`screen::accept_release_stateless`) | release proof, its public inputs, registered parameters, balance, anchor, nullifier | `StateRootUnreachable`; header | proof-of-work, previous block and ring links, `bridgeRoot` | `HeaderCanonUnmet`; block trace | the witness trace against the block constraints | `BlockTraceUnsatisfiable`"

## docs/spec/specie-data-structures-spec.tex — Trees and Registry

- [ ] #ds-bridge-imt-definition {Definition of bridge indexed Merkle trees, Def. `def:bridgeimt`, §Trees}

  > "The registry and nullifier trees use the depth, capacity and node hash of Def.~\ref{def:depth}. Each occupied leaf stores a Word key and a successor $(\mathit{next\_index},\mathit{next\_value})$. [...] At genesis, slot~$0$ holds the tree-specific hashed sentinel with key zero and successor $(0,0)$; all other slots are $\EMPTY$. The next index $i_{\rm next}$ is initially $1$. Each tree admits at most $\mathrm{CAPACITY}-1$ real entries. Insertion of key $v$ requires a predecessor with key $u<v$ and either successor value $v_{\rm next}=0$ or $v<v_{\rm next}$. An insertion is invalid if its key already exists or $i_{\rm next}\ge\mathrm{CAPACITY}$. The new leaf occupies $i_{\rm next}$ and inherits the predecessor's former successor; the predecessor is repointed to $(i_{\rm next},v)$, and $i_{\rm next}$ increments. Both leaf changes determine the new root."

- [ ] #ds-imt-disconnect-rewind {IMT disconnect behaviour, Def. `def:bridgeimt`, §Trees}

  > "Entries are never deleted on the canonical chain. Disconnect removes the block's appends, restores predecessor pointers and rewinds $i_{\rm next}$ (Rule~\ref{rule:reorg}). Leaf encodings and permitted in-place updates are defined separately for each tree."

- [ ] #ds-nullifier-set {Definition of nullifier set, Def. `def:nullifierset`, §Trees}

  > "The nullifier set follows Def.~\ref{def:bridgeimt}, with root $\mathit{nullifierRoot}$. For a release from $\mathit{chain\_id}$ with nullifier $\mathit{nf}$, its stored key is $v=\htwo(\mathit{chain\_id},\htwo(\mathit{nf},[\mathrm{DOM\_NULLIFIER},0^{11}]))$. [...] Only insertion and predecessor-pointer updates are permitted. Implementations MUST reproduce \path{conformance/nullifier_kats.json}, including the genesis root."

- [ ] #ds-registry-leaf-commits {Bridge registry leaf encoding, Def. `def:registry`, §Registry}

  > "A registered leaf for key $\mathit{chain\_id}$ with successor $(\mathit{next\_index},\mathit{next\_value})$ commits $\mathit{anchor\_state}$, a reserved monotonicity counter [...], $64$-bit $\mathit{balance}$ [...], and reserved $\mathit{last\_advance\_height}$ [...]. $\mathit{mutable} := \htwo(\mathit{anchor\_state},\ \mathit{aux})$, $\mathrm{leaf} := \htwo(\htwo(\mathit{chain\_id},\ \mathit{mutable}),\ \htwo(\mathit{next\_value},\ [\,\mathit{next\_index},0^{11}\,]))$." — "The parameters are immutable for the lifetime of this identity."

- [ ] #ds-registry-reserve-updates {Reserve updates rule, Def. `def:registry` ¶"Reserve updates"}

  > "Locks credit and releases debit the $64$-bit balance in place, preserving the leaf's key, successor and static-anchor fields (Rule~\ref{rule:staticanchor}). A lock credit is valid only if $\mathit{balance}+a_{\mathrm{lock}}<2^{64}$, using exact integer arithmetic. Release eligibility and debit follow Rule~\ref{rule:bridgein}(0), (4)."

- [ ] #ds-static-anchor {Consensus rule `rule:staticanchor`, §"Static anchors and reserved update machinery"}

  > "The encoded fields $\mathit{mono}$, $\mathit{last\_advance\_height}$, $\mathit{recovery\_rule}$ and $\mathit{staleness\_window}$ are reserved. [...] this rules version defines no anchor-update or recovery operation. [Static anchor] Every permitted operation, including balance updates and registry splices, MUST preserve $\mathit{anchor\_state}$, the monotonicity counter and $\mathit{last\_advance\_height}$ on every existing registered leaf."

## docs/spec/specie-data-structures-spec.tex — Block validity and the state transition

- [ ] #ds-header-validity {Consensus rule `rule:headervalid`}

  > "A header MUST satisfy PoW (Def.~\ref{def:pow}) and the difficulty-target requirements of Def.~\ref{def:nbits}. At $h>0$, \texttt{hashPrevBlock} MUST identify a valid parent header, and the timestamp MUST exceed the median of the nearest $\min(h,11)$ ancestor timestamps. [...] Genesis has no MTP lower bound. Activation additionally requires time eligibility under Rule~\ref{rule:futuretime}."

- [ ] #ds-future-time-activation {Consensus rule `rule:futuretime`}

  > "Let $\texttt{MAX\_FUTURE\_BLOCK\_TIME}=7200$ seconds. At local system time $t_{\mathrm{now}}$, a block is eligible for activation only if $\texttt{nTime}\le t_{\mathrm{now}}+\texttt{MAX\_FUTURE\_BLOCK\_TIME}$. A block exceeding this bound may be stored but MUST NOT activate or contribute work to fork choice until it becomes eligible. It is not permanently invalid; eligibility changes as local time advances."

- [ ] #ds-bridge-position {Consensus rule `rule:bridgeposition`}

  > "A block MUST contain at most $\texttt{MAX\_BRIDGE\_PROOFS}$ bridge operations in total: $n_{\mathrm{v2}}+n_{\mathrm{v3}}+n_{\mathrm{rel}}\le\texttt{MAX\_BRIDGE\_PROOFS}$ [...], and at most $\texttt{MAX\_RELEASE\_BATCHES}$ batch release proofs [...]. All $\texttt{txVersion}{=}2$ lock and $\texttt{txVersion}{=}3$ registration transactions in a block MUST form a contiguous suffix of the transaction list: no $\texttt{txVersion}{=}1$ transaction may appear after any $\texttt{txVersion}{=}2$ or $\texttt{txVersion}{=}3$ transaction. A block violating this suffix order is invalid (\texttt{BridgeTxNotLast})."

- [ ] #ds-basefee-recompute {Consensus rule `rule:basefee`, recompute obligation and base step}

  > "The header field \texttt{baseFee} is $b(h)$. A header whose \texttt{baseFee} $\ne$ the prescribed value is invalid (\texttt{BaseFeeWrong}). Genesis: $b(0)=\FFEE$. [...] Full nodes MUST independently recompute the prescribed update and reject a mismatch. The base step uses $(b(0),B(0),L(0))=(\FFEE,0,0)$; $B(0)=L(0)=0$ are sentinels, not metrics of the genesis body."

- [ ] #ds-independence {Consensus rule `rule:indep`}

  > "All transactions validate against the same $R_{\mathrm{prev}}$ (the parent header's \texttt{stateRoot}) and the including block's base fee $b$: (i) $\forall\, \mathit{tx} \in \mathit{txs}:\ \Valid_{\mathit{tx}}(\mathit{tx}; R_{\mathrm{prev}}, b,h)$; (ii) the block's recorded input slots satisfy Def.~\ref{def:placement}~P2."

- [ ] #ds-block-transition {Consensus rule `rule:transition`}

  > "Starting from the parent's state, ring, registry and nullifier roots: 1. Apply the state updates in P5's order: matured coinbase insertion, transactions in body order, then released-coin insertion. Enforce P1--P9 (Def.~\ref{def:placement}). 2. Pop the maturity slot and replace it with this block's coinbase commitments (Def.~\ref{def:ring}); the popped list is empty for $h\le 2^{d_{\rm ring}}$. 3. Apply all bridge operations sequentially in canonical block order (Rule~\ref{rule:bridgeposition}): first every $\texttt{txVersion}{=}2$ lock credit and $\texttt{txVersion}{=}3$ registration insert in transaction order, then every op-$4$ release debit and chain-separated nullifier-IMT insertion [...] in release-section order. Each operation reads the registry and nullifier roots exiting the preceding operation."

- [ ] #ds-transition-roots-equal-header {Consensus rule `rule:transition`, root equality}

  > "For each registered spend layer $c$, applying the block's operations in sequence yields net balance update $\mathit{balance}'[c]=\mathit{balance}[c]+\sum_{\text{lock at }c} a_{\mathrm{lock}}-\sum_{\text{release at }c} a$, subject to every intermediate release satisfying $\mathit{balance}_{\mathrm{cur}}[c]\ge a$ at its step in the sequence (Rule~\ref{rule:bridgein}(4)). The resulting state and ring roots MUST equal \texttt{stateRoot} and \texttt{ringRoot}, respectively. The resulting registry and nullifier roots, together with this block's $\mathit{bridgeOpDigest}$, MUST give \texttt{bridgeRoot} under its header-commitment formula (Def.~\ref{def:bridgeroot})."

- [ ] #ds-reorg-exact-inversion {Consensus rule `rule:reorg`}

  > "Implementations MUST support exact inversion: $\mathrm{disconnect}(\mathit{block})$ restores the precise prior state --- all committed roots ($R$, $Q$, $\mathit{registryRoot}$, $\mathit{nullifierRoot}$) and the separate off-root append-only next indices $i_{\rm next}$ of the registry and the nullifier set ($S$ carries no allocator state: its placement is block data, Def.~\ref{def:placement} P8). $\mathrm{connect}(B);\mathrm{disconnect}(B)$ is a root-exact round trip. A disconnected block's nullifier appends are deleted, its predecessors' successor pointers restored, and $i_{\rm next}$ rewound (Def.~\ref{def:bridgeimt}). On a reorg the chain aggregate is recomputed for the new tip (\S\ref{sec:proofs})."

## docs/spec/specie-data-structures-spec.tex — Activation and fork choice

- [ ] #ds-activation-definition {Definition of activation and connectable prefix, §"Activation and fork choice" preamble}

  > "To activate a block is to connect it to the node's selected active chain and apply its state transition; merely storing a header, body or proof is not activation. A connectable prefix is a chain prefix without gaps in parent linkage whose blocks are available, natively valid, time-eligible under Rule~\ref{rule:futuretime} and covered as required by Rule~\ref{rule:aggproof}."

- [ ] #ds-header-transition-consistency {Consensus rule `rule:join`}

  > "The prior state root is the parent's \texttt{stateRoot} ($R_{\mathrm{genesis}}$ for genesis). The transition MUST produce the roots committed by the header (Rule~\ref{rule:transition}). Full nodes MUST re-execute the transition, compare the committed roots and enforce all native validity rules. Connecting it to the active chain additionally requires the activation precondition in Rule~\ref{rule:aggproof}."

- [ ] #ds-forkchoice-cumwork {Consensus rule `rule:forkchoice`}

  > "The greatest valid non-genesis height is $\texttt{HIST\_MAX\_HEIGHT}$; a higher block cannot activate under this rules version. For a non-genesis block $B$ with decoded target $T_B$, define $\mathrm{work}(B)=\lfloor 2^{256}/(T_B+1)\rfloor$, $\mathrm{cumWork}(B)=\mathrm{cumWork}(\mathrm{parent}(B))+\mathrm{work}(B)$, with genesis cumulative work zero. Arithmetic is exact and MUST NOT wrap. Fork choice compares cumulative work only across connectable prefixes whose activation respects Rule~\ref{rule:btcfinality}. A node changes its active chain only to a prefix with strictly greater cumulative work."

- [ ] #ds-btc-anchor-acceptance {Definition of Bitcoin anchor acceptance, Def. `def:btcanchor`}

  > "A node accepts an anchor only after it has verified the transaction identifier and Merkle inclusion against the greatest-work valid Bitcoin-mainnet header chain [...] and $h_{\rm btc,tip}-h_{\rm btc,anchor}+1\ge\valBTCAnchorConfirmations$. The node MUST also have the natively validated block at $H$ on its active Specie chain, MUST obtain exactly $\mathit{id}_H$ from that block, and its active chain MUST extend to height at least $H+\valBTCFinalizationDepth$ (equivalently, at least $\valBTCFinalizationDepth$ validated successors of the block at $H$). An anchor that fails any comparison has no effect; one awaiting the successor depth is reconsidered as the active chain advances."

- [ ] #ds-btc-anchor-script-form {Definition of the Bitcoin anchor output script, Def. `def:btcanchor`}

  > "A Bitcoin anchor is an output script [...] with no trailing opcode or byte. The first two bytes encode \texttt{OP\_RETURN} and the minimal direct push of the $\valBTCAnchorPayloadBytes$-byte payload. The $4$-byte magic binds each anchor to its Specie network (\texttt{SPCA} on mainnet, \texttt{SPCT} on testnet, \texttt{SPCR} on regtest); outputs carrying another network's magic are ignored. When a Bitcoin transaction contains multiple outputs matching the node's network magic, every such output is evaluated."

- [ ] #ds-btc-anchor-bitcoin-header-chain-rules {Bitcoin header-chain validity behind anchor acceptance, Def. `def:btcanchor`}

  > "A node accepts an anchor only after it has verified the transaction identifier and Merkle inclusion against the greatest-work valid Bitcoin-mainnet header chain (enforcing proof of work, retarget difficulty, block version $\ge 4$, median-time-past, and the $2$-hour future-time bound) and \[ h_{\rm btc,tip}-h_{\rm btc,anchor}+1\ge\valBTCAnchorConfirmations. \]"

- [ ] #ds-btcfinality-confirmation-count-start {Confirmation counting, Consensus rule `rule:btcfinality`}

  > "The confirmation count starts at one for the Bitcoin block containing the anchor."

- [ ] #ds-btcfinality-floor-raise {Consensus rule `rule:btcfinality`, floor maintenance}

  > "Each node maintains a durable, monotonic \emph{finality floor} $F$, initially zero. Accepting a Bitcoin anchor $(H,\mathit{id}_H)$ sets $F:=\max(F,H)$ once every check in Def.~\ref{def:btcanchor} succeeds, including the $\valBTCFinalizationDepth$-successor Specie depth. Those checks---Bitcoin inclusion and confirmation depth, the active-chain identifier at $H$, and the Specie successor depth---are rechecked atomically with respect to chain changes before the new floor is persisted."

- [ ] #ds-btcfinality-no-raise-preconditions {Consensus rule `rule:btcfinality`, settled-chain preconditions}

  > "To prevent an eclipsed or stale node from pinning its floor onto a low-work ASERT-decayed fork, a node MUST NOT raise $F$ while the greatest-work known header has strictly greater cumulative work than the active tip and its branch forks below $H$, or while the cumulative work of the successors above $H$ is less than $\lfloor\valBTCFinalizationDepth/2\rfloor$ times the work of the block at $H$. Once those settled-chain and work preconditions hold, eligibility is a block-depth rule rather than a wall-clock observation interval, and an anchor awaiting sync or depth remains eligible for later reconsideration."

- [ ] #ds-btcfinality-no-disconnect-below-floor {Consensus rule `rule:btcfinality`, reorg restriction}

  > "A node MUST NOT activate a branch whose fork with its active chain is below $F$; equivalently, it MUST NOT disconnect a block at height at most $F$, regardless of the candidate branch's work. An anchor may restrict a node's later fork choice but MUST NOT cause it to select a branch, validate a block or replace native validation. Missing anchor information does not invalidate a block and does not lower $F$."

- [ ] #ds-aggproof-activation {Consensus rule `rule:aggproof`, activation precondition}

  > "A block $B$ at height $N>\valAGGLAG$ MUST NOT activate until the node holds a verified aggregate for a block $A$ on the same branch with $\mathrm{height}(A)\ge N-\valAGGLAG$. Here ``same branch'' means $A=B$, $A$ is an ancestor of $B$, or $B$ is an ancestor of $A$; sharing only a common ancestor is insufficient. Heights $N\le\valAGGLAG$ are exempt from this coverage requirement."

- [ ] #ds-aggproof-connectable-prefix {Consensus rule `rule:aggproof`, connectable prefix}

  > "Activation requires a connectable prefix. Headers beyond a connectable prefix may be retained, but their work does not make the prefix eligible to displace the active chain. An unactivated block may be stored as the parent of a candidate descendant; it cannot be skipped when connecting that descendant."

- [ ] #ds-aggproof-verifier-bindings {Consensus rule `rule:aggproof`, external verifier obligations}

  > "The external aggregate verifier MUST: 1. check the framing, size and proof under Def.~\ref{def:aggwire}; 2. bind its public inputs to independently derived chain values: the genesis state root and header identifier; $A$'s \texttt{stateRoot}, \texttt{hashPow} and height; native cumulative work at $A$; the \texttt{network\_id} of the bound genesis identifier; and $\mathrm{root}(F_1)$ recomputed from the bound genesis identifier (\S\ref{sec:hist})."

- [ ] #ds-aggproof-deferral {Consensus rule `rule:aggproof`, deferral and fork choice}

  > "Nodes MUST defer activation for missing coverage without marking the block or its descendants permanently invalid. There is no native-validation fallback. Nodes MUST re-evaluate coverage when a suitable aggregate arrives and for the branch considered during fork choice or reorganization. Coverage from an abandoned branch counts only where the same-branch condition still holds. Nodes MUST reject malformed, oversized, invalid or incorrectly bound aggregate objects using the aggregate diagnostics in \S\ref{sec:reasons}; such an object alone does not invalidate the block it names. A local verifier failure establishes neither proof nor block invalidity."

## docs/spec/specie-data-structures-spec.tex — The state tree

- [ ] #ds-state-tree-definition {Definition of state tree $S$, §"The state tree"}

  > "$S$ is a fixed-depth binary sparse Merkle tree keyed by slot index. Each occupied slot holds one coin commitment; an empty slot holds $\EMPTY$. Equal commitments at different slots represent distinct coins. Spending clears the recorded slot."

- [ ] #ds-placement-p2-p3 {Explicit placement P2 and P3, Def. `def:placement`}

  > "Let $S_{\mathrm{prev}}$ be the parent state with root $R_{\mathrm{prev}}$, and $S_{\mathrm{run}}$ that state after the preceding operations in P5 order. Every placement MUST satisfy: [...] P2 (input). $S_{\mathrm{prev}}[i]=C_{\mathrm{in}}$ (\texttt{InputSlotMismatch}) and $i$ has not already been consumed in this block (\texttt{InputSlotConsumed}). [...] P3 (insert). $S_{\mathrm{prev}}[i]=\EMPTY$ and $S_{\mathrm{run}}[i]=\EMPTY$ (\texttt{OutputSlotOccupied}). An insertion with no eligible slot is invalid."

- [ ] #ds-placement-p5-order {Explicit placement P5 operation order, Def. `def:placement`}

  > "P5 (order). Apply operations and compute \texttt{executionRoot} (Def.~\ref{def:execroot}) in this order: (1) matured coinbase inserts in ring-pop order, with $\mathit{tx\_index}=0$; (2) transactions $k=1,\ldots,n_{\mathrm{tx}}$ in body order, each with input deletions, output insertions, then its version-$2$ lock or version-$3$ registration operation; (3) all releases in release-section order [...], each with $\mathit{tx\_index}=n_{\mathrm{tx}}$. The block's own coinbase enters the ring, not $S$. Commuting writes MAY be reordered only if P2/P3 are evaluated as if applied in this order."

- [ ] #ds-placement-p8-reorg {Explicit placement P8 reorganization, Def. `def:placement`}

  > "P8 (reorganization). After a reorganization the producer MUST choose placement against the new parent, not reuse cached slots. Disconnect restores consumed leaves at their recorded slots and clears created leaves (Rule~\ref{rule:reorg})."

- [ ] #ds-ops-parent-root-checks {Definition of operations, Def. `def:ops`}

  > "Spends MUST prove $\Mem(C,i,R_{\mathrm{prev}})$; inserts MUST prove $\NonMem(i,R_{\mathrm{prev}})$ (Rule~\ref{rule:indep}). These are parent-root checks; the running state and its root advance by authenticated leaf updates in P5 order, subject to P2/P3. Registry and nullifier inserts instead use the two-leaf splices of Def.~\ref{def:bridgeimt}."

- [ ] #ds-empty-root {Definition of root, Def. `def:stateroot`}

  > "$R=\mathrm{root}(S)$, computed by Def.~\ref{def:depth}. The empty-tree root is $z_{d_{\rm state}}$, where $z_0=\EMPTY$ and $z_{k+1}=\htwo(z_k,z_k)$."

## docs/spec/specie-data-structures-spec.tex — Block header and coinbase ring

- [ ] #ds-header-roots {Header root fields and parent-root supply, Def. `def:header`}

  > "\texttt{stateRoot} | the new state root $R'$; the prior root is the parent's \texttt{stateRoot}; \texttt{ringRoot} | the new coinbase-ring root $Q'$; \texttt{executionRoot} | bound by the composed block proof; \texttt{bridgeRoot} | bridge trees and this block's bridge-op digest; \texttt{baseFee} | $b(h)$, from the parent" — "The parent header supplies $R_{\mathrm{prev}}$ and $Q_{\mathrm{prev}}$; genesis roots are specified in Chapter~\ref{sec:params}. Registry and nullifier roots are committed together with the bridge-op digest by $\texttt{bridgeRoot}$ (Def.~\ref{def:bridgeroot})."

- [ ] #ds-bridgeroot-commitment {Definition of bridge header commitment, Def. `def:bridgeroot`}

  > "$\mathit{bridgeStateRoot} = \htwo(\htwo(\mathit{registryRoot},\ \mathit{nullifierRoot}),\ [\mathrm{DOM\_BRIDGE\_ROOT},0^{11}])$, $\mathit{bridgeRoot} = \htwo(\mathit{bridgeStateRoot},\ \mathit{bridgeOpDigest})$, $\mathit{bridgeOpDigest}$ is $\mathrm{fold}(0^{12};\cdot)$ over this block's lock, release and registration execution leaves in Def.~\ref{def:placement}~P5 order; it is $0^{12}$ if none."

- [ ] #ds-header-identifier {Definition of header identifier, Def. `def:hdrid`}

  > "The header identifier is \texttt{hashPow} (Def.~\ref{def:pow}). \texttt{hashPrevBlock} of a child is the parent's \texttt{hashPow}."

- [ ] #ds-coinbase-ring {Definition of coinbase maturity ring, Def. `def:ring`}

  > "At height $h\ge1$, pop slot $h\bmod2^{d_{\rm ring}}$, then replace its contents with block $h$'s coinbase commitments in output order. For $h\le2^{d_{\rm ring}}$ the popped list is empty; otherwise it is block $h-2^{d_{\rm ring}}$'s coinbase. Insert the popped coins into $S$ in that order, using the body's matured slots (Def.~\ref{def:bodygrammar}). The updated ring root $Q'$ MUST equal the header's $\texttt{ringRoot}$. A coinbase created at height $h$ is first spendable at height $h+2^{d_{\rm ring}}+1$, since a coin inserted at maturity cannot be spent in the same block (P2)."

- [ ] #ds-ring-genesis {Coinbase ring genesis, Def. `def:ring`}

  > "Genesis has all slots empty, so $Q_{\mathrm{genesis}}=z_{d_{\rm ring}+1}$ under Def.~\ref{def:stateroot}'s zero ladder (\S\ref{app:kat})."

## docs/spec/specie-data-structures-spec.tex — Chain aggregate and history accumulator

- [ ] #ds-chainagg-state-continuity {Chain aggregate state continuity, Def. `def:chainagg`}

  > "Each block's entering $(R, Q, \mathit{registryRoot}, \mathit{nullifierRoot})$ MUST equal the previous aggregate's latest values; each block's $\texttt{hashPrevBlock}$ MUST equal the previous $\mathit{id}_{\mathrm{latest}}$; $\mathit{cum\_work}$ MUST advance by that block's work. The base case pins $R_{\mathrm{genesis}}$, $Q_{\mathrm{genesis}}$, the sentinel-initialized registry and nullifier roots (Defs.~\ref{def:registry}, \ref{def:nullifierset}), and $\mathit{id}_{\mathrm{genesis}}$. $\mathit{bridgeRoot}_{\mathrm{latest}}$ is derived from the latest bridge state and the tip's bridge-op-digest."

- [ ] #ds-chainagg-public-inputs {Chain aggregate public-input layout, Def. `def:chainagg` table}

  > "$[0,12)$ $R_{\mathrm{genesis}}$; $[12,24)$ $R_{\mathrm{latest}}$; $[24,40)$ $\mathit{id}_{\mathrm{genesis}}$; $[40,56)$ $\mathit{id}_{\mathrm{latest}}$; $[56,72)$ Cumulative work, sixteen little-endian $16$-bit limbs; $72$ Height (number of non-genesis blocks aggregated); $[73,85)$, $[85,97)$ $Q_{\mathrm{genesis}}$, $Q_{\mathrm{latest}}$; $[97,109)$, $[109,121)$ Initial and latest registry roots; $[121,133)$, $[133,145)$ Initial and latest nullifier roots; $145$, $146$ Latest base fee [...]; $147$, $148$ Latest fee occupancy $B(h)$ and $L(h)$; $[149,151)$ \texttt{network\_id}; $[151,163)$ $\mathrm{root}(F_1)$, derived from $\mathit{id}_{\mathrm{genesis}}$ and checked by the verifier; $[163,451)$ History frontier $\mathit{hist\_peaks}_{\mathrm{latest}}$: $24$ Words in increasing peak-index order"

- [ ] #ds-chainagg-no-bridge-op-identity {Chain aggregate bridge identity case, Def. `def:chainagg`}

  > "When $\mathit{bridgeOpDigest}=0^{12}$ (a block with no bridge operations), the chain aggregate constrains $\mathit{registryRoot}_{\mathrm{next}}=\mathit{registryRoot}_{\mathrm{prev}}$ and $\mathit{nullifierRoot}_{\mathrm{next}}=\mathit{nullifierRoot}_{\mathrm{prev}}$ directly without requiring an identity bridge-aggregate proof. When $\mathit{bridgeOpDigest}\ne 0^{12}$, the chain aggregate verifies one batched bridge-block proof that establishes the sequential registry and nullifier transitions over all $1\le k\le\texttt{MAX\_BRIDGE\_PROOFS}$ bridge operations (Rule~\ref{rule:transition}) [...]."

- [ ] #ds-aggwire-separate-object {Aggregate wire object, Def. `def:aggwire`}

  > "The complete object MUST be at most $\texttt{MAX\_AGG\_SIZE}$ bytes. Verifiers MUST reject oversized objects before parsing and reject a different magic or version. [...] The aggregate is a separate object, excluded from header preimages and block identifiers; it need not accompany each block or be included in block serialization."

- [ ] #ds-hist-mmr-overview {History accumulator overview, §`sec:hist`}

  > "The aggregate carries a Poseidon2 Merkle Mountain Range over header identifiers. Constants: $\texttt{HIST\_PEAKS}$ frontier entries, $\texttt{HIST\_MAX\_HEIGHT}$ ($= 2^{24}-2$), and the domain tags $\mathrm{DOM\_HIST\_LEAF}$, $\mathrm{DOM\_HIST\_NODE}$, $\mathrm{DOM\_HIST\_BAG}$. Pinned by \path{conformance/history_accumulator_kats.json}."

- [ ] #ds-hist-leaf-node-bag {Definition of history leaf, node, bagging, Def. `def:histleaf`}

  > "$\mathrm{leaf}(\mathit{id}) = \Hsh([\mathrm{DOM\_HIST\_LEAF},\ g_{\mathit{id}},\ 0^{7}])[0:12]$, $\mathrm{node}(l, r) = \htwo(\htwo(l,r),[\mathrm{DOM\_HIST\_NODE},0^{11}])$, $\mathrm{bag}(p, a) = \htwo(\htwo(p,a),[\mathrm{DOM\_HIST\_BAG},0^{11}])$, where $l,r$ are the left and right child Words, $p$ is a peak Word, and $a$ the bagging accumulator."

- [ ] #ds-hist-frontier-append {Definition of frontier and append, Def. `def:histappend`}

  > "$F_n$ has $\texttt{HIST\_PEAKS}$ entries and count $0\le n\le2^{24}-1$. Entry $i$ holds a height-$i$ peak iff bit $i$ of $n$ is set; otherwise it is zero. Determine occupancy from $n$, never from an entry's value. Leaf $h$ is $\mathrm{leaf}(\mathit{id}_h)$, including genesis at $h=0$; thus $F_1$ has only entry~0 occupied. To append leaf Word $x$: 1. Reject $n>\texttt{HIST\_MAX\_HEIGHT}$; set $c=x$. 2. Visit entries $i=0,\ldots,\texttt{HIST\_PEAKS}-1$ using bits of the entering count $n$. If bit $i$ is set, set $c=\mathrm{node}(F_n[i],c)$ and clear that entry. Otherwise store $c$ in entry $i$ and stop; higher entries remain unchanged. 3. Reject carry beyond the last entry; increment the count to $n+1$. For $\mathrm{root}(F_n)$, start with $a=[\mathrm{DOM\_HIST\_BAG},n,0^{10}]$. Visit occupied entries in descending order, setting $a=\mathrm{bag}(F_n[i],a)$; return $a$."

- [ ] #ds-hist-append-rule {Consensus rule `rule:histappend`}

  > "For block $h$, the aggregate MUST enforce $1\le h\le\texttt{HIST\_MAX\_HEIGHT}$ and append $\mathrm{leaf}(\mathit{id}_h)$ to $F_h$ using the aggregate-verified identifier. The base step ($h=1$) derives $F_1$ from the genesis identifier; later steps use the preceding aggregate's frontier. The aggregate MUST expose $F_{h+1}$ as the latest frontier and re-derive $\mathit{hist\_anchor}=\mathrm{root}(F_1)$ from the genesis identifier at every step under Rule~\ref{rule:aggproof}. The merge schedule uses height bits $0$ through $23$; bits $24$ through $31$ MUST be zero."

- [ ] #ds-hist-receipt-verification {Definition of history inclusion receipt, Def. `def:histproof`}

  > "Receipts are not consensus objects. A receipt contains the claimed height $h$, the full header at $h$ and a sibling-Word list from leaf level upward. A verifier that accepts receipts MUST apply the following checks against a verified aggregate at height $h_{\rm tip}$: 1. Set $n=h_{\rm tip}+1$ and require $0\le h<n$. [...] 5. Require $c=\mathit{hist\_peaks}_{\mathrm{latest}}[k]$ of that verified aggregate. The claimed header is authenticated only if all checks pass. The verifier derives the peak, interval and orientation; it MUST NOT accept prover-selected positions. Verification uses the authenticated frontier, not a bagged root alone. A receipt is checked against its specific tip."

## docs/spec/specie-data-structures-spec.tex — Payloads

- [ ] #ds-payload-commitment-items {Definition of payload commitment, Def. `def:payload`}

  > "For a non-genesis block, the items are, in order: 1. Coinbase, when present: \texttt{u8} output count, then each amount (\texttt{u64}) and owner (Word), in output order. No salt or placement slot is included. 2. Matured slots: the \texttt{u32} count $n_{\mathrm{mat}}$, followed by the $n_{\mathrm{mat}}$ \texttt{u32} slots in ring-pop order [...]. This leaf is present even when $n_{\mathrm{mat}}=0$. 3. Transactions in body order, each encoded by \S\ref{sec:txwire}. 4. Releases in body order, each encoded by Def.~\ref{def:releaseleaf}. [...] $\texttt{payloadRoot}$ hashes this item projection, not the whole serialized body."

- [ ] #ds-release-leaf-prunable {Definition of release leaf and witness pruning permission, Def. `def:releaseleaf`}

  > "$\mathit{release\_leaf}=\mathrm{encode}(\mathit{release})\Vert\mathrm{SHA256}(\mathrm{encode}(\mathit{batch\_witness}))$. [...] Because the payload commitment hashes the witness bytes, nodes MAY prune raw batch-witness bytes after aggregate coverage without invalidating \texttt{payloadRoot}."

- [ ] #ds-body-grammar-matured-exact {Producer body grammar: matured slots and exact parse, Def. `def:bodygrammar`}

  > "Matured slots. \texttt{u32} $n_{\mathrm{mat}}$, then $n_{\mathrm{mat}}$ slots --- the destination slot of each coinbase output the ring pops at this height (Def.~\ref{def:ring}), in ring-pop order. The section is mandatory even when empty ($n_{\mathrm{mat}}=0$ for $h \le$ the ring size). $n_{\mathrm{mat}}$ MUST equal the popped count and be $\le \mathrm{MAXCB}$ (\texttt{MaturedCountMismatch}). [...] The parse is exact: a short or long body, a missing or out-of-range section, a count over its bound, trailing bytes or a non-canonical Word is invalid (\texttt{BodyMalformed}). Re-serialization of an accepted body MUST reproduce its bytes exactly."

## docs/spec/specie-data-structures-spec.tex — Proof of work and difficulty

- [ ] #ds-asert-anchor-block1 {Definition of difficulty adjustment (ASERT), Def. `def:asert`}

  > "The absolutely scheduled exponentially rising targets (ASERT) rule uses $T(h)=\texttt{MAX\_TARGET}$ at heights $0$ and $1$. For $h\ge2$, use the parent timestamp $t_{\rm parent}$ and anchor $(h_a,t_a,T_a)=(1,t_1,\texttt{MAX\_TARGET})$, where $t_1$ is block~1's own timestamp. [...] Set the header's $\texttt{nBits}=\mathrm{CompactEncode}(T(h))$. Implementations MUST reproduce \path{conformance/difficulty_kats.json}."

- [ ] #ds-nbits-decoded-target {Definition of `nBits` and decoded target, Def. `def:nbits`}

  > "A header MUST have $\texttt{nBits}=\mathrm{CompactEncode}(T(h))$ (Def.~\ref{def:asert}) and a decoded target $T_{\rm dec}$ satisfying $0<T_{\rm dec}\le\texttt{MAX\_TARGET}$. PoW uses $T_{\rm dec}$, not the pre-encoding target $T(h)$."

- [ ] #ds-compact-decode {Definition of compact-target decoding `CompactDecode`, Def. `def:nbits`}

  > "For the unsigned $32$-bit compact encoding $n=\texttt{nBits}$, set $e=n\gg24$ and $m=n\mathbin{\&}\mathtt{0x007fffff}$. Reject if the sign bit $\mathtt{0x00800000}$ is set or $e>32$. Decode using integer arithmetic: \[ \mathrm{CompactDecode}(n)= \begin{cases} m\gg8(3-e),&e\le3,\\ m\ll8(e-3),&e>3. \end{cases} \]"

- [ ] #ds-compact-encode {Definition of compact-target encoding `CompactEncode`, Def. `def:nbits`}

  > "For $T>0$, define $\mathrm{bitlen}(T)=\lfloor\log_2 T\rfloor+1$. The encoding $\mathrm{CompactEncode}(T)$ is: 1. Set $n_{\rm bytes}=\lceil\mathrm{bitlen}(T)/8\rceil$. 2. Set $m=T\ll8(3-n_{\rm bytes})$ if $n_{\rm bytes}\le3$; otherwise $m=T\gg8(n_{\rm bytes}-3)$. 3. If $m\mathbin{\&}\mathtt{0x00800000}\ne0$, set $m=m\gg8$ and $n_{\rm bytes}=n_{\rm bytes}+1$. 4. Return $(n_{\rm bytes}\ll24)\mathbin{|}m$."

- [ ] #ds-powdigest-canonical-roots {Definition of the PoW digest, Def. `def:powdigest`}

  > "Construct a limb sequence from the complete header of Def.~\ref{def:header}: 1. Start with $\mathrm{DOM\_POW}$. 2. Append every header field in wire order. Scalars contribute their $16$-bit limbs, least-significant first: two per $32$-bit field and four per $64$-bit field. A $32$-byte digest $u$ contributes $u[2i]+2^8u[2i+1]$ for $i=0,\ldots,15$. Each Word root contributes its twelve native field limbs; reject non-canonical root limbs before evaluating PoW (Def.~\ref{def:word}). 3. The sequence has $\valPOWLIMBS$ meaningful limbs. Append zeros to $\valPOWWORDS\times12$ limbs and split into $\valPOWWORDS$ consecutive Words $W_k$. Set $\mathit{pow\_digest}=\mathrm{fold}(W_0;W_1,\ldots,W_{\valPOWWORDS-1})$. [...] No extra seed or length Word is folded."

- [ ] #ds-pow-predicate {Definition of proof of work and `hashPow`, Def. `def:pow`}

  > "Let $B$ be the complete $\valHEADERBYTES$-byte header, and $P$ its serialized PoW digest. Compute the ordinary, unkeyed $32$-byte BLAKE3 hash: \[ \texttt{hashPow}=\text{$\mathrm{BLAKE3}$}\bigl( \mathrm{BE32}(\mathrm{DOM\_POW\_OUTER})\Vert \mathrm{LE32}(\valHEADERBYTES)\Vert B\Vert P\bigr). \] [...] A header satisfies PoW if and only if its Word roots have canonical encodings and \[ \sum_{i=0}^{31}\texttt{hashPow}[i]\,2^{8i}\le\mathrm{CompactDecode}(\texttt{nBits}), \] with a valid target under Def.~\ref{def:nbits}. Genesis uses the same hash and PoW predicate."

## docs/spec/specie-data-structures-spec.tex — Launch parameters (genesis and signing domain)

- [ ] #ds-genesis-state {Genesis definition, §"Launch parameters"}

  > "Genesis has height zero, no coinbase, transactions or releases, and no registered spend layers. It has no serialized producer body. Its parent identifier is $0^{32}$ and its base fee is $\FFEE$. Its payload root is the value fixed in the network-designated genesis header. Its state and ring are empty. Genesis roots for ring depth $7$ are listed in \S\ref{app:kat}. The configured genesis header MUST satisfy the header rules, including PoW."

- [ ] #ds-fork-schedule-in-reorgs {Signing-domain schedule applies during historical validation and reorgs, §"Transaction signing domain"}

  > "At inclusion height $h$, the entry with greatest activation height $\le h$ applies, including during historical validation and reorgs. [...] Native signature validation and the composed block proof MUST bind the digest to the configured pair at the authenticated block height. Transactions MUST NOT select either value; neither is a transaction wire field."

## docs/spec/specie-data-structures-spec.tex — Registration and Release

- [ ] #ds-registration-insert-initial {Consensus rule `rule:bridgeregister`, uniqueness and initial leaf}

  > "(3) Uniqueness. $\mathit{chain\_id}$ is absent from the carried $\mathit{registryRoot}$ (Def.~\ref{def:registry}); a $\mathit{chain\_id}$ already registered is invalid (\texttt{BridgeRegisterDuplicate}). [...] Successful registration inserts the leaf of Def.~\ref{def:registry} with $\mathit{balance}=0$, $\mathit{anchor\_state}=\mathit{anchor\_genesis}$, monotonicity counter zero and $\mathit{last\_advance\_height}=0$. The registration is applied against the carried $\mathit{registryRoot}$ only after envelope~(2), duplicate~(3) and fee~(4) checks succeed."

- [ ] #ds-release-params-from-opening {Consensus rule `rule:bridgein`(1), parameters read from bound opening}

  > "The values $\mathit{burn\_contract}=P_0$, $\mathit{anchor\_genesis}=P_1$ and $\mathit{release\_vk\_commit}=P_3$ are read from this bound opening and from nowhere else, with $P_1=\mathit{registered\_leaf.anchor\_state}$ under Rules~\ref{rule:bridgeregister} and~\ref{rule:staticanchor}. A batch with a failed parameter or anchor binding is invalid (\texttt{ParamMismatch})."

- [ ] #ds-release-no-replay {Consensus rule `rule:bridgein`(3)}

  > "(3) No replay. Applied sequentially in block order, each release's key $v$ derived by Def.~\ref{def:nullifierset} from $(\mathit{chain\_id},\mathit{nf})$ is absent from the running nullifier tree and is inserted by that release. A release whose key already exists in the tree or repeats an earlier release in the same block is invalid (\texttt{BridgeReleaseReplayedNullifier})."

- [ ] #ds-release-reserve-decrement {Consensus rule `rule:bridgein`(4)}

  > "(4) Reserve decrement. Applied sequentially in block order against the running registry balance after this block's registrations and locks (Rule~\ref{rule:transition}), each release satisfies $\mathit{balance}[\mathit{chain\_id}]\ge a$ (\texttt{BridgeReleaseReserveUnderflow}) and sets $\mathit{balance}'[\mathit{chain\_id}]=\mathit{balance}[\mathit{chain\_id}]-a$; all other chains' balances and every $\mathit{anchor\_state}$ are unchanged."

- [ ] #ds-reasons-parent-unavailable {Failures outside the numbered enums: parent unavailable and capacity, §`sec:reasons`}

  > "Parent unavailable | Do not accept until the parent and required ancestry are available and validated. Deferral or parent retrieval is node policy; absence alone does not prove invalidity." — "Registry or nullifier capacity exhausted | Reject the insertion at capacity (Def.~\ref{def:bridgeimt}). No \texttt{BlockReject} ordinal is assigned." — "Reject every validity-rule violation, including failures with no assigned code. Codes are not fork-choice inputs"

## docs/spec/SPEC-COMPANION.md

- [ ] #sc-reorg-restore-imt-inext {Rationale: reorg state for S vs bridge IMTs, SPEC-COMPANION.md §6}

  > "Explicit placement applies to `S` only. Producer slot-allocation policy on `S` (such as reusing the smallest freed slot before advancing the high-water mark) is local policy; consensus accepts any placement satisfying P1–P9 (`def:placement`), so `S` carries no consensus allocator state. By contrast, the bridge registry and nullifier indexed Merkle trees allocate leaves strictly append-only at their off-root next indices `i_next`, which are checked in-circuit (`def:bridgeimt`, `def:bridgeallocation`). On a reorganization (`rule:reorg`), nodes must therefore restore both the bridge tree roots and their `i_next` counters, whereas `S` needs only its prior tree entries and root."

- [ ] #sc-coinbase-ring-maturity {Rationale: coinbase maturity ring, SPEC-COMPANION.md §6}

  > "Coinbase maturity uses a fixed depth-7 ring tree `Q` (`128` slots, `def:ring`) rather than storing a creation height inside every leaf of `S`. [...] A coinbase created at height `h` pops from slot `h mod 128` into `S` during block `h + 128`; because transactions validate against the parent state root (`rule:indep`), it is first spendable at height `h + 129`. Coinbase salts are fixed deterministically from `(height, output_index)` (`rule:cbsalt`) so miners cannot grind coinbase commitments and matured insertions remain verifiable from height and output order alone."

- [ ] #sc-agg-lag-deferral {Rationale: aggregate lag and deferral, SPEC-COMPANION.md §9}

  > "A block at height `N > 6` cannot activate until the node holds a verified chain aggregate covering height at least `N − 6` on the same branch (`rule:aggproof`). [...] Missing coverage defers activation without marking the block permanently invalid, so transient prover delays do not condemn honest chains; at the same time, there is no native-only fallback, keeping full nodes and proof-trusting clients on the same provable chain. [...] Releases are invalid at heights `h ≤ 6` (`rule:releaseheight`) because coverage begins once `h − AGG_LAG ≥ 1`."

- [ ] #sc-history-occupancy-from-count {Rationale: history accumulator occupancy, SPEC-COMPANION.md §9}

  > "Each aggregate step appends the verified block identifier to a 24-peak Poseidon2 Merkle Mountain Range (`sec:hist`, `def:histappend`, `rule:histappend`), supporting heights up to `HIST_MAX_HEIGHT = 2²⁴ − 2` [...]. This lets light clients and external payment systems verify `O(log n)` historical block inclusion receipts (`def:histproof`) against the aggregate tip without downloading the full header chain. Peak occupancy is determined strictly from the bits of the leaf count `n` rather than testing peaks for zero, preventing a zero-valued hash from corrupting carry propagation."

- [ ] #sc-finality-fork-choice-restriction {Rationale: Bitcoin-anchored finality, SPEC-COMPANION.md §10}

  > "Fork choice selects the most-work eligible fully valid chain that preserves the node's Bitcoin-finalized prefix (`rule:btcfinality`, `rule:forkchoice`). A recursive chain aggregate attests validity and cumulative work, not finality [...]. A node advances its durable monotonic finality floor `F` only after verifying both `6` Bitcoin mainnet confirmations and `6` Specie successor blocks on its own natively validated active chain. An anchor is strictly a fork-choice restriction: it never validates a block, selects an unvalidated branch, or invalidates a chain when anchor data is unavailable."

- [ ] #sc-bridge-sequential-visibility {Rationale: sequential bridge ops visibility, SPEC-COMPANION.md §11}

  > "Bridge operations in a block apply sequentially in canonical order (`rule:transition`): locks and registrations execute in transaction order before releases, so a same-block registration or lock is visible to later bridge operations in the same block."

- [ ] #sc-futuretime-temporary-gate {Rationale: future-time as temporary gate, SPEC-COMPANION.md §12}

  > "`rule:futuretime` makes the local-clock bound (`MAX_FUTURE_BLOCK_TIME = 7,200` seconds) a temporary activation gate rather than permanent invalidity. Full nodes may also apply a transport framing cap in addition to the consensus `MAX_PAYLOAD` body limit (`rule:bodysize`)."

- [ ] #sc-body-retention-pruning {Body-retention convention, SPEC-COMPANION.md §12}

  > "Nodes retain block bodies needed for synchronization, proof generation, audit, and bridge reads. Pruned nodes may discard older bodies under local policy; serving historical bodies or proving historical segments requires an archive that retains them."

## docs/design-tradeoffs.md

- [ ] #dt-local-finality-split-risk {Trade-off 9: Bitcoin-anchored local finality, design-tradeoffs.md §9}

  > "**Trade-off:** Bitcoin `OP_RETURN` anchoring sets an optional, local, irreversible finality floor on each node. It provides no global Byzantine agreement: under a severe partition or withheld majority fork, two honest nodes could in principle finalize conflicting branches, and there is no governance override. [...] Random anchors cannot move a node's floor: a node only advances its floor for a block already on its own natively validated active chain with at least 6 Specie confirmations and 6 Bitcoin confirmations. **Residual boundary:** Conflicting anchors raise a persistent operator alert without overriding the floor; resolving a true partition requires out-of-band operator coordination and a wipe-and-resync."

- [ ] #dt-full-node-reexecution {Trade-off 14: full-node native re-execution, design-tradeoffs.md §14}

  > "Full-node native re-execution provides defense in depth so the proof system is a succinctness accelerator rather than a single point of failure. **Residual boundary & upgrade path:** Because full nodes never trust a proof over native re-execution, a proof forgery cannot steal native coins on full nodes; it only degrades instant proof-trusting light clients back to waiting for finalized re-execution."

## docs/security/SECURITY-PROPERTIES.md

- [ ] #sp-inv-provenance {Invariant INV-PROVENANCE}

  > "Every occupied live-coin slot originates from a matured coinbase, a valid transaction output or a verified release. A forward transition removes it only through a valid spend. Disconnect restores the preceding state."

- [ ] #sp-inv-fixed-r-independence {Invariant INV-FIXED-R-INDEPENDENCE}

  > "Every transaction input in a block is authenticated against the same parent state root. An output created in a block cannot be spent in that block, and no input slot is consumed more than once in the block."

- [ ] #sp-inv-state-capacity-reuse {Invariant INV-STATE-CAPACITY, slot reuse}

  > "Spent slots become reusable in the following block. `CAPACITY` therefore bounds simultaneous state occupancy, not cumulative insertions."

- [ ] #sp-inv-exactness {Invariant INV-EXACTNESS}

  > "For a node-validated block, the header's `payloadRoot` commits to the canonical payload items. The proof binds `executionRoot` and the state, ring, registry and nullifier transitions to the header, covering maturation, transactions, releases and ring replacement. Registered anchors remain unchanged. Native validation must check `payloadRoot` against the executed body's payload; the aggregate proof alone does not establish that binding. A proof-trusting client that verifies only the chain aggregate therefore relies on native validators, or its own payload check, to bind `payloadRoot` to the executed body."

- [ ] #sp-inv-continuity {Invariant INV-CONTINUITY}

  > "Each block enters with its parent’s state, ring, registry and nullifier roots. The aggregate threads those roots, header identifiers, heights and cumulative work from the configured genesis values."

- [ ] #sp-inv-canonicity {Invariant INV-CANONICITY}

  > "Among eligible connected prefixes, fork choice ranks exact cumulative work $\operatorname{cum\_work}=\sum_{h=1}^{n}\lfloor 2^{256}/(\operatorname{target}_h+1)\rfloor$, where each target is decoded from that header’s `nBits`. Work does not excuse a failed validity rule."

- [ ] #sp-inv-bitcoin-finality {Invariant INV-BITCOIN-FINALITY, floor semantics}

  > "After a node accepts a Bitcoin anchor at height $H$, its durable finality floor is at least $H$ and it never activates a branch that disconnects a block at or below $H$. Anchor acceptance requires Bitcoin-mainnet inclusion and confirmation, equality with the node's own natively validated block identifier at $H$, and at least six validated Specie successors of that block (the active chain extends to height at least $H+6$). Progress of the floor requires an anchor publisher and Bitcoin visibility; neither is required for block validity."

- [ ] #sp-finality-persist-before-rely {INV-BITCOIN-FINALITY, node handling of anchor observations}

  > "The publisher and sidecar supply anchor observations, not authority to raise the floor. The node verifies transaction inclusion and confirmation depth on its valid, greatest-work Bitcoin-mainnet header chain, checks the commitment against its own active Specie block at that height, then rechecks both conditions when raising the floor. It persists the new floor before relying on it. Bitcoin header verification begins at a configured checkpoint, whose earlier history the node cannot establish from later headers alone. An anchor does not switch the active branch, skip native block validation or automatically lower an established floor after a Bitcoin reorganization."

- [ ] #sp-finality-local-guarantee {INV-BITCOIN-FINALITY, local guarantee and residual}

  > "This is a local guarantee. Cross-chain settlement assumes economically relevant validating nodes converge on the same native-valid prefix before finalizing it. Equal floor heights alone do not identify the same history. Finalization additionally requires a minimum Specie depth: the floor rises to $H$ only once the active chain extends at least six blocks beyond $H$, rechecked atomically before persistence, with a pending anchor reconsidered as the chain advances. [...] It bounds but does not remove the residual: a partition outlasting the depth, or a short finalization race, can still leave conflicting floors, which is why convergence of the relevant nodes before pinning remains assumed."

- [ ] #sp-inv-no-replay {Invariant INV-NO-REPLAY}

  > "A chain-separated nullifier key is inserted at most once along a forward branch. Each accepted insertion proves absence against the carried nullifier state. Only disconnect can undo an insertion. The registered foreign verifier binds each admissible burn to its prescribed nullifier."

- [ ] #sp-inv-registration-immutability {Invariant INV-REGISTRATION-IMMUTABILITY}

  > "Balance changes and sorted-pointer splices preserve a registered chain’s parameters and static anchor."

- [ ] #sp-inv-registry-permanence {Invariant INV-REGISTRY-PERMANENCE}

  > "Forward transitions never delete registry entries. Disconnect reverses the mutations of the disconnected block."

## docs/security/anchor-conflict-runbook.md

- [ ] #acr-conflict-no-reorg-no-halt {Node behaviour on anchor conflict, anchor-conflict-runbook.md §"What the node has already done"}

  > "It **did not reorg** to the anchored block, and it **did not halt**. It keeps running and serving its own valid local chain. (Auto-halting on this would be a cheap network-wide DoS, since case 1 is attacker-triggerable for the price of one Bitcoin transaction — so the node deliberately does not.) It **latched a durable alert** (survives restart) and exposes `finality_contested` so cautious downstream consumers can pause by their own policy. Nothing clears it except your explicit ack."

- [ ] #acr-clearanchoralert-scope {`clearanchoralert` semantics, anchor-conflict-runbook.md §"Step 2a"}

  > "**Acknowledge the alert:** `clearanchoralert <H>` (pass the conflict height to confirm you are clearing the one you investigated, not a newer one). This does not touch fork choice or the floor — it only dismisses the alert."

- [ ] #acr-floor-irreversible {Floor irreversibility, anchor-conflict-runbook.md §"Why recovery uses wipe-and-resync"}

  > "There is deliberately **no** RPC or configuration flag to lower the finality floor. Floor irreversibility is the property that prevents an attacker or compromised anchoring sidecar from undoing finality; recovering a stranded node after a minority finality split requires wiping the diverged local state and resyncing on the canonical chain."

- [ ] #acr-conflict-surfaces {Where an anchor conflict is surfaced to operators and consumers, anchor-conflict-runbook.md §"When you see this"}

  > "`getfinalityinfo` reports `finality_contested: true` (with an `anchor_conflict` object), `getblockchaininfo` / `getmininginfo` / `getnetworkinfo` (and `specie-cli -getinfo`) carry an `ANCHOR CONFLICT …` warning, and `debug.log` has an `ANCHOR CONFLICT at Specie height H …` line."

- [ ] #acr-conflict-definition {Definition of an anchor conflict, anchor-conflict-runbook.md §"What it means"}

  > "A **Bitcoin-confirmed** anchor (real PoW behind it, buried ≥6 Bitcoin confirmations on your node's own PoW-verified Bitcoin chain) committed a Specie block at height `H` whose id (`hashPow`) **disagrees** with the block *your* node validated at `H`. Two different blocks at one height — a fork — and someone spent real Bitcoin to anchor the *other* one. It is one of exactly two situations, and **your node cannot tell which from local data**: 1. **Attacker / competing chain** — an adversary anchored a block from a fork you are *not* on, trying to get nodes to treat it as final. Your branch is the honest one. 2. **You are on the minority / dead fork** — the network actually continued on the anchored branch (e.g. after a partition that outlasted the 6-block depth gate), and *you* are stranded."

- [ ] #acr-minority-fork-recovery-procedure {Operator recovery procedure on the minority fork, anchor-conflict-runbook.md §"Step 2b"}

  > "The finality floor is **deliberately irreversible** (that is what stops an attacker from undoing finality), so **there is no \"lower the floor\" command and the node cannot auto-recover.** [...] 1. Coordinate with other operators / the project to confirm the canonical branch. 2. Stop the node. 3. Re-establish it on the canonical branch from a trusted starting point the network agrees on — in practice, wipe the diverged local state and resync (or start from a known-good checkpoint for the canonical branch). The finality floor then rebuilds correctly on the right history. 4. Once back on the canonical chain, the stale alert is gone with the reset state (or `clearanchoralert` it)."

- [ ] #acr-no-automatic-fix {Rationale: conflicts are not auto-resolved, anchor-conflict-runbook.md §"Why there is no automatic fix"}

  > "A conflict is the symptom that anchoring's **convergence assumption was violated** (a partition outlasted the depth gate). Its resolution is **operational/social, not algorithmic** — an automated rule might \"resolve\" it onto the attacker's chain. That is the whole reason it is an alert, not an auto-action."

## docs/security/bridge-in-trust-record.md

- [ ] #bitr-verifier-failure-posture {Release-verifier boundary and failure posture, bridge-in-trust-record.md §3}

  > "The node isolates release verification behind `ReleaseVerifier`: `NullReleaseVerifier` (default) | Always returns `RELEASE_VERIFIER_UNAVAILABLE` (`-100`). `FoldReleaseVerifier` | Links `libspecie_fold` (`SPECIE_HAVE_FOLD`) and calls `specie_accept_batch_release_stateless`. [...] The return code polarity separates submitter faults from local verifier failures: `0`: valid (`Foldable`). `> 0`: submitter-fault verdict [...]. `< 0`: local or ABI error (`-1` null/short buffer, `-2` non-canonical Word, `-3` caught internal panic, `-100` verifier unavailable). On value-bearing networks, local verifier unavailability or internal errors fail closed rather than accepting an unverified release, and a Rust-free build keeping `NullReleaseVerifier` refuses to accept releases at connect."

## docs/security/REJECT-REASON-CHANNELS.md

- [ ] #rrc-matured-count-mismatch {Block reject `MaturedCountMismatch` enforcement, REJECT-REASON-CHANNELS.md "Block reasons"}

  > "`MaturedCountMismatch` | AIR and fold | Matured inserts correspond to the coinbase entries popped from the ring; the body parser checks their count."

- [ ] #rrc-reserve-underflow-running-reserve {Bridge reject `ReserveUnderflow` checks the running reserve, REJECT-REASON-CHANNELS.md "Bridge release and registration"}

  > "`ReserveUnderflow` | AIR, fold, native | The running reserve (after same-block registrations and locks) covers the gross debit `a`."

- [ ] #rrc-replayed-nullifier-duplicate-register {Bridge rejects for nullifier replay and duplicate registration, REJECT-REASON-CHANNELS.md "Bridge release and registration"}

  > "`ReplayedNullifier` | Fold and native | The nullifier is absent before insertion. register `Duplicate` | Fold and native | The new chain identifier is absent from the registry."

## docs/papers/specie-security.tex

- [ ] #paper-sec-anchor-conflict-alert {Anchoring behaviour and conflicting anchors, §"Chain continuity, fork choice and Bitcoin finality"}

  > "A node advances its durable, monotonic finality floor to height \(H\) only after verifying that: (i)~the commitment matches a block on its own natively validated active chain at height \(H\), (ii)~the Bitcoin transaction has at least \(6\) confirmations on the node's Bitcoin header chain, and (iii)~the anchored Specie block is buried by at least \(6\) validated Specie successors. Once set, the node refuses any reorganization disconnecting a block at or below \(H\). Conflicting anchors for a different block at or below the floor raise a persistent operator alert without overriding the floor."

## docs/spec/bitcoin-anchor-profile.json

- [ ] #bap-confirmation-and-depth-params {Normative anchor profile parameters, bitcoin-anchor-profile.json}

  > "\"bitcoin_network\": \"mainnet\", [...] \"anchor_magic_by_network\": { \"mainnet\": \"SPCA\", \"testnet\": \"SPCT\", \"regtest\": \"SPCR\" }, \"anchor_version\": 1, \"script_prefix_hex\": \"6a2d\", \"anchor_payload_bytes\": 45, \"minimum_confirmations\": 6, \"minimum_specie_depth\": 6, \"commitment\": \"specie_header_identifier\""

## Code-level design contracts (header doc comments the specs defer to) — block storage, coin state and journals

- [ ] #code-blockdb-linearization-journals-unpruned {BlockDB contract, header comment in `node/src/storage/block_db.hpp`}

  > "BlockDB: the block index, committed-tip pointer and mutation journal in one LevelDB. The committed-tip pointer (height, hash, coin-state root) is the single linearization point: a connect or disconnect commit is one synced WriteBatch holding the index entry and tip flip. Journals are never pruned. While reorg depth is unbounded (finality comes only from the Bitcoin anchor floor) any pruning depth D would make a deeper reorg find a journal missing, halting the node. A prune must arrive together with a reinstated reorg-depth bound at least as large."

- [ ] #code-blockdb-format-status {BlockDB format check contract, `node/src/storage/block_db.hpp`}

  > "// Result of the on-disk format version check; only Ok and Stamped may proceed. enum class FormatStatus { Ok, Stamped, UnversionedData, MalformedMarker, UnsupportedVersion, StorageError, StampFailed }; // Stamps a fresh database or validates the stored format version; call right after construction."

- [ ] #code-storageerror-classes {StorageError hierarchy and per-class handling contract, `node/consensus/state_engine.hpp`}

  > "// Base of every storage fault; what() is \"<site>: <detail>\". struct StorageError : std::runtime_error [...] // Device failure (leveldb IOError); transient, the node halts and retries on restart. struct LdbIoError : StorageError [...] // Device returned unacceptable bytes; durable, the node refuses the root and reindexes from blocks. struct LdbCorruptError : StorageError [...] // Thrown by every entry point of a poisoned or never-opened engine; cause names the original class. struct EnginePoisoned : StorageError { enum class Cause { Io, Corrupt, NotOpened }; [...] }"

- [ ] #code-state-engine-not-deployed {State engine deployment status, header comment in `node/consensus/state_engine.hpp`}

  > "State-persistence engine: a node-store-backed reimplementation of the compact state tree (state_tree.hpp), keyed by NodeId (exact position: height and prefix). MapBackend and MemBackend are in-memory; LdbBackend is a durable leveldb backend (built with SPECIE_HAVE_LEVELDB). All plug into one Backend seam. The authoritative tree is differentially checked against StateTree::root() at the API boundary. [...] The engine is not yet the consensus-deployed tree."

- [ ] #code-icoinstate-rejected-consistent {ICoinState status contract, `node/src/ledger/i_coin_state.hpp`}

  > "// Result of a coin-state operation; REJECTED means consensus-invalid, not a state fault. enum class CoinStateStatus { OK = 0, MALFORMED = 1, IO_ERROR = 2, CORRUPT = 3, // REJECTED means the transition is consensus-invalid; the state is left consistent. // Callers reject the block and never treat it as a coin-state fault. REJECTED = 4 };"

- [ ] #code-icoinstate-apply-revert-contract {ICoinState apply/revert/forward contract, `node/src/ledger/i_coin_state.hpp`}

  > "// Callers must preserve the order of PlacedBlock: allocator holes depend on create order. // Applies a block at its recorded slots, returning the new root and a revert record. [ApplyPlaced] // Exactly undoes a placed apply from its record, or fails with no mutation. [RevertPlaced] // Replays a recorded placement onto the parent state during recovery roll-forward. [ApplyPlacedRecordForward] // Makes the current in-memory state crash-durable. [Checkpoint] // Returns the root of the last successful checkpoint, which a restart recovers to. [PersistedRoot]"

- [ ] #code-icoinstate-allocator-off-root {ICoinState allocator state and torn-state verdicts, `node/src/ledger/i_coin_state.hpp`}

  > "// Resets the state in place to its last durable checkpoint; false on I/O error. [Reopen] // Startup torn-state verdicts; Count is a terminal sentinel and never a verdict. enum class Consistency { Ok, MissingHighWater, FreeIndexOutOfRange, MapCountMismatch, TreeLeafMismatch, BadNodeHash, MapTreeMismatch, HoleSetNotCanonical, LiveSlotMarkedEmpty, Count }; // Detects a torn durable state (cheap, or full when deep); a failure requires reindex. [...] // Test-only copy of the index allocator state, which the root does not reflect."

- [ ] #code-coinstate-checkpoint-atomic {CoinState checkpoint contract, header comment in `node/src/ledger/coin_state.hpp`}

  > "CoinState: the durable ICoinState implementation, a C++ sparse-Merkle coin-state store. It owns a lazily loaded leveldb node store: one atomic write batch plus sync per checkpoint, lazy cold start, and a bounded-RAM cache. The root matches the ICoinState contract. [...] Each instance is independent (no process-global singleton). [...] All calls come from the commit path, which the chain state manager serializes behind cs_main."

- [ ] #code-body-store-torn-tail {BodyStore framing and torn-tail contract, header comment in `node/src/chainstate/body_store.hpp`}

  > "On the connect path WriteBody stores the body and the returned position goes into the block index entry. The body is fsynced before the index commit (body-before-commit durability). Each record is framed magic | size | payload | sha256(payload). The trailing hash makes torn-tail detection sound: files are pre-allocated in zero-filled chunks, so a record killed mid-write has its claimed size physically present (real prefix plus zeros). A length check would accept it; the hash rejects it. On open the store resumes after the leading run of intact records in the active file." — "// Truncation is refused (*ok false) on I/O error or when it would cut committed data; treat as a halt."

- [ ] #code-ledger-journal-exact-index {Revert-journal codec and exact-index rationale, header comment in `node/src/ledger/ledger_journal.hpp`}

  > "// Wire codec for the revert journals the node persists with each block checkpoint. // The index-keyed root depends on the whole index->commitment map, so a revert must restore each // coin's exact original index; re-allocating the smallest free index would change the root. // The journal is therefore an ordered log of allocator events in apply order; // revert reads it backwards. // //   journal := entry_count : u32 LE || entry_count x (ev : u8 || index : u64 LE || commitment : 48 B) //   commitment = a Word: 12 limbs, each a canonical u32 LE; total length = 4 + 57 * entry_count. // // Also frames the placed record (placed journal + allocator journal) for exact recovery. // Decoding is strict: any other length or an out-of-range event tag is rejected."

## Code-level design contracts (header doc comments the specs defer to) — crash recovery and block index rebuild

- [ ] #code-state-recovery-three-roots {Coin-state crash recovery contract, header comments in `node/src/chainstate/state_recovery.hpp` and `recovery.hpp`}

  > "The coin state is at one of three roots relative to the committed tip P: in sync, behind by one block (a disconnect crash), or ahead by one block (a connect crash). Recovery rolls it the single step to P, or reports a last-resort failure. Recovery is idempotent." — "RepairBodyStore handles the block-body files: it drops a torn uncommitted tail. [...] // Drops a torn uncommitted body tail; false means refuse to continue (halt)."

- [ ] #code-persistence-graft-rebuild {Restart-time block index rebuild contract, header comment in `node/src/chainstate/chain_persistence_graft.hpp`}

  > "Rebuilds the in-memory block index from persisted entries, including off-main forks and failed marks, and sets the active tip to the committed tip pointer. Both functions require ::cs_main [...]. // Rebuilds the whole index into an empty manager; false means startup must be refused. // Reloads failed-marked blocks missing after the rebuild; returns the count, normally 0."

- [ ] #code-state-recovery-impl-cases {Coin-state recovery cases, file header of `node/src/chainstate/state_recovery.cpp` and `recovery.hpp`}

  > "// Implements coin-state recovery: reconciles the coin state with the committed tip after a crash. // The coin state may be in sync, one block behind (disconnect crash, rolled forward by re-applying // the tip block's journal) or one block ahead (connect crash, rolled back by reverting the block // named by the pending-connect marker). Any other root is unrecoverable (LAST_RESORT)." — "// Outcome of reconciling the coin-state root with the committed tip. enum class RecoveryResult { FRESH, IN_SYNC, REPAIRED_BEHIND, REPAIRED_AHEAD, LAST_RESORT, }; [...] // Rolls the coin state one step to the committed tip and checkpoints, or returns LAST_RESORT."

- [ ] #code-recovery-fresh-requires-no-index {Fresh-store classification, comment in `RecoverCoinState()` (`node/src/chainstate/state_recovery.cpp`)}

  > "// A genesis state root alone does not prove a fresh store: a real chain before coinbase maturity // is also at genesis root. Require no block-index entries as well."

- [ ] #code-recovery-deep-check-before-replay {Deep consistency check before any recovery replay, comment in `RecoverCoinState()` (`node/src/chainstate/state_recovery.cpp`)}

  > "// Deep-check the recovered state before any replay: replaying onto a desynced allocator aborts, // so a torn checkpoint must take the controlled LAST_RESORT path instead."

- [ ] #code-recovery-rollforward-recorded-placement {Roll-forward re-applies the recorded placement, comment in `ApplyJournalIs()` (`node/src/chainstate/state_recovery.cpp`)}

  > "// Roll-forward re-applies the recorded placement, not a re-derived one, so a peer's valid // non-policy placement reproduces the recorded root. A failure leaves the engine partial: discard it."

## Code-level design contracts (header doc comments the specs defer to) — block commit, transition and commit sinks

- [ ] #code-block-commit-validation-order {BlockCommit connect/disconnect path and check order, header comment in `node/src/chainstate/block_commit.hpp`}

  > "// BlockCommit: the atomic connect and disconnect path for a block. // It ties block-body storage and the block database to the coin-state ABI in a fixed order. // Validation runs cheap checks before expensive ones: structure, signatures, expiry, the ledger // value gate, then the bridge apply with its bridgeRoot check, then the coin-state apply. // The value gate accepts a lock only to a chain registered by the previous block or earlier in this // block; the bridge apply then runs registrations, locks and releases in block order."

- [ ] #code-commitresult-fault-vs-verdict {`CommitResult` classes, comments in `node/src/chainstate/block_commit.hpp`}

  > "// Outcome of Connect or Disconnect, separating verdicts on the block from local engine faults. enum class CommitResult { OK, STRUCTURE_FAIL, SIGNATURE_FAIL, VALUE_FAIL, EXPIRED_FAIL, STATE_MISMATCH, BRIDGE_MISMATCH, // Local engine fault, not a verdict on the block: callers must halt and never mark the block failed. STATE_MISMATCH_POISONED, COINSTATE_ERR, COINSTATE_REJECTED, // Local configuration fault: halt. A bad proof or unregistered release chain is VALUE_FAIL instead. RELEASE_VERIFY_UNAVAILABLE, JOURNAL_MISSING, BODY_WRITE_FAIL, DB_WRITE_FAIL, DB_READ_FAIL, };"

- [ ] #code-state-commit-sink-interface {`IStateCommitSink` contract, header comments in `node/src/chainstate/state_commit_sink.hpp`}

  > "// IStateCommitSink: the hook the chainstate manager's tip-update path (ConnectTip / DisconnectTip) // calls to drive the durable state commit (BlockCommit steps C1-C6 on connect, D1-D5 on disconnect). // Fork choice depends only on this interface, not on the concrete commit implementation, which in // turn depends on the block index. The live node wires the coin-state-backed sink; tests wire a // trivial sink that always commits." — "// Admission-time verdict on a block's parent-relative roots, computed without committing. enum class AdmissionVerdict { MATCH, TORN, LIE, DEFER }; [...] enum class Result { COMMITTED, REJECT_INVALID, ENGINE_POISONED, // The stored body did not reproduce the PoW-valid header, so this is not a verdict on the block: // the connect parks it without condemning the block or punishing a peer. BODY_MISMATCH, }; // Durably commits the block's body and state transition before the tip advances. [...] // Durably reverts the current tip block before the tip moves back."

- [ ] #code-state-commit-sink-permissive-defaults {`IStateCommitSink` default methods, `node/src/chainstate/state_commit_sink.hpp`}

  > "// Durably records a block as invalid; false means the mark is not durable. virtual bool OnInvalidBlock(const ::CBlockIndex& index) { (void)index; return true; } // Durably clears a block's failed mark; false means the clear is not durable. virtual bool OnReconsiderBlock(const ::CBlockIndex& index) { (void)index; return true; } // Checks the block's parent-relative roots without committing; default admits. virtual AdmissionVerdict VerifyRootsForAdmission(const ::CBlockIndex& index) { (void)index; return AdmissionVerdict::MATCH; } // Confirmed-state membership: 1 live, 0 absent, negative on error; caller holds cs_main. virtual int IsLive(const uint8_t*) const { return -1; } // Whether the sink can obtain a connectable body for the block. virtual bool HasConnectableBody(const ::CBlockIndex&) const { return true; } // Classifies the block's body state; connectability is derived from this. virtual BodyResolution ClassifyBody(const ::CBlockIndex&) const { return BodyResolution::Durable; }"

- [ ] #code-block-transition-canonical-order {Canonical op order for one block, header comment in `node/src/chainstate/block_transition.hpp`}

  > "// Block state-transition derivation. One canonical op list per block drives both the coin-state // leaf-effects (giving the new state root) and the executionRoot (op-digest MD-fold). def:execroot // // Canonical op order must match the prover's BlockAir, since executionRoot is an order-sensitive fold: //   1. matured-coinbase inserts (tx_index 0) //   2. per transaction in block order: input deletes, output inserts, then its own tx-sourced bridge //      op (lock or register), all sharing that transaction's tx_index //   3. trailing payload-sourced releases (tx_index = the final tx count) // The block's own coinbase enters the maturity ring and matures into the state later. // rule:releaseheight is applied at op-list construction."

- [ ] #code-block-transition-release-ramp-single-source {Release-ramp drop at a single source, comments in `node/src/chainstate/block_transition.hpp`}

  > "// spec: rule:releaseheight // A release at height <= AGG_LAG is a ramp no-op and is dropped here, at the single source, so // effects, executionRoot and the bridge digest all agree. height has no default. [...] // Builds the canonical op list for a block; false if matured_cb and bb.matured_slots disagree in // count or exceed MAXCB, a commitment cannot be derived, or a release fails its gate."

- [ ] #code-coinbase-ring-derived-no-store {Coinbase-maturity ring derived from chain history, header comment in `node/src/chainstate/coinbase_ring.hpp`}

  > "// Coinbase-maturity ring: the node-side structure that holds coinbase outputs until they mature. // A coinbase enters the ring at slot (height mod N) and becomes spendable N blocks later, when its // slot is popped. N is the slot count and the per-chain maturity (mainnet and testnet 128 = 2^7, // regtest 8 = 2^3). N must be a power of two. // The algorithm matches the vendored state-tree ring (leaf = fold of a slot's coinbase commitments, // root = Merkle root over the N slot leaves) but takes the slot count at runtime; at N = 128 the // result is byte-identical to the reference ring. // The ring is a pure function of the last N blocks' coinbase commitments, so the node derives it from // chain history and keeps no separate durable ring store."

## Code-level design contracts (header doc comments the specs defer to) — chain selection and finality floor

- [ ] #code-finality-floor-monotonic-ram {Finality floor RAM monotonicity, comment in `node/src/chainstate/chainstate_manager.hpp`}

  > "// Raises the Bitcoin-final height below which reorgs are refused; never lowers it. void SetFinalityFloor(int64_t height) [...] { // spec: rule:btcfinality // The floor only rises, so a stale or duplicate anchor push cannot lower finality. if (height > m_finality_floor) m_finality_floor = height; }"

- [ ] #code-finality-floor-persistence {Finality floor and anchor-conflict persistence, comments in `node/src/storage/block_db.hpp`}

  > "// Persists the monotonic Bitcoin-final height (legacy bare-height form); false on DB error. [WriteFinalityFloor] [...] // True iff the finality-floor key exists, even when its value is malformed. [HasFinalityFloorKey] // spec: rule:btcfinality // Durably latches Bitcoin-anchor conflicts as a bounded list until an operator clears by height. [AnchorConflictRecord] [...] // Durably persists verified Bitcoin SPV headers so restarts resume from the prior best-work tip. [BtcSpvHeaderRecord]"

- [ ] #code-vendored-chainstate-oracle {Vendored Bitcoin fork-choice oracle, header comment in `node/src/chainstate/vendor/vendored_chainstate.hpp`}

  > "The fork-choice cluster (FindMostWorkChain / TryAddBlockIndexCandidate / PruneBlockIndexCandidates) is forked VERBATIM from validation.cpp (3112–3174, 3723–3753) with ONLY the seam member-access adapted — this is where Bitcoin's work-sorted candidate set replaces Specie's leaf FindMostWorkCandidate. The cutover this was built toward was CLOSED as not needed [...], so the live CSM owns activation and always will unless that decision is revisited. This class is NOT dead code: it is the oracle in test/unit/chainstate/csm_vendor_differential_tests.cpp, which asserts Specie's fork choice picks the same tip as Bitcoin's verbatim code over a shared block index."

- [ ] #code-anchor-checkpoint-gate-params {Weak-subjectivity checkpoint parameters and gate injection, comments in `node/src/chainstate/chainparams.hpp` and `chainstate_manager.hpp`}

  > "// Consensus-critical constants that all nodes of one network must share. struct ConsensusParams { [...] uint64_t nAnchorFloorHeight{0}; std::array<uint8_t, 48> anchorFloorRoot{}; }; [...] // Parameters of one network: consensus values, port, genesis header, seeds, anchor checkpoint." — "// spec: rule:aggproof // Installs the predicate that withholds blocks not yet covered by an aggregate proof. void SetCoverageGate(...) [...] // Installs the check that a block at the checkpoint height commits the shipped root. void SetAnchorCheckpointGate(...)"

- [ ] #code-anchor-watcher-floor-state-machine {Finality-floor state machine, header comments in `node/src/anchor/anchor_watcher.h`}

  > "// Logic layer of Bitcoin anchoring: anchor extraction and the finality-floor state machine. [...] AnchorState ingests observed anchors and advances a Bitcoin-final height only when the // anchor id matches this node's own validated block at that height, the anchor is buried deep enough // on Bitcoin, and the active tip has reached H + k (rule:btcfinality). A wrong-id anchor is inert // and a conflicting one is flagged, never followed. The floor is a hard fork-choice guard: no reorg // goes below it. [...] // Advances the floor iff the anchor self-confirms, is deep on Bitcoin, and the tip is at H + k. [...] // True iff a reorg keeping fork_height does not disconnect the floor block or anything below."

- [ ] #code-floor-raise-settled-chain-gates {Settled-chain and successor-work gates at the raise, comments in `NodeContext::RaiseFinalityFloorForBtcAnchorEx()` (`node/src/node/node_context.cpp`)}

  > "// spec: rule:btcfinality // Settled-chain and successor-work gates: refuse to raise the irreversible finality floor // while a heavier known header branch forks below H or while successor work is insufficient. [...] // Require the successors above H to carry at least half of k full-difficulty blocks of work so // ASERT-decayed cheap successors on a stale/eclipsed fork cannot satisfy the depth gate."

- [ ] #code-floor-refused-branch {Floor-refused heaviest branch exposed to RPC, comment in `node/src/chainstate/chainstate_manager.hpp`}

  > "// Heaviest valid branch refused solely by the finality floor, exposed to RPC/warnings. struct FloorRefusedBranch { uint256 tip_hash{}; int tip_height{0}; int fork_height{0}; [...]"

## Code-level design contracts (header doc comments the specs defer to) — anchor evidence, Bitcoin SPV chain and sidecar feed

- [ ] #code-anchor-codec-permissionless {Anchor wire codec contract, header comment in `node/src/anchor/anchor.h`}

  > "// Bitcoin-anchoring (delayed finality) wire format and codec. // An anchor is an OP_RETURN output in a Bitcoin transaction publishing (Specie height H, id_H), where // id_H is the 32-byte header identifier of the validated Specie block at H. A node that observes an // anchor matching its own validated block at H treats H as final and will not reorg past it. // Anchoring is permissionless: a wrong-id anchor matches no validated block and is inert. // This file is the pure, deterministic codec only; the watcher and finality logic live elsewhere. // spec: def:btcanchor, def:hdrid"

- [ ] #code-anchor-verify-node-reverifies {SPV verification and node-side intake re-check, header comment in `node/src/anchor/anchor_verify.h`}

  > "// Bitcoin SPV verification of Specie anchors, plus the node-side intake re-check. // // An anchor (an OP_RETURN payload tagged SPCA) counts only if the Bitcoin transaction carrying it is // Merkle-included in a header this node PoW-validated, on the most-work chain, buried at least a // minimum depth. Depth and inclusion come from the tracked header chain, never from a Bitcoin RPC's // claims. VerifiedAnchor is the candidate the sidecar submits; the node then re-verifies the Bitcoin // crypto itself and self-confirms that the anchor id equals its own block's hashPow at that height."

- [ ] #code-anchor-txid-and-output-decoding {Txid computation and anchor-output decoding, comments in `node/src/anchor/anchor_verify.h`}

  > "// Bitcoin txid: double-SHA256 of the non-witness serialization (witness is stripped first). [...] // Returns the legacy (non-witness) serialization of a tx; non-segwit or malformed input is unchanged. [...] // Parses outputs and decodes every matching vout scriptPubKey, not a raw byte scan, so magic bytes // in a scriptSig or witness cannot shadow real OP_RETURN outputs. // Returns all valid anchor outputs of a raw tx matching expected_magic in output order. [...] // Decodes the first valid anchor output of a raw tx matching expected_magic; nullopt if none."

- [ ] #code-anchor-intake-status-precedence {Node-side intake outcomes and summary precedence, comments in `node/src/anchor/anchor_verify.h`}

  > "// Outcome of node-side anchor intake, including the crypto failures before state ingestion. enum class IntakeStatus { BadPoW, NotIncluded, NoAnchor, Advanced, AlreadyFinal, NotDeepEnough, NotYetValidated, Conflict, AwaitingSpecieDepth, // spec: rule:btcfinality }; [...] // spec: rule:btcfinality // Re-verifies every matching anchor output in a submitted Bitcoin transaction against the node's // own chain; returns one IntakeResult per decoded anchor, or a single failure result (BadPoW, // NotIncluded, NoAnchor) if the transaction fails crypto checks or carries no matching anchor. [...] // spec: rule:btcfinality // Summarizes NodeVerifyAnchors into one outcome (Conflict takes precedence over all other results, // followed by the highest-height Advanced anchor)."

- [ ] #code-spv-chain-tracker-rules {Bitcoin SPV header-chain tracker contract, header comment in `node/src/anchor/spv_chain.h`}

  > "// Bitcoin header-chain tracker used by both the node and the specie-anchord sidecar. // A stateful light client built on the bitcoin-spv primitives: it accepts 80-byte headers, links // each to a known parent, enforces Bitcoin's 2016-block retarget rule, block version (>= 4), // median-time-past, and 2-hour future-time limit, sums earned // work, and follows the most-work chain through reorgs. It answers whether the block carrying an // anchor is buried deep enough on that chain. // The chain starts from a trusted checkpoint header on a retarget boundary. Only at Bitcoin // mainnet difficulty does acceptance resist forgery; testnet's min-difficulty exception and signet // block-signing challenges are not enforced, so value-bearing networks accept mainnet rules only."

- [ ] #code-spv-chain-params-wallclock {SPV parameters, wall-clock future-time bound and checkpoint work floor, comments in `node/src/anchor/spv_chain.h`}

  > "// Minimum single-block proof work (2^64 hashes) required for operator-supplied Bitcoin checkpoints // on value-bearing networks, rejecting diff-1 (2^32) and signet/testnet headers while accepting // modern Bitcoin mainnet blocks. [...] // Bitcoin regtest never retargets: every header keeps its parent's bits. [...] // Maximum seconds a header timestamp may exceed local time (<= 0 disables the check). [...] // Roots the chain at a trusted checkpoint; throws if its height is off-boundary or its PoW fails. [...] // Validates and stores one header, then re-selects the most-work tip. // now_secs overrides wall-clock time for the future-time bound (default: current system clock)."

- [ ] #code-spv-chain-depth-and-persistence {SPV depth semantics and file persistence/replay, comments in `node/src/anchor/spv_chain.h`}

  > "// Confirmation count of a block on the active chain (tip counts 1), or nullopt if absent. [...] // True if the block is on the active chain with at least min_depth confirmations. [...] // Exports all headers strictly above the checkpoint sorted by ascending height for persistence. [...] // Atomically persists the tracked headers above the checkpoint to a versioned binary file. [...] // Replays headers from a persisted file matching chain's checkpoint; returns count replayed. size_t LoadSpvChainFromFile(SpvHeaderChain& chain, const std::filesystem::path& path, std::optional<int64_t> now_secs = std::nullopt);"

- [ ] #code-spv-checkpoint-trust-root {Shipped SPV trust root, comment in `node/src/chainstate/chainparams.hpp`}

  > "// Default Bitcoin header used as the trust root of the SPV anchor chain; empty if none ships. const std::string& BtcAnchorCheckpointHex() const [...] int64_t BtcAnchorCheckpointHeight() const [...]"

- [ ] #code-bitcoin-spv-primitives {Bitcoin light-client primitives, comments in `node/src/anchor/bitcoin_spv.h`}

  > "// Bitcoin light-client primitives that let the anchor watcher trust anchors without trusting a // Bitcoin RPC node: 80-byte header parsing, SHA256d proof-of-work checks, chain-work, Merkle // inclusion proofs and difficulty retargeting. // Hashing and target math reuse the vendored Bitcoin code. [...] // An anchor is trusted only if it sits in a Bitcoin block whose header the node validated itself // and that is buried at least D deep on the most-work header chain. [...] // Parses an 80-byte header serialization; returns nullopt unless exactly 80 bytes. [...] // Checks SHA256d(header) <= target(bits) with Bitcoin's range guards against pow_limit. [...] // Chain selection must use cumulative work, not header count: earned difficulty is what an // attacker cannot forge. // Returns the chain work 2^256/(target+1) of a compact target; 0 if invalid. // Folds a Merkle branch from a leaf up to the root; bit i of position picks left or right. [...] // True iff the branch folds txid up to expected_root. [...] // Computes the next 2016-block period's compact target from the period's bits and end times."

- [ ] #code-bitcoin-sources-delivery-only {Bitcoin data sources trusted for delivery only, header comments in `node/src/anchor/esplora_source.h` and `rpc_source.h`}

  > "// Esplora is trusted for delivery only; SpvHeaderChain validates header proof of work. Esplora has // no OP_RETURN index, so anchor scanning walks every transaction output and is capped; it suits // bring-up, testnet and header tracking, while bitcoind RPC is the right source on mainnet." — "// This is the sidecar's live-I/O seam. The parse (endianness, Merkle-branch construction, witness // stripping) is where bugs would hide, so it is testable without a network. [...] // Fetches blocks from a live Bitcoin RPC node; trusted for delivery only."

## Code-level design contracts (header doc comments the specs defer to) — history accumulator, archive and store

- [ ] #code-history-accumulator-auth {HistoryAccumulator authentication boundary, header comment in `node/src/node/history_accumulator.hpp`}

  > "It owns the two boundaries the store deliberately does not: * Authentication. The store authenticates nothing at the byte level. The adapter rebuilds the archive from the header ancestry (hashing each block id through history_w24) and reconciles the store to it, so every node handed to the store is consistent by construction. * Receipt roots. BuildReceipt checks the stored archive nodes against the caller-supplied root (the header-rebuilt archive root in ServeProofAtTip). A store-loaded root is never substituted. On the RPC path (gethistoryproof), when a fold receipt verifier is installed and an aggregate is stored for tip_id, the node additionally checks the served receipt against the aggregate's authenticated history frontier via VerifyHistoryReceiptForTip."

- [ ] #code-history-service-invariants {HistoryService invariants, header comment in `node/src/node/history_service.hpp`}

  > "Invariants: (1) Immutable ancestry: each drive resolves block ids against one captured HistoryAncestry, never separately locked reads of the live chain, which could mix branches mid-rebuild. (2) Own mutex: m_mtx serializes drives and receipt reads, because the store's mutex does not protect the adapter's in-memory archive. (3) Off-lock and fail-closed: the O(count) hashing runs here, not under a long cs_main hold. Storage exceptions become a degraded state (serving refused) plus a retry request. (4) Actual-tip binding: a receipt is bound to the tip the archive really ends at, advanced only on a successful drive, so after a failed reorg the proof names the old tip."

- [ ] #code-history-archive-corruption {HistoryArchive corruption contract, header comment in `node/src/node/history_archive.hpp`}

  > "This is the algorithmic core and the single source of the append, truncate and receipt rules. [...] It holds no chain authority and is rebuildable from the header ancestry. Corruption contract: the archive's own nodes cannot anchor themselves, since a leaf checked against a frontier built from the same stored nodes is circular. BuildReceipt therefore requires an independently established expected_root for the requested count. A loaded archive is validated (capacity, level structure, canonical limbs) before it may serve or append." — "// Appends a block id at the next position; false if invalid or at capacity, leaving it unchanged."

- [ ] #code-history-store-generations {HistoryStore durability contract, header comment in `node/src/storage/history_store.hpp`}

  > "HistoryStore: durable, byte-level storage for the history accumulator tree. Stores the tree levels and a (count, root) marker per generation in a key-value database. It never authenticates the leaves against the header chain; that is the caller's job. Every operation is serialized under one mutex, and a full rewrite publishes a new generation with a single atomic flip of the active-generation pointer, so a crash always recovers a complete generation. An append is bound to the caller's view of the current tip and adds only delta nodes, so a competing branch cannot be mixed into the stored prefix. Corrupt metadata is reported distinctly from a fresh store, and append is refused until a rewrite recovers." — "// Atomically truncates tail nodes past fork_count and appends the new branch delta in one synced batch within the active generation, after verifying the stored prefix peaks at fork_count."

## Code-level design contracts (header doc comments the specs defer to) — bridge state and snapshots

- [ ] #code-bridge-state-rollback {BridgeState contract, header comment in `node/src/chainstate/bridge_state.hpp`}

  > "BridgeState: the node's durable bridge registry and nullifier engines, and the source of the header's bridgeRoot. It owns the vendored registry and nullifier trees, makes them durable in a snapshot file, and applies a block's bridge ops [...]. bridgeRoot is derived from both roots and the header commits the post-block value. The root is checked at connect, not at receipt, because deriving it needs the parent's bridge state. Rollback uses Mark/RevertTo within a block and per-block snapshots across connect/disconnect." — "// Opens the durable state in dir; a missing file means the genesis state."

- [ ] #code-bridge-snapshot-ring {Per-block bridge snapshot ring, comments in `node/src/chainstate/bridge_state.hpp`}

  > "// Number of per-block snapshots retained; deeper reorgs rebuild from the chain. static constexpr size_t kSnapshotDepth = 64; // Records the current state under block_hash; cap=false skips trimming during rebuilds. bool SnapshotFor(const specie::tx::Word& block_hash, bool cap = true); // Drops the snapshot for block_hash, if any. void RemoveSnapshot(...); // Restores the state recorded for block_hash; false if none is retained. bool RestoreTo(const specie::tx::Word& block_hash); [...] // Returns the encoded pre-block snapshot for block_hash without mutating state, or nullopt. [...] // Loads a snapshot blob produced by SnapshotBlobFor or EncodeSnapshotBlob into this state."

- [ ] #code-bridge-snapshot-generation-shortcut {Snapshot generation counter behind the same-generation `RestoreTo` shortcut; the only statement of it — no spec or design document covers it — `node/src/chainstate/bridge_state.hpp`}

  > "struct SnapshotEntry { specie::tx::Word block_hash{}; // Non-zero generation matching m_state_gen; 0 for externally replaced blobs (always decode). uint64_t state_gen{0}; std::shared_ptr<const std::vector<uint8_t>> blob; };" — "void InvalidateRegistry() { m_reg_root_cache.reset(); m_state_gen = ++m_gen_counter; } void InvalidateNullifier() { m_null_root_cache.reset(); m_state_gen = ++m_gen_counter; } void InvalidateRegWords() { m_state_gen = ++m_gen_counter; } void InvalidateAll() { [...] m_state_gen = ++m_gen_counter; }"

- [ ] #code-bridge-binding-persist-load {Bridge file binding, persist and load contract, comments in `node/src/chainstate/bridge_state.hpp`}

  > "// Which block the persisted state describes: height, hash and bridgeRoot. struct Binding { uint64_t height{0}; std::array<uint8_t, 32> block_hash{}; specie::tx::Word bridge_root{}; bool present{false}; }; // Atomically writes the state bound to the block just committed. bool Persist(uint64_t height, std::span<const uint8_t> block_hash32) const; // Loads state and binding, refusing the file whole if parse or root self-check fails. bool LoadBound(Binding& out); // Returns to the empty genesis state with journals and snapshots cleared. void Reset(); // Returns the binding read at open; not present means rebuild from the chain."

## Code-level design contracts (header doc comments the specs defer to) — aggregates, trailing state, mempools and light-client serving

- [ ] #code-aggregate-store-not-authoritative {AggregateStore contract, header comment in `node/src/chainstate/aggregate_store.hpp`}

  > "AggregateStore: on-disk home of rule:aggproof aggregates, keyed by the attested ancestor block id. An aggregate is a prunable, self-verifying replica of a shared network object, not authoritative state. Losing one means refetching or rebuilding (at worst the k-deferred halt), never a fork. It is a directory of `<ancestor_id>.agg` files: the filename is the key, prune is unlink, and writes are atomic (temp file then rename). No checksum framing is needed, because a corrupt read fails specie_verify_aggregate and is re-sourced." — "// Reads the stored aggregate into `out`; the bytes are untrusted until verified. // Cheap, weak existence check of the entry's path; does not validate the file."

- [ ] #code-frontier-follower {FrontierFollower contract, header comment in `node/src/node/frontier_follower.hpp`}

  > "It combines a durable trailing CoinState, an IConfirmedChain adapter (chain reads injected as callbacks) and the FrontierState reconcile logic behind a thread-safe drive/serve API. The node constructs one when membership serving is enabled, drives it at connect and reorg, and serves membership proofs against the aggregate-proven frontier (tip - AGG_LAG). [...] // Reverts the abandoned branch down to fork_height, then reconciles to the new frontier. // Serves a membership proof from the frontier state; false if stalled or the coin is not live. [...] // Decides health, proof and height under one lock so absence is never confused with a stall."

- [ ] #code-frontier-state-light-client-must {FrontierState contract and light-client obligation, header comment in `node/src/node/frontier_state.hpp`}

  > "FrontierState: a follower that trails the active tip by a fixed lag (AGG_LAG). It replays confirmed blocks at height f = max(0, tip - AGG_LAG) and checks its coin-state root against that block's header. It does not inspect or select aggregates itself: a light client MUST verify the chain aggregate for the returned blockhash (or authenticate that header via a verified history receipt) and fold membership proofs against the aggregate's attested state-root public input, never against an unauthenticated header stateRoot or a node-reported root." — "// Whether the follower may serve: Ok, or Stalled after a divergence or failed revert."

- [ ] #code-producer-trailing-replica {Fold-producer trailing coin-state replica, header comment in `node/src/node/producer_trailing.hpp`}

  > "// ProducerTrailing: the producer's own replica of the coin-state tree, trailing a moving target. // The producer needs the state tree as it stood at the block it is about to prove. This replica // applies and reverts confirmed blocks so its root always equals the committed state root of the // block it sits on, and the proof witnesses are built from it. // It mirrors FrontierState's apply/revert mechanics but follows the producer's folded coverage // (a moving target) instead of a fixed lag behind the tip, so the two must stay separate replicas. // A reorg reverts abandoned blocks from the durable per-block revert journals written at connect // time, so a revert after a restart works and no journal bytes are kept in memory. A needed journal // outside the retention window, or any root mismatch, latches Stalled (fail closed)."

- [ ] #code-producer-pointer-durable-restart {Fold-producer durable restart pointer, header comment in `node/src/node/producer_pointer.hpp`}

  > "// Durable restart pointer for the fold producer. // A small sidecar next to the producer's trailing coin state, recording the (height, hash) that state // is at, so a restart resumes there instead of replaying from 0. The hash is kept because reverting an // abandoned branch after a reorg during downtime must walk that branch's hash. // // It is written after a successful checkpoint, so a crash can leave the pointer lower or absent but // never overstate it. A lagging or stale pointer is caught at load by a bounded state-root probe, // which wipes and rebuilds from 0, so resuming is never worse than a full replay. // // Format: 40 bytes = u64 LE height | 32-byte hash. A short, absent or negative-height file reads as // \"no pointer\"."

- [ ] #code-node-durable-blocks-source {Durable block source for trailing reverts, header comment in `node/src/node/node_durable_blocks.hpp`}

  > "// It gives ProducerTrailing the three hash-keyed block facts it needs to revert a reorg: the active // block id at a height, the whole revert journal record of a block, and a block's parent hash. These // are the same durable records BlockCommit::Disconnect and RecoverCoinState read, so a trailing revert // matches the live engine's disconnect and survives a restart. BlockDB keeps abandoned-branch blocks // and journals within the reorg-depth window; beyond it reads return false and the trailing stalls. [...] // Reads the whole stored journal record; a storage fault is reported as absent."

- [ ] #code-node-confirmed-chain-view {Confirmed-chain view for the producer, header comment in `node/src/node/node_confirmed_chain.hpp`}

  > "// The production IConfirmedChain: connects ProducerTrailing to the live NodeContext. // It forwards confirmed-chain facts (tip height, per-height state root) to NodeContext accessors, // which take cs_main and read the active chain. This seam lets the isolation-tested // ProducerTrailing run over the real chain unchanged."

- [ ] #code-release-mempool-contract {Release-mempool contract, header comment in `node/src/mempool/release_mempool.hpp`}

  > "// ReleaseMempool: a RAM pool of verified unplaced bridge-in ReleaseBatch objects. // Holds at most 64 batches. Pooled batches are pairwise nullifier-disjoint; a // candidate replaces overlapping entries iff its total fee strictly exceeds theirs. // At capacity with no conflicts, it evicts the lowest-fee entry (oldest kept on ties) // iff the candidate's fee is strictly higher. RevalidateAgainstTip runs on connect // and disconnect. Callers hold the owning tip-and-pool lock. See BRIDGE-IN-RELAYER.md."

- [ ] #code-mempool-confirmed-state-only {Transaction mempool consults only confirmed state, header comment in `node/src/mempool/mempool.hpp`}

  > "// Mempool: a small pool of independent transactions, not Bitcoin's CTxMemPool (no ancestor, // descendant, CPFP or package machinery). Chained spends are a consensus rejection, and admission // consults only the confirmed state R, so pooled entries never depend on each other. [...] // The transaction pool; it does not self-lock, so callers hold cs_main. // Confirmed-state membership oracle: N live instances, 0 absent, negative on error."

## Code-level design contracts (header doc comments the specs defer to) — header-derived values across C++ and Rust (work, compact target, identifier, history, ring)

- [ ] #code-cpp-cum-work-be-encoding {Cumulative-work byte order bound by the aggregate ABI, header comment in `node/src/consensus/fold/cum_work.hpp`}

  > "// cum_work: the 32-byte big-endian cumulative-work encoding that the aggregate ABI binds against // (rule:aggproof; cum_work_be is the node's own cumulative work at the ancestor). // The node keeps work in CBlockIndex::nChainWork (arith_uint256), whose bytes via ArithToUint256 are // little-endian, while specie_verify_aggregate expects big-endian, so CumWorkBE reverses them. // The fold known-answer test pins this: CumWorkBE(arith_uint256(4)) must equal the fixture's // cum_work_be (00..04 at height 2), and the fixture must verify when fed the derived value."

- [ ] #code-cpp-consensus-mmr-work {Header-MMR work arithmetic, header comment in `node/consensus/mmr.hpp`}

  > "// SHA-256 helpers and 256-bit work arithmetic for the header Merkle mountain range. // Provides a self-contained SHA-256 wrapper plus big-endian 256-bit add/sub/divide used to // turn a PoW target into per-block work and to accumulate cumulative work (def:pow)."

- [ ] #code-cpp-headers-work-invalid-zero {Header-batch work and compact expansion, comments in `node/src/chainstate/validation.hpp` and `node/src/chainstate/pow.hpp`}

  > "// Sums cumulative work of a header batch; headers with invalid nBits contribute zero. arith_uint256 CalculateHeadersWork(const std::vector<CBlockHeader>& headers); // Recomputes the PoW of each header and requires it to meet that header's nBits." — "// Expands compact nBits into the full 256-bit target. arith_uint256 GetTargetFromBits(uint32_t nBits); // Recomputes the header's PoW hash and returns whether it meets the target for nBits."

- [ ] #rust-header-model-reference {Rust header model as the reference serializer, module doc in `prover/validity/src/header.rs`}

  > "//! Light-client header model: the fixed 292-byte consensus header (spec section 6) with //! serialize and deserialize, the nBits compact target decode, the proof-of-work precommit //! (`pow_digest`, def:powdigest) and the Blake3 proof-of-work hash over it, which is also the block //! identifier (def:pow, def:hdrid). This is the reference serializer that produces the conformance //! header KATs; this crate's tests and the node's header tests both consume that file. [...] //! hashPow = Blake3(DOM_POW_OUTER || len || header || pow_digest). It is derived, never stored."

- [ ] #rust-header-id-noncanonical-zero {Rust block identifier on non-canonical roots, `Header::id` in `prover/validity/src/header.rs`}

  > "/// Canonical PoW limb sequence in Words; None if a root has a non-canonical limb (at least p). [...] /// PoW precommit: left fold of pow_words by hash_two_n12; None if the header is invalid. [...] /// Blake3 PoW hash over domain tag, length, raw header and pow_digest; None if invalid. [...] // spec: def:hdrid /// Block identifier (the PoW hash); all zeros for a header with a non-canonical root."

- [ ] #rust-compact-decode-superset {Rust compact-target decode, `target_from_nbits` in `prover/validity/src/header.rs`}

  > "// Rejects every exponent above 32, a safe superset of Bitcoin Core's rejects; such targets // exceed any network's maximum target, so the verdict on a header is the same. /// Decodes nBits (SetCompact) to a big-endian target; None for negative or overflowing encodings."

- [ ] #rust-compact-encode-truncating {Rust compact-target encode and target comparison, `nbits_from_target` / `meets_target` in `prover/validity/src/header.rs`}

  > "/// Encodes a nonzero target to nBits (GetCompact), truncating toward zero; 0 for a zero target." — "// spec: def:pow /// True iff hashPow is at most the target as big-endian 256-bit integers."

- [ ] #rust-work-from-target {Rust per-header and cumulative work, `prover/validity/src/mmr.rs`}

  > "//! Header-chain helpers for the validity prover: the 32-byte hash alias and 256-bit chain work. //! Per-header work is floor(2^256/(target+1)) from the decoded difficulty target, and cumulative work //! is the sum of per-header work. Chain work drives chain selection and is consumed by the fold //! (`pipeline`, `testkit`), the work AIR (`air::work24`) and the native aggregate verifier. [...] // Computed as (~target / (target+1)) + 1, so 2^256 itself is never materialized. /// Per-header work floor(2^256/(target+1)) from a 32-byte big-endian target; 0 for a zero target. [...] /// Adds per-header work to a running cumulative total (both 32-byte big-endian)."

- [ ] #rust-history-w24-normative-reference {Rust history MMR reference and no root-only verifier, module doc in `prover/validity/src/history_w24.rs`}

  > "//! Poseidon2 Merkle Mountain Range over block-header identifiers, appended once per block by //! the recursive fold (rule:histappend). This is the normative reference that KATs and the fold's //! gadget tests are checked against. A Frontier holds up to 24 peaks plus a leaf count: slot i is //! occupied iff bit i of the count is set, and empty slots are zero by construction. Leaf 0 is the //! genesis header and block h is leaf h; append rejects every count above HIST_MAX_HEIGHT. //! Receipts are verified against an authenticated frontier (peaks and count from a verified //! aggregate). There is deliberately no root-only verifier: a path to one peak cannot rebuild a //! multi-peak root, and a prover-chosen position could present a recent leaf at an older height."

- [ ] #rust-history-frontier-and-store-reorg {Rust frontier construction and archive truncation on reorg, `prover/validity/src/history_w24.rs`}

  > "/// Builds a frontier from verified aggregate values; rejects a count out of range. [...] /// Appends a leaf, merging equal-height peaks; rejects counts above HIST_MAX_HEIGHT. [...] /// Archive of tree nodes that proof generation needs; a frontier alone cannot produce a path. [...] /// Drops leaves beyond count and every node that covered them (reorg). [...] /// The frontier implied by the store."

- [ ] #rust-ring-w24-oracle {Rust coinbase-ring reference, module doc in `prover/validity/src/ring_w24.rs`}

  > "//! Width-24 coinbase maturity ring: a per-network Merkle tree of 2^depth slots with root Q. //! A block's coinbase commitments enter the ring, not the state tree, and mature into the state tree //! 2^depth blocks later when their slot is popped. Slot i = height mod 2^depth. //! A slot leaf is h2(c0, c1) over its (at most two) commitments, padding missing ones with zero, so //! the leaf determines the number of coinbase outputs. Mainnet depth is 7 (128 slots); regtest uses 3. [...] //! Test/oracle implementation of the ring rules (spec def:ring)."

## Operator procedures instructed by node log messages (de facto runbook text)

- [ ] #log-rebuild-derived-stores-list {Rebuild instruction emitted on local-corruption halts, `CoinStateCommitSink` messages in `node/src/chainstate/coin_state_commit_sink_graft.cpp`}

  > "FATAL: %s WITH a torn local coin state — this is OUR corruption, not the block's. Refusing to condemn the chain; halting. Rebuild: delete the derived stores and resync: <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}." — and for the bridge: "FATAL: %s WITH a divergent local bridge state (does not match parent bridgeRoot) — this is OUR corruption, not the block's. Refusing to condemn the chain; halting. Rebuild: delete the derived stores and resync: <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}."

- [ ] #log-connect-live-root-parent-mismatch {Connect-time live-root check and rebuild instruction, `CoinStateCommitSink::OnConnect` in `node/src/chainstate/coin_state_commit_sink_graft.cpp`}

  > "FATAL: connect at height %d — live coin-state root does not match parent stateRoot. Treating as OUR corruption; refusing to connect or condemn; halting. Rebuild: delete the derived stores and resync: <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}."

- [ ] #log-coinstate-open-refuse-resync {Coin-state open/reopen failure instruction, `node/src/ledger/coin_state.cpp`}

  > "CoinState: open()/reopen() threw (%s) — failed open or corrupt/torn durable metadata; refusing to expose the engine. Rebuild: delete the derived stores and resync." — "CoinState: reopen() FAILED on a NONEMPTY tree (torn/malformed durable metadata) — the allocator could not be recovered; refusing to expose. Rebuild: resync."

- [ ] #log-frontier-follower-rebuild {Frontier follower open-failure instruction, `node/src/node/frontier_follower.cpp`}

  > "FrontierFollower: trailing engine FAILED TO OPEN at %s — follower unavailable (getfrontierinfo reports healthy:false). Rebuild: delete the frontier state dir and resync."

- [ ] #log-no-common-ancestor-resync {Missing-fork-point halt instruction, `ChainstateManager::ValidateReorg` in `node/src/chainstate/chainstate_manager.cpp`}

  > "CRITICAL: No common ancestor - tip {} vs candidate {}" — EmitFatalError("No common ancestor between chains (database corruption)", "Node halted. Delete blockchain data and resync.")
