# Sub-property Audit Run: tip selection, shell integration, bridge cache, coverage storage

**Batch**: `security-properties.md` top-level items: Active tip and best-header selection (A); Vendored Bitcoin shell integration (B); Bridge state as a chain-derived cache (C); Coverage cursors and aggregate storage (D). Each was argued as a parent together with its unlabeled children.

**Items audited**:
- A (Active tip and best-header selection): the argument closes for safety (tip = most-work connectable, non-failed, floor- and gate-permitted candidate, and the engine tracks it). Two verification and liveness gaps were filed as Info: `checkblockindex-stall-check-vacuous-genesis-not-connectable` and `store-scan-coverage-without-cursor-advance-not-reconsidered`. Two spec-wording notes are recorded below.
- B (Vendored Bitcoin shell integration): the argument closes for assertions, flag lattices, candidate membership, verdict polarity and cs_main serialization. Gaps were filed as Info: `shim-best-header-stale-after-invalidate-reconsider`, `shim-header-acceptance-bypasses-fatal-latch`, `duplicate-cblockheader-gethash-definitions-odr`.
- C (Bridge state as a chain-derived cache): the argument closes. Snapshots are hash-keyed and root-verified on restore, registration words are bound by the chain_id hash, and every mutation bumps the generation. Only performance observations; no issue.
- D (Coverage cursors and aggregate storage): the argument closes for consensus (the gate re-verifies branch-checked stored data with node-derived inputs). Gaps were filed as Info: `producer-commit-stores-unverified-aggregate-counted-as-coverage`. The store-scan stranding gap is shared with A.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A / Candidate set completeness: `the runtime self-check (CheckBlockIndex stall assertion) is live under the production commit sink`. Gap: vacuous because genesis is CountedBodyless (filed).
- Inside A / Mutators re-activate: `every newly verified, stored aggregate re-offers coverage-withheld blocks, not only cursor-advancing ones`. Gap (filed).
- Inside B / Shim views: `shim best-header copy refreshed after every live RecalculateBestHeader, not only on tip change`. Gap (filed).
- Inside B / Shell-originated mutation: `every shell entry into the live index honors the fatal latch`. Gap (filed).
- Inside B / Single layout: `exactly one linked definition of every shared method (CBlockHeader::GetHash), independent of link order`. Holds only by link resolution (filed).
- Inside D / Only verified aggregates stored: `the local producer path verifies before writing and relaying`. Gap (filed).

**Context loaded**:
- Code: `chainstate/chainstate_manager.{hpp,cpp}` (full); `chainstate/coin_state_commit_sink_graft.cpp` (ClassifyBody, OnConnect, OnDisconnect); `chainstate/chain_persistence_graft.cpp`; `chainstate/bridge_state.{hpp,cpp}`; `chainstate/aggregate_store.cpp`; `chainstate/block_manager.cpp`.
- Code in `node/node_context.cpp`: gate lambda, Startup 600-860, RebuildBridgeTo, activation call sites, InvalidateBlock/ReconsiderBlock, OnSameBranch, NoteAggregateAdopted, CoverageForBranch, AggproofVerdict, CoverageHeight, VerifyStoreAggImpl, CommitAggregate, ArmCoverageRetry, ProduceBundleUpTo, UpdateForReorg.
- Code in `node/node_producer_env.hpp`, `node/peer_stack.cpp`, `p2p/shim/validation_shim.cpp`, `p2p/shim/validation.h`, `p2p/shim/primitives/block.h`, `p2p/net_processing.cpp` (m_best_header uses), `bitcoin_shell/primitives/block.cpp`, `bitcoin_shell/validationinterface.cpp`, `cmake/BitcoinShell.cmake`.
- Spec: CSM-STATE-MACHINE.md invariants 1, 2, 7, 9, 10, 11 and §6/§6a; PROOF-HANDLING-SPEC.md (coverage(X), gate, branch currency, R9, persistence); FOLD-PRODUCER-STATE-MACHINE.md (no mutable coverage scalar); consensus `rule:forkchoice`, `rule:btcfinality`, `rule:aggproof`.
- Failure modes: fork choice, vendored graft, bridge cache, coverage sections of `failure-modes.md`.

## Argument summary

### A. Active tip and best-header selection

**Claim (strongest reading).** At every quiescent point under cs_main:
- `GetTip()` is the maximal element, under `CBlockIndexWorkComparator`, among blocks B for which every block on the path from fork-with-active to B is non-failed, has a connectable body, is gate-covered, is not reconstruct-failed or coverage-stalled, and gets a MATCH admission verdict; and the fork with the active chain is at or above the finality floor.
- Equal-work ties keep the current tip.
- The state engine, bridge and history are at that tip.
- The adversary is any remote peer supplying headers, blocks and aggregates, with arbitrary ordering.

**Candidate set completeness.**
- Entry paths: `TryAddBlockIndexCandidate` (872-885) gates on a connectable body. `ReceivedBlockTransactions` (893-928) walks `m_blocks_unlinked` descendants. `SeedCandidatesAfterRecovery` (699-716) adds non-failed leaves and latches the recovered chain. `ReconsiderBlock` (1161-1225) re-adds descendants. `ReconsiderCoverage` (858-870) re-offers `m_coverage_pending` and `m_coverage_stalled`. `TrySwitchToNewTip` (633-672) re-adds the old tip on a reorg.
- Exit paths: `FindMostWorkCandidate` (1282-1334) removes blockers and records each one in its side-band set (missing-data goes to unlinked, uncovered goes to pending), so it can re-enter. `PruneCandidates` (1336-1350) removes only entries that sort below the tip.
- After a restart, `m_blocks_unlinked` is not rebuilt. This is harmless: index rows persist only for connected or failed blocks, because only `WriteIndexSync`, MarkFailed and CommitConnect write rows.
- Gap: the runtime check that guards this argument is vacuous on live nodes (filed).

**Fork-choice rule.**
- `FindMostWorkCandidate` takes the highest-sorted candidate and walks back to the active chain, checking every blocker on each block. A non-MATCH verdict defers the branch for that pass only.
- `TrySwitchToNewTip` refuses unless the new tip has strictly more work (`<=` check), which implements `rule:forkchoice` "strictly greater".
- `ValidateReorg` (468-496) refuses when `fork->nHeight < floor`. This matches consensus `rule:btcfinality` ("refuses any reorganization disconnecting a block at or below H": a fork at H disconnects only blocks above H). The CSM invariant 9 wording says "at or below" about the fork point, which is an off-by-one wording mismatch in the spec only (see Ambiguities).
- Arrival-order independence holds up to equal-work ties. The comparator falls back to nSequenceId, as in upstream, and stickiness overrides it.

**Engine tracks tip.**
- Every activation call site in `node_context.cpp` (2100, 2349, 2435, 2447, 2965, 3014, 4563, 4603, 4719, 4942) is followed by `UpdateForReorg`, or the change is applied through the connect sink.
- The sink's `OnConnect` and `OnDisconnect` keep the engine and bridge in lockstep (snapshot before Connect; RestoreTo plus root verify on disconnect).
- Exception-escape paths were already filed earlier (`exception-escaping-connect-disconnect-swallowed-without-fatal-latch`) and were not re-audited.

**Best-header tracking.**
- `AcceptBlockHeader` raises the best header (line 166).
- `InvalidBlockFound` (596), `SeedCandidatesAfterRecovery` (715), `InvalidateBlock` (1133) and `ReconsiderBlock` (1222) call `RecalculateBestHeader` (690-697), which does a full scan excluding failed blocks.
- `CheckBlockIndex` asserts the best header is not failed (254-255).
- The live view holds. The shim copy does not always hold (B).

**Mutators re-activate.**
- New block, invalidate, reconsider, floor raise and cursor-advancing adoption all call `ActivateBestChain`.
- Gap: stored and verified aggregates that do not advance a cursor do not call `ReconsiderCoverage` (filed). `ArmCoverageRetry` is armed only for TransientUnavailable verdicts (node_context.cpp 553-561), so it does not cover this case.

**Notes, not filed.**
- (i) A gate flip during a reorg with an equal-work intermediate could leave the node on N1 rather than reconnecting the prior tip O (CSM inv 11). The gate cannot flip within one activation: the verified-ancestor cache is used and cs_main is held throughout. So the path is unreachable as read.
- (ii) The coverage latch is session-scoped, so after a restart, previously connected side branches are re-gated. The spec acknowledges this.

**Confirm/rule-out tests.**
- `csm_reconstruct_fail_tests` with the live `CoinStateCommitSink` plus `SetCheckBlockIndex(true)` and a deliberately removed candidate.
- `csm_coverage_gate_tests` with three branches and a locked `m_agg_acquiring`, checking `m_reconsider_coverage_calls`.
- `crash_matrix_test` points around CommitConnect for restart convergence (already covered by earlier runs).

### B. Vendored Bitcoin shell integration

**Shell assertions.**
- `AcceptBlockHeader` ValidTree raise, `ConnectTip`'s body assert (763) and `ReceivedBlockTransactions` were checked. Pending payloads are pruned only in `SetPendingPayload` (TTL and capacity), so the ConnectTip assert is unreachable inside an activation. The graceful FATAL check follows it at 765.

**Flag meanings.**
- VALID_SCRIPTS means connected once, which matches `BlockRequestAllowed`.
- HAVE_DATA is set by the sink on connect (graft 308) and by SubmitBlock (2956).
- HaveNumChainTxs drives download scheduling correctly.
- Genesis has `nTx=1` without HAVE_DATA (node_context.cpp 636-637). This is the cause of A's CheckBlockIndex gap and has no effect on the shell.

**Candidate membership and cs_main serialization.**
- Shell activation goes through `Chainstate::ActivateBestChain` → `m_chain_activator` (`peer_stack.cpp:136`) → `node.ActivateBestChain`, under cs_main.
- Shell block submission goes through `ProcessNewBlock` → `SubmitBlock`.
- Exception: header acceptance calls the live `AcceptBlockHeader` without the fatal latch (filed).

**Verdict polarity.**
- `DispositionOf` (`block_submit_outcome.h`) maps SYSTEM_ERROR to OUR_FAULT (no punishment).
- RECONSTRUCT and DEFER remain non-condemning.
- CONSENSUS maps to BLOCK_INVALID_HEADER or BLOCK_CONSENSUS.

**Shim views.**
- `m_best_header` copies are refreshed only on header, block and tip events (filed).

**Single layout.**
- CBlockIndex: the first four fields share offsets across the two chain.h variants, and shell objects (`validationinterface.cpp`) only use `nHeight` and `GetBlockHash`. Upstream `nDataPos` is `uint64` while Specie's is `unsigned int`, but no shell object compiled against upstream chain.h reads it.
- CBlockHeader: two definitions of the class and of `GetHash` (filed).

**Confirm/rule-out.**
- `nm -C specied | grep CBlockHeader::GetHash`; `-Wl,--trace-symbol=_ZNK12CBlockHeader7GetHashEv`.
- A regtest functional test: `invalidateblock` on an off-chain best-header branch, then inspect the getheaders locator.
- A unit test that calls shim `ProcessNewBlockHeaders` after a fatal latch.

### C. Bridge state as a chain-derived cache

**Snapshot binding.**
- `SnapshotFor` and `RestoreTo` are keyed by block hash. The hash PoW-commits to the parent, so a snapshot's content (the pre-block state) is a deterministic function of the hash.
- `OnDisconnect` restores, then verifies the restored root against the parent's `bridgeRoot` (`m_verify_bridge_root(parent)`). It falls back to a rebuild and then to `restore_pre_bridge`.
- An abandoned branch's snapshot can only be used for its own hash and is verified anyway.
- `bridge.dat` is bound to (height, hash, BridgeStateRoot) and checked against the tip before startup activation (node_context.cpp 800-835).

**Uncommitted data.**
- Registration words are keyed by `chain_id`, which is a hash of the registration params. `Decode` re-validates them against the registry, and `LoadBound` checks completeness.
- `m_reg_words` is set in the same `ApplyBlock` as the RegisterChain generation bump.

**Generation shortcut.**
- Every mutator bumps `m_state_gen`: RegisterChain, CreditReserve, release/InvalidateAll, RevertTo-when-changed, Decode and Reset. So equal generations imply equal state.

**Observations (performance only).**
- `RebuildBridgeTo` calls `Reset()`, which clears the snapshot ring.
- The 64-entry front trim can drop an entry that was updated in place. The rebuild fallback covers both cases.

**Confirm.**
- The bridge reorg tests with a 65-deep reorg exercise the rebuild fallback.
- `crash_matrix_test` points around bridge persist (DURABLE-WRITE-ORDERING `#dwo-bridge-persist-atomic-rename`).

### D. Coverage cursors and aggregate storage

**Store-derived, branch-current coverage.**
- `CoverageForBranch` reads `m_agg_active` and `m_agg_acquiring` only through `OnSameBranch`, which compares ancestors and descendants via `GetAncestor`.
- The store scan (4244-4290) walks B's own ancestors. A cursor that names an abandoned block fails `OnSameBranch` and contributes nothing.
- `UpdateForReorg` re-derives `m_agg_active` on disconnect.

**Only verified.**
- The gate verifies any stored bytes not already in the verified set, using `VerifyAggregateForAncestor` with node-derived inputs: header, height, `cum_work = nChainWork - genesis work`, genesis root and genesis id.
- The peer path is verify, then write, then adopt.
- A cursor restored at startup is re-verified (walk ≤256 back, first that verifies).
- Gap: the producer writes before verifying and relays unverified aggregates; `Cov` and `CoverageHeight` count unverified presence (filed).

**Durability and monotonicity.**
- The cursor is RAM-only and re-derived at startup by verification, so a persisted value is never trusted.
- `AggregateStore::Write` uses tmp, FileCommit, rename, then `DirectoryCommit`. DirectoryCommit is `void` (`bitcoin_shell/util/fs_helpers.cpp:139`), so an fsync failure on the directory is swallowed. The cursor then advances on an aggregate whose directory entry may not be durable. Re-derivation at startup heals this (coverage simply regresses), so it was not filed.
- `Erase` has no directory commit. A resurrected bad file is re-verified and erased again.

**Coverage gate consistency.**
- Shared-prefix blocks are not re-gated within a session because `m_coverage_latched` holds connected blocks.
- `-aggproof=0` is refused on non-regtest networks.
- `SetAggregateVerifier` clears the verified set but not `m_agg_active`. The verifier is installed before Startup (`init.cpp:499-538`), so this is not reachable with a stale cursor.

**Fold producer inputs.**
- `Assemble` captures the anchor once and re-checks it after gathering.
- The parent root is checked at `witness_emitter.cpp:385`.
- `CatchUpTo` and `OnReorg` check against the header root.

**Aggregate identity keying.**
- Store files are keyed by block hash. `ProducerEnv::Commit` derives the id from the header in `block_wire`.

**In-flight fold results.**
- `Commit` re-checks `ActiveBlockId(H) == id` before advancing the trailing replica.
- `ProduceBundleUpTo` re-reads under cs_main.

**kServeWalkLimit 256.** It is safe for the gate because the tip stays within AGG_LAG of coverage on enforced networks.

**Known.** The fold VK and verifier profile predate the recursion-profile raise (23/59/62). This was not encountered in this run and no effort was spent on it.

**Confirm.**
- A producer test with a stub fold client that returns bad bytes.
- A `crash_matrix_test` / `crash_inject.cpp` point between rename and DirectoryCommit in `AggregateStore::Write`, followed by a restart that asserts the cursor is re-derived to the last durable verified aggregate.

## Issues filed
- `checkblockindex-stall-check-vacuous-genesis-not-connectable` (Info)
- `store-scan-coverage-without-cursor-advance-not-reconsidered` (Info)
- `shim-best-header-stale-after-invalidate-reconsider` (Info)
- `shim-header-acceptance-bypasses-fatal-latch` (Info)
- `duplicate-cblockheader-gethash-definitions-odr` (Info)
- `producer-commit-stores-unverified-aggregate-counted-as-coverage` (Info)

## Unanchored findings
- None.

## Out-of-scope observations
- `ActiveAggregateBytes` and `ActiveAggregate` serve unverified store reads to light clients. Serving integrity is not the state-consistency property.
- `blockstorage_shim.cpp` `ReadBlock` does not re-bind the body to `payloadRoot` when serving. This is a serving concern.
- `peer_stack.cpp` `OnBlockConnected` ignores a `ReadBlock` failure and signals with an empty block. Only p2p subscribers are affected.
- `bitcoin_shell/validationinterface.cpp:240` reads `block->vtx.size()` with the 80-byte layout. It is reached only through `MempoolTransactionsRemovedForBlock`, which Specie never calls. It is noted inside the ODR issue.

## Items to add to enumeration lists
- **To `security-properties.md`**: under A / Candidate set completeness, add "the production-sink CheckBlockIndex completeness check is live". Under B / Single layout, add "exactly one linked definition of every shared symbol, independent of link order". Under D / Only verified, add "the local producer path verifies before store and relay".
- **To `failure-modes.md`**: "duplicate strong symbol across vendored and native static libraries resolved by archive order"; "a runtime invariant check made vacuous by a sentinel classification of the root (genesis)"; "eligibility change that does not re-activate because the trigger is tied to a cursor advance rather than to the data becoming available".
- **To `code-locations.md`**: `node/src/bitcoin_shell/primitives/block.cpp`; `node/src/p2p/shim/primitives/block.h`; `node/src/p2p/shim/validation_shim.cpp::ProcessNewBlockHeaders`; `node/src/node/peer_stack.cpp::OnUpdatedBlockTip`; `node/src/node/node_context.cpp::CommitAggregate`, `ArmCoverageRetry`/`RetryWithheldCoverageIfArmed`; `cmake/BitcoinShell.cmake` (source list and include directories).
- **To `spec-statements.md`**: consensus `rule:btcfinality` boundary sentence next to CSM invariant 9, for comparison.

## Missing from targets
- Upstream Bitcoin Core v32.1, used for a provenance diff of `bitcoin_shell/` (already recorded).

## Ambiguities / uncertainties
- The finality-floor boundary: CSM invariant 9 says "at or below" for the fork point, while consensus `rule:btcfinality` speaks of disconnected blocks. The code (`fork->nHeight < floor` refuses) matches the consensus reading. The CSM wording should be aligned.
- CSM invariant 11 says "reconnects the prior tip (equal or greater work)", while the code requires strictly greater work in `TrySwitchToNewTip`. The two coincide unless the gate flips mid-activation, which was argued unreachable.
- The ODR finding rests on static reading of CMake and sources; without a binary, which definition actually got linked is inferred, not observed.

## Coordinator note (audit-execute, 2026-12-19)
- I checked the readbacks A–D against the dispatch labels. All four matched, so I ticked the four top-level items in `security-properties.md`. Their children are still unticked because none of them was labeled in this dispatch.
- The operator said not to apply list additions in this run. I recorded the proposed additions in "Items to add to enumeration lists" above and did not add them to the lists.
- Missing from targets: upstream Bitcoin Core v32.1 is already in `missing.md`, so I added no new entry.
