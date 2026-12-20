# Sub-property Audit Run: best-header tracking, mutators re-activate, single layout per shared type, shell assertions and flag meanings

**Batch**: `security-properties.md#active-tip-and-best-header-selection` (children A, B) and `#vendored-bitcoin-shell-integration` (children C, D)

## Readback

Items audited:
- A (Best-header tracking): the argument closes for the live `m_best_header` within a session. It is raised on accept, fully recomputed after every failed-mark or unfail, and never names a failed block. Header cumulative work is computed once from the immutable parent link and recomputed the same way at rebuild. Across restart the argument closes only modulo two existing filed issues, which this run cites and does not re-file: `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart` (and a non-operator variant noted below) and `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it`. The peer-layer copy is covered by `shim-best-header-stale-after-invalidate-reconsider`.
- B (Mutators re-activate): the argument closes for new block, invalidate, reconsider, coverage cursor advance, coverage retry, producer advance and startup. Each runs `ActivateBestChain` under cs_main followed by `UpdateForReorg`. A floor raise needs no re-activation, because it cannot make the current tip ineligible. The one open gap is the existing `store-scan-coverage-without-cursor-advance-not-reconsidered`. This run adds a spec-mismatch facet to it: PROOF-HANDLING R9 also names "any new best header" and "any block-body arrival" as retry triggers, and neither path calls `ReconsiderCoverage`. No new issue filed.
- C (Single layout per shared type): the argument closes for every boundary type that is live in the production link. The exceptions are the existing `duplicate-cblockheader-gethash-definitions-odr` (CBlockHeader/GetHash) and its sibling shapes recorded below (CBlockIndex, FlatFilePos and CBlock defined twice under the same guards, resolved by include order). File positions, work and heights keep their width on every live path. No new issue filed.
- D (Shell assertions and flag meanings respected): the argument closes. Every shell assertion that Specie state can reach is either unreachable (compact blocks are compiled off; the index is never erased; genesis is on the active chain) or reachable only through local corruption, which is fail-stop. `BLOCK_VALID_SCRIPTS`, `BLOCK_HAVE_DATA`, `BLOCK_HAVE_UNDO` (never set and never read) and `m_chain_tx_count` carry the meaning the shell assumes, and CSM §1a documents that meaning. No issue filed.

Items deferred: none.

Items skipped: none.

## Sub-leaves identified

- Inside A: **best header excludes durably failed lineages after restart**. The live recompute is correct, but the input tree after restart can lose `F` marks (filed root cause). Gap: a cited existing issue, plus a non-operator variant (see Unanchored / variant notes).
- Inside A: **best header is a deterministic function of the tree on equal-work ties**. Incremental raise is first-arrival (strict `>`). `RecalculateBestHeader` picks the lowest hash among equal-work leaves (`std::map<uint256>` order). So the tie-break differs between in-session and post-recompute or post-restart. Every consumer that compares work uses strict `>` (`RaiseFinalityFloorLocked` 1357, `RetryWithheldCoverageIfArmed` 4716, producer 4939), so a tie cannot change the tip or the floor. Branch-identity consumers (`BlockingBranchRef` in `NoteAggregateAdopted`, `AggPullTarget`, `RefreshAggEpisode`) only steer which branch's aggregate the node fetches or holds as `m_agg_acquiring`. The coverage gate is equivalent to a scan over verified stored aggregates in the AGG_LAG window (argued in B), so the tie cannot change any gate verdict. Holds; not filed.
- Inside B: **cursor advance performed inside the gate is followed by a coverage re-offer**. `AggproofVerdict` calls `NoteAggregateAdopted(cand)` from its store scan and ignores the returned "advanced". This is the same consequence class as the filed store-scan issue (re-offer is missing), so it is not filed separately.
- Inside B: **each eligibility trigger the spec names actually fires**. R9 lists "cursor advances, any new best header, any block-body arrival". Only the first is implemented as a `ReconsiderCoverage` trigger. Recorded as a facet of the filed issue.
- Inside C: **one CBlockIndex/FlatFilePos/CBlock layout per TU, independent of include order**. Holds today only because every Specie and Specie-net target places `node/src/chainstate` and `p2p/shim` before `bitcoin_shell` on the include path, and the shell's own archive touches `CBlockIndex` only through offset-identical fields. Fragility, the same class as the filed ODR issue.
- Inside D: **dead vendored code with release-mode asserts is not linked into a live path**. `VendoredChainstate` and `VendorBlockManager` (`chainstate/vendor/*.cpp`) contain `assert`s on `HaveNumChainTxs`, a non-empty candidate set and body deserialization. They are compiled into `specie_chainstate`, but nothing outside `chainstate/vendor/` references them. Holds.

## Context loaded

- **Code (node):**
  - `chainstate/chainstate_manager.cpp` (full) and `chainstate_manager.hpp` (ActiveTipCandidates, SetFinalityFloor, count invariants)
  - `chainstate/block_manager.cpp` (`AddToBlockIndex`)
  - `chainstate/chain_persistence_graft.cpp` (full)
  - `chainstate/recovery.cpp` (`RepairBodyStore`)
  - `chainstate/coin_state_commit_sink_graft.cpp` (`OnConnect` `make_entry`, `OnInvalidBlock`, `OnReconsiderBlock`, `ClassifyBody`)
  - `chainstate/block_commit.cpp` (C1–C5 order)
  - `chainstate/body_store.{hpp,cpp}` (position widths, rotation)
  - `chainstate/vendor/*`
  - `node/node_context.cpp`: Startup 490–700 and 772/841; `SubmitBlock` 2840–3005; `ConnectAssembledBlock` 2015–2110; mint 2330–2360; `InvalidateBlock`/`ReconsiderBlock` 2423–2452; `RaiseFinalityFloorLocked` 1290–1360; `VerifyBlockRootsForAdmission`; `DeriveCheckedEffects`; `ReconstructConnectPayload`; `NoteAggregateAdopted`; `BlockingBranchRef`; `AggproofVerdict`; `VerifyStoreAggImpl` 4520–4605; `ArmCoverageRetry`/`RetryWithheldCoverageIfArmed`; producer 4908–4945; `UpdateForReorg`; `CommitAggregate`
  - `node/peer_stack.cpp` 100–140; `node/init.cpp` includes
- **Code (shell/shim):**
  - `p2p/shim/validation_shim.cpp` (full); `p2p/shim/blockstorage_shim.cpp`; `p2p/shim/primitives/block.h`; `p2p/shim/node/blockstorage.h`
  - `p2p/net_processing.cpp`: every `assert`/`Assert`/`Assume`, `FindNextBlocks`, `ProcessGetBlockData`, headers path 2235–2400, getblocktxn, `SendMessages` announce 4860–4945, `BlockRequestAllowed`
  - `bitcoin_shell/validationinterface.cpp`; `bitcoin_shell/rpc/util.cpp` (`GetTarget` `#if 0`); `bitcoin_shell/kernel/chainparams.{h,cpp}` (opaque genesis holder); `bitcoin_shell/headerssync.{h,cpp}` (CompressedHeader)
  - diffs of `chainstate/chain.h` vs `bitcoin_shell/chain.h`, and `chainstate/flatfile.h` vs `bitcoin_shell/flatfile.h`
- **Build:** `cmake/BitcoinShell.cmake`, `node/CMakeLists.txt`, top-level `CMakeLists.txt` (include-directory order per target).
- **Spec:**
  - `#csm-mutators-require-activate`, `#csm-valid-scripts-meaning`, `#csm-scripts-persist-not-raised`, `#csm-restart-scripts-level`
  - CSM §6 re-seed of best header (spec-statements line 205/549), the body-resolution table (303/307), the admission-verdict retention rule (319/323)
  - CSM invalidate/reconsider (461/465); PROOF-HANDLING R9 (687/709)
- **Failure modes:** `failure-modes.md` lines 51, 80, 99, 127, 171–195, 292, 311.
- **Prior material consulted (not relied on):** `runs/sub-properties/selection-shell-bridge-coverage.md`, and the issues cited below.

## Argument summary

### A. Best-header tracking

**Claim (strongest reading).** At every quiescent point under cs_main, all of the following hold:
- `m_best_header` is a block of maximal `nChainWork` among index entries with neither `BLOCK_FAILED_VALID` nor `BLOCK_FAILED_CHILD`.
- Every entry's `nChainWork` equals `pprev->nChainWork + GetBlockProof(header)`.
- No non-failed entry has a failed ancestor.
- After restart the same holds for the reloaded tree, and the reloaded tree carries every durably recorded failed mark.

The adversary is any peer or miner (headers and blocks with real PoW, any order), the operator's RPC events, and crashes.

**Work is a pure function of the tree.**
- `BlockManager::AddToBlockIndex` (block_manager.cpp:45-53) sets `nChainWork = pprev->nChainWork + GetBlockProof(*pindex)` once, at insert.
- Nothing ever re-parents or erases an entry. `block_manager.cpp` has no erase or clear, and every `CBlockIndex` lives in a `std::map` node with a stable address.
- At restart, `RebuildBlockTreeFromSubstrate` re-inserts parent-before-child through the same `AddToBlockIndex`, after checking that each row hashes to its key (chain_persistence_graft.cpp:69-72). Work is therefore recomputed from headers and never read from disk.
- `CheckBlockIndex` asserts the recurrence (chainstate_manager.cpp:303), but only on regtest or with `-checkblockindex`. That is not counted as detection.

**Descendants of failed blocks are failed (RAM).**
- `AcceptBlockHeader` refuses a header whose parent is failed (133-138).
- `InvalidBlockFound` (588-594) and `InvalidateBlock` (1118-1125) mark every descendant `BLOCK_FAILED_VALID`.
- `ReconsiderBlock` clears the whole subtree of the target and all its ancestors (1177-1199). It therefore cannot leave a non-failed block below a failed one inside that lineage. A sibling subtree of an unfailed ancestor stays failed, which errs on the failed side.
- At restart, the rebuild re-marks children of a failed parent (106-113), transitively.

**Pointer maintenance.**
- Raise: `AcceptBlockHeader` sets the pointer on strictly greater work (166). An existing entry returns early, which is fine because it was already counted.
- Recompute: `RecalculateBestHeader` (690-697) is a full scan that skips `IdxFailed`. It is called after `InvalidBlockFound` (596; this covers ConnectTip INVALID, the weak-subjectivity gate and `MarkHeaderFailedOnStructuralReject`), `InvalidateBlock` (1133), `ReconsiderBlock` (1222) and `SeedCandidatesAfterRecovery` (715).
- `Initialize` sets the pointer to genesis on the fresh path (958).
- The only other places that set or clear a failed bit are `TestPersistFailedNoDisconnect` (test seam) and the rebuild (followed by Seed). Every mutation of the failed set is therefore followed by a recompute, unless a fatal latch fired first (early returns at 1089-1093, 1099-1104, 1180-1183, 1192-1195 all latch).
- Startup: `node_context.cpp:618-662`. The rebuild is followed by `ReloadFailedBlocks` and `SeedCandidatesAfterRecovery` (this is the spec statement at line 549); the fresh path uses `Initialize`. Both paths seed the pointer before the first activation at 841.

**Gaps (all already filed; cited, not re-filed).**
1. *Restart loses `F` marks whose row is unreachable.* The rebuild walks only rows reachable from genesis through rows, and `ReloadFailedBlocks` requires the parent to be indexed (chain_persistence_graft.cpp:162). A failed mark on a block whose parent was never connected (so has no row) is ignored after restart. The block and its descendants' headers are then accepted again, and `m_best_header` can name a descendant of a durably failed block.
   - Filed for the operator trigger: `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`.
   - **Variant observed here (same root cause):** the non-operator `MarkHeaderFailedOnStructuralReject` path at `SubmitBlock` (node_context.cpp 2896-2936) writes the same `MarkFailedAtomic` row for a structurally invalid side-branch block whose parent is header-only or unconnected. After restart a peer can re-send the headers, and the best header can move onto the condemned lineage. Before the restart that lineage was refused with "bad-prevblk". Effects are bounded to best-header consumers: the floor raise returns AwaitingSync if the lineage forks below H and has more work, and aggregate fetch targeting follows it. Fork choice re-condemns the block when its body arrives, because the structural check is deterministic. Flagged for `/audit-variant-sweep` on the cited issue rather than filed again.
2. *Reconsider of an ancestor leaves sibling subtrees failed only in RAM.* After restart they come back unfailed, so the best header can differ across restart. Filed as `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it`.
3. *The peer-layer copy* (`m_best_header` in the shim) is not refreshed after an invalidate or reconsider that leaves the tip unchanged. Filed as `shim-best-header-stale-after-invalidate-reconsider`.

**Failure-mode cross-check.**
- `failure-modes.md:175`: recompute holds; the shim copy is filed.
- `:292`: map-order tie-break is real but has no effect on the tip or floor (sub-leaf above).
- `:127`: unconnected rows are lost by design; the best header is consistent with the reloaded tree, except for the `F`-mark loss in gap 1.

**Confirm or rule out.**
- Regtest functional test. Mine side branch B96 (bodied, not connected); submit B97 with a structurally invalid body (wrong baseFee); restart; re-send headers B96..B110 with more work than the tip.
  - Assert that `getblockchaininfo.headers` does not report B110's height.
  - Assert that `getchaintips` shows B97 `invalid`.
- Unit test with `SetCheckBlockIndex(true)`: run the same scenario through `RebuildBlockTreeFromSubstrate`, then call `AcceptBlockHeader(B98)`.

### B. Mutators re-activate

**Claim.** Consider every event after which the eligible set (non-failed, connectable body, gate-covered, not parked, admission MATCH, permitted by the floor) can contain a block that beats the tip. Each such event is followed, under the same cs_main hold, by `ActivateBestChain`, and any blocks it had parked in side-band sets are first re-offered. Each call site's outcome is honoured: on failure the fatal latch is set and the tip move is mirrored by `UpdateForReorg`.

**Per-event table.**

| Event | Site | Re-offer | Activate | Outcome handling |
|---|---|---|---|---|
| Block body arrives (peer, RPC `submitblock`) | `SubmitBlock` 2944-2972 | `ReceivedBlockTransactions` (new block and unlinked/strand descendants) | 2965 | returns `SYSTEM_ERROR` on false; `UpdateForReorg` 2968-2971 |
| Local assembled or mined block | 2092-2110, 2342-2356 | RBT | yes, unless `AggproofAccept` fails. That only skips the new child of the tip, which `TryAddBlockIndexCandidate` already put in `m_coverage_pending`. | returns false; reorg mirrored |
| Header only | shim `ProcessNewBlockHeaders`, `ProcessNewBlockHeader` | n/a | not needed. A header alone cannot add an eligible block: a body is only accepted when its header is indexed in the same call, and admission requires a body. | — |
| invalidateblock | `NodeContext::InvalidateBlock` 2423-2440 | `InvalidateBlock` re-adds `fork_candidates` | 2435 (with `old_tip` override) | `activated && !HadFatalError()` |
| reconsiderblock | 2442-2452 | `ReconsiderBlock` re-adds subtree, ancestors, unparked | 2447 | same |
| Peer aggregate verified and adopted (cursor advance) | `VerifyStoreAggImpl` 4558-4566, 4596-4605 | `ReconsiderCoverage` | yes | return ignored; a false return implies the fatal latch |
| Transient gate unavailability clears | `RetryWithheldCoverageIfArmed` 4708-4724 | `ReconsiderCoverage` | yes | same |
| Local producer advances coverage | 4918-4945 | `ReconsiderCoverage` | yes | same |
| Startup | 841 | `SeedCandidatesAfterRecovery` | yes | startup fails on false |
| Shell-initiated (getdata `need_activate_chain`) | shim `Chainstate::ActivateBestChain` → `node.ActivateBestChain` (3009-3017) | — | yes | reorg mirrored |
| Finality floor raise | `RaiseFinalityFloorLocked` 1310 | — | none, and none needed | — |

**Why a floor raise needs no re-activation.**
- The floor only rises (`SetFinalityFloor`), and only to a height H on the active chain (`cur_id == expected_id`, 1290) that is at least `ANCHOR_SPECIE_FINALIZATION_DEPTH` below the tip.
- Raising it removes eligibility only from branches that fork below H, and the tip is not on such a branch. So the pre-raise maximum is still eligible and still maximal.
- Stale candidates forking below the floor are removed lazily by `ValidateReorg` → `FLOOR_REFUSED` (442-446).

**Re-offer correctness.**
- Every check in `TryAddBlockIndexCandidate` (874-884) is re-evaluated, with no memo except `m_coverage_latched` (session) and `m_admission_matched` (MATCH only, a deterministic function of payload-root-bound bodies).
- `m_coverage_stalled` is re-admitted at the top of each activation (395-396).
- A DEFER/LIE/TORN admission verdict is a pass-local skip; the candidate stays in the set (1306-1309), as spec line 319 requires. Its retry is driven by the next activation; for DEFER that is the ancestor body's arrival through `SubmitBlock`.

**Gap (filed; cited).**
- `store-scan-coverage-without-cursor-advance-not-reconsidered`: a verified, stored aggregate that does not raise `m_agg_active` or `m_agg_acquiring` can make a withheld block covered through the gate's store scan (`AggproofVerdict`), but `ReconsiderCoverage` is called only when `NoteAggregateAdopted` returns true.
- Two facets found in this run:
  - (a) `AggproofVerdict` itself calls `NoteAggregateAdopted` and drops the "advanced" result. A cursor advance that happens inside the gate is never followed by a re-offer, contrary to PROOF-HANDLING R9 item 3 ("Any adoption raising a cursor MUST trigger one activation re-run").
  - (b) R9 item 2 names "any new best header" and "any block-body arrival" as retry points. Neither the header path nor `SubmitBlock` calls `ReconsiderCoverage`; they re-offer only the arriving block and its unlinked descendants.
- The gate verdict is equivalent to "a verified stored aggregate exists for an ancestor in [N-AGG_LAG, N-1]", because `CoverageForBranch` ≥ N-AGG_LAG implies the same cursor block lies in the scan window. So these facets produce the same transient-park consequence as the filed issue and no new consequence. Liveness only; the tip is never wrong, only late. Not re-filed.

**Failure-mode cross-check.**
- `failure-modes.md:180`: every listed event is covered by the table; the coverage facet is filed.
- `:51`: in-memory fields before the commit outcome are covered under D.

**Confirm or rule out.**
- `csm_coverage_gate_tests`: withhold B (uncovered), store and verify an aggregate for B's ancestor A at height B-3 through a path that does not move the cursor (for example, the cursor already ahead on another branch). Assert that `ReconsiderCoverageCalls()` increments and the tip reaches B without a further event.
- Same test, with the store write done directly (no adoption), followed by an unrelated `SubmitBlock` of a non-descendant. Assert that B is connected, per R9 "any block-body arrival".

### C. Single layout per shared type

**Claim.** Every type whose objects cross between code compiled against the vendored shell headers and code compiled against Specie headers has one layout in every translation unit that touches it, and inline or out-of-line members resolve to one definition. File positions (`nFile`/`nDataPos`/`FlatFilePos::nPos`), work (`nChainWork`) and heights keep their width across the boundary.

**Inventory of same-named headers** (found by comparing `chainstate/`, `p2p/shim/` and `rpc/shim/` against `bitcoin_shell/`):
- `chain.h`: `CBlockIndex`, `CChain`, `CBlockLocator`, `CDiskBlockIndex`, `GetBlockProof`. Both use guard `BITCOIN_CHAIN_H`. The Specie version has `nDataPos`/`nUndoPos` as `unsigned int` plus seven Specie header fields; the shell version has `uint64_t` and `hashMerkleRoot`.
- `flatfile.h`: `FlatFilePos::nPos` is `uint32_t` (Specie) vs `uint64_t` (shell).
- `primitives/block.h`: the shim's 292-byte `CBlockHeader` plus a `CBlock` with `m_specie_body`, vs the shell's 80-byte versions.

**Which definition each target sees** (include order: global `include_directories(BEFORE …node/src…)`, then target dirs, then usage requirements):
- `specie_chainstate`, `specie_node`, `specie_net`, `specie_peerstack` and `specie_rpc` list `node/src/chainstate` (and `p2p/shim` where relevant) before `bitcoin_shell`, so they resolve to Specie's `chain.h`, `flatfile.h` and the shim `primitives/block.h`.
  - This includes the vendored `net_processing.cpp`, `headerssync.cpp`, `blockencodings.cpp` and `merkleblock.cpp` compiled into `specie_net`.
  - `headerssync.h`'s `CompressedHeader` was adapted field-for-field to the 292-byte header (`static_assert` 264).
- `specied`'s own `init.cpp` resolves through usage requirements; `specie_chainstate` comes before `bitcoin_shell` in the DFS closure. Any wrong resolution would also fail to compile, because `chainstate_manager.hpp` names `CBlockIndexWorkComparator` and Specie-only fields that the shell header lacks.
- The `bitcoin_shell` archive sees only the shell headers. Its TUs that touch the shared types:
  - `validationinterface.cpp`: only `GetBlockHash()` (`*phashBlock`, offset 0 in both layouts) and `nHeight` (same offset in both, since the layouts diverge only after `nFile`), plus `CBlock::GetHash()` → the out-of-line `CBlockHeader::GetHash` symbol. Its `vtx.size()` read is in an uncalled function (already noted in the ODR issue).
  - `rpc/util.cpp`: `GetTarget(CBlockIndex&)` is `#if 0`.
  - `kernel/chainparams.cpp`: builds an 80-byte `CBlock` genesis, but `CChainParams` was re-laid out to hold it behind an opaque `shared_ptr<GenesisBlockData>`, so `CChainParams` has one layout. `GenesisBlock()` has no non-shell caller.
  - `consensus/merkle.cpp`: no Specie caller of `BlockMerkleRoot`.
- `storage`, `ledger`, `tx`, `mempool`, `anchor` and `sync` lack `node/src/chainstate` on their path, but none of their TUs include `chain.h`, `flatfile.h` or `primitives/block.h` (checked direct includes and the headers they pull).

**Widths.**
- *File positions.* Specie's chain is 32-bit end to end: `BodyStore::WriteBody` → `FlatFilePos(int, uint32_t)` → `index.nDataPos` (`unsigned int`) → `CDiskBlockIndex` VARINT → rebuild (`unsigned int`) → `RepairBodyStore` (`uint32_t`). Rotation is at 128 MiB plus one record (body_store.cpp:83), so offsets stay well inside 32 bits. Live code never meets the 64-bit shell fields.
- *Work.* `nChainWork` is `arith_uint256` in both layouts. `GetBitsProof` has a single definition (`chainstate/chain.cpp:112`; the shell's `chain.cpp` is not compiled). Retarget arithmetic widens to 512 bits and narrows back (pow.cpp).
- *Heights.* `int nHeight` on both sides. The 64-bit persisted heights are compared through casts, and an out-of-range floor fails closed (node_context.cpp 676-692).

**Gap (filed; cited).**
- `duplicate-cblockheader-gethash-definitions-odr`: two strong `CBlockHeader::GetHash` symbols, and the two `chain.h` files share a guard. This run extends its inventory with the same-guard `flatfile.h` (32 vs 64-bit `nPos`) and the shim vs shell `CBlock` (different members).
- In the shell archive, inline members of these classes (for example `CBlock::CBlock()`/`SetNull()` emitted by `kernel/chainparams.cpp`) are COMDAT symbols with the 80-byte layout. They coexist with Specie's COMDATs of the same mangled name, and today the linker keeps the Specie copy only because Specie objects come first in link order.
- This is the same class of fragility (link-order or include-order resolution). No live misread was found, so it was not filed separately.

**Failure-mode cross-check.**
- `failure-modes.md:183` (ODR): instances listed above.
- `:184` (identity through wrong layout): `validationinterface` keys by `GetBlockHash`/`GetHash`, which resolve to Specie's.
- `:185` (width): none on live paths.
- `:311`: positions are bounded.

**Confirm or rule out.**
- `nm -C --defined-only specied | grep -E 'CBlock::CBlock\(\)|CBlockHeader::SetNull|CBlockIndex::GetBlockHeader|FlatFilePos'`, and check that each has one definition.
- Link with `-Wl,-Map=specied.map` and check that `kernel/chainparams.cpp.o` is pulled. If it is, check which object provides each COMDAT group.
- Add `static_assert(sizeof(CBlockIndex) == N)` and `static_assert(sizeof(FlatFilePos) == 8)` in a header included by both archives; the shell archive would fail to compile, which demonstrates the dual layout.

### D. Shell assertions and flag meanings respected

**Claim.** No state Specie can create (from peers, miners, operator events or crashes) reaches an `assert`/`Assert` in shell or shim code compiled with `-UNDEBUG`. Every flag or counter the shell branches on has the meaning upstream assumes, so the shell neither serves nor activates nor schedules wrongly because of it.

**Reachable shell assertions** (net_processing.cpp; validation_shim.cpp and peer_stack.cpp have none):
- `assert(pindexLast)` (2395). It follows `if (!processed && state.IsInvalid()) return`. The shim `ProcessNewBlockHeaders` sets `state.Invalid(...)` on every null `AcceptBlockHeader` (validation_shim.cpp 126-151; `Invalid` sets `M_INVALID` regardless of result code). On success, `last` is the last non-null index. Unreachable.
- `Assert(pindexWalk)` (2245). The walk goes from an indexed header toward genesis, and genesis is always on the active chain. Unreachable.
- `assert(pindex)` (4873, 4937). These look up hashes taken from `UpdatedBlockTip`, and the index is never erased. Unreachable.
- `assert(ret)` after `ReadBlock` (3560, 4913). Reachable only with compact blocks; `SPECIE_ENABLE_COMPACT_BLOCKS` is `false` (120) and every compact-block handler returns early. Unreachable.
- `ProcessGetBlockData` handles a `ReadBlock` failure gracefully (log and disconnect).
- headerssync `Assume`s are non-fatal in release (`Assume` is not `Assert`).

**Specie assertions on the shell boundary.**
- `ConnectTip` body assert (763). Path blocks are checked by `FindMostWorkCandidate` in the same activation. A pending entry is consumed (`ErasePendingEntry`) only by that block's own `OnConnect`, which leaves the block in one of these states: HAVE_DATA, failed, parked, or fatal. Unreachable.
- `AcceptBlockHeader` `assert(IdxValidTree(pindexPrev))` (140). Every live entry is at least TREE (Initialize raises genesis; accept raises; rows are encoded from RAM). Reachable only through a hand-corrupted index row, because status is not covered by the row's hash-to-key check, and that is fail-stop.
- `ReceivedBlockTransactions` `ArrivingCountIsUnsetOrCorrect`. Every caller passes `bb.txs.size()+1` for the same payload-root-bound body (SubmitBlock 2964, ConnectAssembledBlock 2095, mint 2346), so a re-count matches.
- `DisconnectTip` asserts (833-834). Callers stop above genesis.

**Flag meanings.**

| Flag | Upstream meaning | Specie writers | Shell readers | Verdict |
|---|---|---|---|---|
| `BLOCK_VALID_SCRIPTS` | fully validated (with ancestors) | `IdxRaiseFullyValid` after COMMITTED (809); the disk row is stamped SCRIPTS only in the C5 bytes (`make_entry` 308-313 restores live status) | `BlockRequestAllowed` (1395), getdata activation hint (1818), `IsValid(CHAIN/TRANSACTIONS)` (2271, 3874, compact-only) | matches `#csm-valid-scripts-meaning`; never raised at recovery (`#csm-restart-scripts-level`) |
| `BLOCK_HAVE_DATA` | full block on disk | `make_entry` after `WriteBody` succeeded (block_commit.cpp 235-238); `SubmitBlock` after `WriteBody` and only after payloadRoot binding (2852-2856, 2944-2954) | `FindNextBlocks` skip (977), `ProcessGetBlockData` (1858), direct fetch (2238) | the body is fsynced before the flag; never deleted in-session; `RepairTail` keeps every position named by a HAVE_DATA row, including FAILED rows written by `OnInvalidBlock` |
| `BLOCK_HAVE_UNDO` | undo on disk | never set | never read by live shell code (only in the shell's own `chain.h` serializer, not compiled live) | n/a |
| `m_chain_tx_count` / `HaveNumChainTxs` | this block and all ancestors have had data | `ReceivedBlockTransactions` (parent-counted propagation), rebuild (same rule, 115-121), genesis `nTx=1` | `FindNextBlocks` (978), getdata hint (1818), `GetChainTips` | Specie adds `CountedBodyless` (genesis; mint-staged block whose pending payload expired). The shell only uses the count to advance `pindexLastCommonBlock` or to request activation. A counted-bodyless block lacks HAVE_DATA, so the shell re-downloads it, which is the desired behaviour (spec line 307). |
| `BLOCK_OPT_WITNESS` / segwit | — | never | `CanServeWitnesses`/`DeploymentActiveAt(SEGWIT)` with `SegwitHeight = INT_MAX` | inert |

- `IsBlockPruned` and `LoadingBlocks` are stubbed to `false` (blockstorage.h 51-52), which matches never pruning.

**Failure-mode cross-check.**
- `failure-modes.md:51`: in-memory HAVE_DATA, position and count change before the commit outcome is known. On a REJECT after the body write, RAM keeps HAVE_DATA plus a durable position, and `OnInvalidBlock` persists exactly that, so they stay consistent.
- `:99`: the body is fsynced before HAVE_DATA in both writers.
- `:189`: the meanings above hold.

**Confirm or rule out.**
- Fault-inject `BodyStore::TestSetFailReads(true)` on a node serving `getdata` and confirm a disconnect, not an abort.
- Rebuild with `SPECIE_ENABLE_COMPACT_BLOCKS=true` in a scratch branch and confirm that the 3560/4913 asserts become reachable on a read fault. This documents that the constant is load-bearing.
- Corrupt one index row's nStatus VALID bits to 0, restart, send a child header, and observe the abort at line 140. This fail-stop is expected.

## Issues filed

None. Every gap found maps onto an existing filed issue:
- `issues/plausible/operator-invalidation-of-unconnected-side-branch-block-lost-on-restart.md` (A; a non-operator variant is noted above)
- `issues/plausible/reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it.md` (A)
- `issues/plausible/shim-best-header-stale-after-invalidate-reconsider.md` (A)
- `issues/plausible/store-scan-coverage-without-cursor-advance-not-reconsidered.md` (B; facets (a) and (b) above)
- `issues/plausible/duplicate-cblockheader-gethash-definitions-odr.md` (C; extended inventory above)

## Unanchored findings

None.

## Out-of-batch findings (not filed)

- **Floor-raise liveness gated on the best header.** `RaiseFinalityFloorLocked` (node_context.cpp 1357-1362) returns AwaitingSync whenever the best header has more work than the tip and forks below H. The best header includes header-only branches, `m_reconstruct_failed` (parked, lying-root) branches and admission-LIE branches, none of which can ever become the tip. A miner who publishes a heavier PoW branch whose bodies do not reproduce their header roots can hold the floor down until a reconsider or restart. This affects floor liveness (node-liveness audit), not divergence: the floor value raised later is the same.
- **Best-header tie-break is arrival-order dependent** (sub-leaf in A). It has no effect on the tip or floor, and is noted for the coverage audit as an influence on `m_agg_acquiring` and `AggPullTarget`.
- **Dead vendored code** (`chainstate/vendor/vendored_chainstate.cpp`, `block_manager_adapter.cpp`) is compiled into the production archive and carries release-mode `assert`s, including an `assert` that aborts on an undeserializable durable body. It is unreferenced today, and its header comment says no CI pin guards it.

## Items to add to enumeration lists (proposed only)

- **To `security-properties.md`:**
  - Under Best-header tracking: "Best header excludes every durably recorded failed lineage after restart, including marks whose parent has no row" (this would make the existing restart issues anchor directly on a leaf).
  - Under Mutators re-activate: "Every retry trigger the spec names (cursor advance, any new best header, any body arrival, adoption inside the gate) re-offers coverage-withheld blocks".
  - Under Single layout: "Exactly one linked definition per shared symbol and one layout per shared class, independent of include and link order".
- **To `failure-modes.md`:**
  - "A side-band re-offer (`ReconsiderCoverage`) gated on a function's return value that a second caller (the gate itself) discards."
  - "Same-named vendored and native headers resolved by include-path order (`chain.h`, `flatfile.h`, `primitives/block.h`), so inline COMDATs of two layouts coexist in one link."
  - "Best-header-gated decisions (floor raise, aggregate fetch target) blocked by a heavier branch that can never become eligible (header-only, parked, LIE)."
- **To `code-locations.md`:**
  - `node/src/chainstate/flatfile.h` vs `node/src/bitcoin_shell/flatfile.h`
  - `node/src/bitcoin_shell/kernel/chainparams.{h,cpp}` (opaque genesis holder)
  - `node/src/bitcoin_shell/headerssync.h` (`CompressedHeader`)
  - `node/src/p2p/shim/node/blockstorage.h` (pruning stubs)
  - `node/src/chainstate/vendor/` (dead, asserting)
  - `node/CMakeLists.txt` and the top-level `CMakeLists.txt` include-directory order
  - `node/src/node/node_context.cpp::RaiseFinalityFloorLocked` (best-header gate) and `::NoteAggregateAdopted`/`::BlockingBranchRef`
- **To `spec-statements.md`:**
  - PROOF-HANDLING R9 item 2's trigger list (already quoted at line 687), split out as its own statement for the mutators leaf.
  - CSM §6 "re-seed the candidate set and `m_best_header`" (line 549), linked to the best-header leaf.

## Missing from targets

- Upstream Bitcoin Core v32.1 (already recorded), for confirming which upstream `net_processing` asserts were kept vs changed (for example, upstream's handling of `ReadBlock` failure in getblocktxn).
- No build: link maps and `nm` output are needed to settle C's COMDAT resolution.

## Known and pending (recorded once)

The fold verifying keys and verifier profile predate the recursion-profile raise (23/59/62). Not encountered in this batch.

## Ambiguities / uncertainties

- **"Floor raise" as a re-activation trigger (B).** The leaf lists it, but a raise can only shrink eligibility off the active branch. I read the leaf as "no stale selection survives the event" and argued that none can. If the intent is that a raise must also proactively drop candidates forking below the floor, the code does that lazily (`FLOOR_REFUSED`), which never yields a wrong tip.
- **R9 trigger list (B).** "retry when a cursor advances, on any new best header, or on any block-body arrival" may be descriptive rather than normative, since the MUST is about not looping. I treated the missing triggers as a facet of the filed liveness issue, not as a separate violation.
- **C include-order claim.** The claim that `specied`'s `init.cpp` resolves `<chain.h>` to the Specie header depends on CMake's usage-requirement ordering. Static reading plus the compile-failure argument supports it; a build log (`-H` or `compile_commands.json`) would settle it.
