# Sub-property Audit Run: cursor monotonicity, gate/fork-choice agreement, fail-closed verdict authority, verdict and latch invalidation

**Batch**: `security-properties.md` → Verifier input handling and node acceptance → Node acceptance gating on verified aggregates, children l.162-165

## Items audited

- A (Coverage cursor monotonicity and branch currency): **argument closes for gating and fork choice.** Every write of `m_agg_active`/`m_agg_acquiring` takes a verified or verified-flagged index. Replacement on the tip's branch is strictly height-increasing (`NoteAggregateAdopted`, node_context.cpp:4088-4113). Every gate, fork-choice, pull-trigger and announcement read goes through `CoverageForBranch`, which branch-checks each cursor against the evaluated block (4116-4124). Residuals that are spec deviations, not soundness gaps: the cursor may name a header-only descendant of the tip, or an abandoned or invalidated block after a connect-only reorg or `InvalidateBlock`. Serving reads use store presence, which is the known issue `aggregate-serving-selects-by-store-presence-not-verification` (cited, not re-filed).
- B (Gate and fork-choice coverage agreement): **argument closes.** `FindMostWorkCandidate` (chainstate_manager.cpp:1290-1340) and `ConnectTip` (771-777) both call the same `PassesCoverageGate` → `coverage_gate_` → `AggproofVerdict` + `AggCovered`. Every block on the candidate's non-active path is gated at selection, and the same blocks are gated again at connect. All candidate selection goes through `FindMostWorkCandidate`: every `ActivateBestChain` caller passes `nullptr`.
- C (Single fail-closed verdict authority): **gap filed (Info).** There is one classifier per verdict (`AggproofVerdict`/`ClassifyAggCoverage` for coverage, `VerifyBlockRootsForAdmission` for admission), and both fail closed. But five layers in front of them return covered/MATCH when unwired: `PassesCoverageGate` with no gate, the gate lambda with enforcement off, `AdmissionVerdictFor` with no sink, `CoinStateCommitSink::VerifyRootsForAdmission` when unwired, and the interface default. All are unreachable in production because of the wiring order in `Startup` and the init refusals. Filed `coverage-and-admission-verdict-forwarders-default-to-covered-when-unwired`.
- D (Verdict and latch invalidation): **argument closes under the "scoped" reading, except the known restart latch seed.** `m_agg_verified_ancestors` and `m_admission_matched` are keyed by immutable index entries whose verdict inputs never change. Branch is applied at read time. Both are in-memory, so restart clears them. The verifier key cannot change within a process: `SetAggregateVerifier` is only reachable before `Startup`, and daemon reconnects re-check the VK. The one gap is the coverage latch seeded at restart, already filed as `coverage-latch-restored-at-restart-without-reverification` (cited, not re-filed). Under the literal reading ("invalidated on disconnect, reorg") the verified set, admission memo and latch are not invalidated on disconnect or reorg. I argue below that invalidation is unnecessary for soundness, because their inputs are immutable functions of the block index.

## Items deferred

- None.

## Items skipped

- None.

## Sub-leaves identified

- Inside A: `Cursor writes take only verified indices`: every one of the 11 write sites was enumerated (below). **Closes.**
- Inside A: `Strict height monotonicity on the active branch`: `A->nHeight > m_agg_active->nHeight` when the current cursor is on the tip's branch. **Closes.** There are two conservative regressions. `CommitAggregate` drops the cursor to the nearest flagged ancestor when the producer overwrites the cursor block's bytes (4644-4652). `UpdateForReorg` may pick the acquiring object even when a higher flagged ancestor exists. Both shrink coverage and never widen it.
- Inside A: `Cursor names a block on the active chain`: **does not hold literally, harmless.** `NoteAggregateAdopted` accepts any A with `OnSameBranch(A, tip)`, which includes header-only descendants of the tip. After a connect-only advance onto a sibling branch, or after `InvalidateBlock`, the cursor can name a block off the active chain until the next adoption or disconnect-reorg. Every reader is branch-checked, so the effect is limited to status/RPC reporting. Spec deviation from PHS §1 "on the active chain"; not filed.
- Inside A: `ACQUIRING restricted to the acquisition target`: **does not hold literally, harmless for soundness.** When `m_agg_acquiring` is null or off-target, any verified off-tip-branch aggregate becomes the acquiring object. PHS §4.1 says it should be discarded unless it is on the current target. Coverage from it is still a verified aggregate on the gated block's branch.
- Inside A: `Flag insert in ProduceBundleUpTo without a byte-equality re-check`: 4900-4924 reads the top aggregate under `cs_main`, verifies off-lock, and inserts the flag with no `held == agg` re-check (unlike `VerifyStoreAggImpl` 4592-4597). **Closes today.** The only writer of unverified bytes is `CommitAggregate`, which runs on the same (single) producer thread. Peer writes happen only when `!Has` and are verified. Erase happens only for bytes that fail verification. So the flag always vouches for bytes that verified. This is safe because of an invariant ("one producer thread") that nothing asserts. Recorded here, not filed. The earlier run log `depth4-verdictcov-...` says this site re-checks byte equality, which is inaccurate. Its conclusion still holds.
- Inside B: `Candidate bypass paths`: `AddTipCandidate` from old-tip re-add, FAILED-tip rollback, recovery leaf scan and `Initialize` are all re-gated in `FindMostWorkCandidate` and `ConnectTip`. **Closes** (modulo the latch).
- Inside C: `Coverage classifier fail-closed`: `NullVerifier` → −1 → `TransientUnavailable`. VK missing → `ConfigUnavailable`. No stored aggregate → `Pending`. **Closes.**
- Inside C: `Verifier forwarders fail-closed`: `ProverClient::Verify` maps transport errors, a bad op status, a wrong verdict length and an out-of-range verdict to −1. `FoldVerifier` maps an empty VK to `VK_UNAVAILABLE`. **Closes.**
- Inside C: `Plumbing forwarders fail-closed`: **gap (Info, filed).**
- Inside D: `Admission MATCH memo staleness`: every input is authenticated: own body by payloadRoot, maturity ancestors by payloadRoot, parent body by payloadRoot inside `RequiredBaseFee`, and header fields. Connect re-derives the same roots in `DeriveCheckedEffects`. **Closes.**

## Context loaded

- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (part), SECURITY-ISSUE-TEMPLATE; `security-properties.md` (full); `context/specie/TARGET.md`.
- spec-statements: `#phs-*` (coverage def, connectable prefix, persisted cursor, cursor-monotonic-branch-current, R9 no-memo, announcement filter, adopt table, acquiring-not-served, miss handling, reorg), `#aggproof-connectable-prefix`, `#aggproof-deferral-no-fallback`, `#activation-connectable-prefix-def`, `#csm-coverage-latch`, `#csm-inv2-covered-latched`, `#csm-one-authority-admission-verdict`, `#csm-admission-verdict-memo-match-only`, `#reorg-effects-agg-cursor`, `#fpsm-i1-store-derived-cursor`. Read directly: `PROOF-HANDLING-SPEC.md` §1-§4.6, `CSM-STATE-MACHINE.md` §8, `REORG-EFFECTS.md`, `RESTART-RECOVERY.md`.
- failure-modes: l.401-403, 419-449 (latch, gate, cursor, acquiring, adoption, scalar coverage, gate/fork-choice source mismatch, admission memo/forwarder defaults), 451-456 (concurrency, verifier swap).
- Code read: `node/node_context.cpp` 416-870 (selected: sink wiring 489-500, gate install 549-561, seed 662, sink 781, cursor restore 783-800, first activation 841), 1050-1110, 2090-2110, 2338-2365, 2990-3020, 3843-3934, 3979-4000, 4060-4480, 4480-4700, 4805-4945, 5030-5047, 5066-5130; `chainstate/chainstate_manager.cpp` 384-560, 633-965, 1255-1353; `chainstate/coin_state_commit_sink_graft.cpp` 525-535; `chainstate/state_commit_sink.hpp` 50-65; `node/init.cpp` 340-370, 490-545; `node/node_producer_env.hpp` 55-80, 140-185; `consensus/fold/aggregate_verifier.hpp`, `aggregate_verifier_fold.cpp`, `prover_client.cpp` 585-620, 737-847; `p2p/shim/validation_shim.cpp` 245-263; `node/peer_stack.cpp:136`.
- Prior research: run log `depth4-verdictcov-samebranch-persisted-nofallback-A-B-C-D.md`. Issues `coverage-latch-restored-at-restart-without-reverification`, `aggregate-serving-selects-by-store-presence-not-verification`, `aggregate-acceptance-ignores-native-block-verdict`, `producer-stores-and-folds-on-unverified-aggregates`.

## Argument summary

### A. Coverage cursor monotonicity and branch currency

Claim, strongest reading: (i) `m_agg_active` only ever names a block whose aggregate passed full verification under the current process's verifier. (ii) It is replaced only by a verified aggregate of strictly greater height on the active chain, or by a verified acquiring aggregate at a switch. (iii) Every coverage read that feeds gating, fork choice or serving reflects the current active chain. The adversary is a peer or miner who controls delivery order across reorgs, restarts and concurrent connections.

1. **Writes of `m_agg_active` and `m_agg_acquiring`.** Found with grep over `node/src` and read site by site:
   - `NoteAggregateAdopted` (4096-4110) is the only general writer. Its callers are:
     - `AggproofVerdict` 4254: flag ∧ `Has`.
     - `AggproofVerdict` 4266: fresh rc 0 on the stored bytes, under `cs_main`.
     - `VerifyStoreAggImpl` 4559: re-adopt held bytes that are flagged or were just verified, with a byte-equality re-check.
     - `VerifyStoreAggImpl` 4599: rc 0 on peer bytes that were written fresh or are byte-equal to the store.
     - `ProduceBundleUpTo` 4923: rc 0 on the top fold (see sub-leaf).
   - `Startup` 790-791: rc 0 on stored bytes after the verifier is installed (init.cpp:499/503 runs before `Startup` at 538). The null verifier returns −1, so a missing verifier adopts nothing.
   - `UpdateForReorg` 5113-5121: promotes the acquiring object (itself set only through `NoteAggregateAdopted`), or takes the nearest flagged ancestor of the new tip.
   - `CommitAggregate` 4645-4654: sets the cursor to null or the nearest flagged ancestor, and nulls the acquiring object.
   So (i) holds. The verified flag is set only on rc 0 for the same index (sibling run, A.2-A.3). It is erased before any overwrite (`CommitAggregate` 4643) or erase (`EraseProvablyBadAggregateAt` 4627).
2. **Monotonicity.** In `NoteAggregateAdopted`, if A is on the tip's branch, the cursor is replaced only when it is null, off the tip's branch, or lower than A (`A->nHeight > m_agg_active->nHeight`). Equal or older aggregates are not adopted, which matches PHS I6. The "off the tip's branch" arm is the reorg case that the spec allows ("A reorg can move `agg_active`'s block off the active chain"). The other regressions (`CommitAggregate` and the flagged walk in `UpdateForReorg`) move the cursor to a verified ancestor, which reduces coverage. None of them can raise the cursor without a verified aggregate.
3. **Branch currency of reads.** `m_agg_active` and `m_agg_acquiring` are read only by `NoteAggregateAdopted`, `CoverageForBranch`, `CommitAggregate`, `UpdateForReorg` and a test accessor. `CoverageForBranch(X)` counts a cursor only if `OnSameBranch(cursor, X)` (ancestor-at-height equality). Its callers are:
   - the gate fast path (4237): X = the gated block;
   - `AggPullTarget` (4152): X = best header, which matches PHS §4.3's `coverage(best_known_header)`;
   - `CoverageForAnnouncement` (4478): X = the announced block, which matches PHS §3;
   - `VerifyStoreAggImpl`'s already-held test (4520);
   - `BranchCoverage`: status and episode tracking only.
   So no gate, fork-choice or pull read is stale. A stale cursor can only fail the branch test.
4. **Serving reads.** `CoverageHeight`, `ActiveAggregate` and `ActiveAggregateBytes` walk from the active tip, which is branch-current by construction as PHS §1 prescribes. They select by store presence, not verification. `HeldAggregateForBlockHex` serves by hash on any branch, including an ACQUIRING aggregate (PHS §4.3 R2 says that is never served). Both are the known issue `aggregate-serving-selects-by-store-presence-not-verification`, cited and not re-filed. The memos in front of them (`m_cov_memo_*`, `m_agg_active_neg_*`) are keyed by tip hash and `m_agg_store_epoch`, which every store mutation bumps (4580, 4629, 4657; these are the only `Write`/`Erase` sites).
5. **Concurrency.** All cursor reads and writes happen under `cs_main` (`AssertLockHeld` in `NoteAggregateAdopted` and `CoverageForBranch`). Off-lock verification derives its inputs from an immutable index entry, so a reorg in between cannot change what was verified, only whether it gets adopted.

Gaps: none that widen coverage. The spec deviations listed under sub-leaves are recorded in Ambiguities.

Confirm/refute tests: (a) regtest with a mock verifier. Hold tip T, deliver an AGGPROOF for a header-only descendant D of T, then connect a sibling branch from T. Assert `AggActiveHeightForTest()` reports D's height while `CoverageForBranch(new tip)` excludes it. This demonstrates the off-chain cursor is inert. (b) PHS I6 test: feed an older and an equal aggregate and assert the cursor does not move (`aggproof_retain_tests`).

### B. Gate and fork-choice coverage agreement

Claim: the connect gate and fork choice's connectable-prefix decision read the same branch-checked coverage, so no branch becomes an activation candidate on coverage the gate would refuse (and, for liveness, the reverse).

1. **One predicate.** `PassesCoverageGate` (739-744) is the only coverage check in `chainstate/`. It is used by `TryAddBlockIndexCandidate` (879), `FindMostWorkCandidate` (1302, for every block from the candidate down to the active chain) and `ConnectTip` (773). It delegates to the single `coverage_gate_` lambda installed in `Startup` (553-561), which uses `AggproofVerdict(&index, true)` and `AggCovered`. Nothing in fork choice consults only the acquiring object, the raw cursor or a separately stored scalar.
2. **What fork choice computes.** The code does not compute `min(contiguous body, coverage(X)+AGG_LAG)` as a number. A candidate is selectable only if every block on its non-active path has a connectable body, is not failed, passes the gate, is not parked, is not stalled, and has an admission verdict of MATCH. So the selected candidate is its own connectable prefix. Prefixes of a blocked candidate re-enter through `m_coverage_pending`/`ReconsiderCoverage`. `TrySwitchToNewTip` then compares the candidate's full work against the tip (642), which equals its connectable work. This is equivalent to PHS §1 for agreement purposes.
3. **Same inputs at both evaluations.** `AggproofVerdict(B)` is a function of B's ancestry (immutable), the two cursors (branch-checked), the verified flags (A) and the store. Between `FindMostWorkCandidate` and `ConnectTip` in one `ActivateBestChain` pass, under `cs_main`, only the gate's own side effects can change those inputs. Adoption can only raise coverage. `erase_bad` removes bytes that fail verification, so a block covered at fork choice by those bytes would have failed there too. If the result does flip (a transient verifier error at connect), the outcome is `ABORT_UNCOVERED` → `COVERAGE_STALLED_RETRY` (withhold), never a connect.
4. **Selection entry.** All callers pass `pindexMostWork = nullptr` (grep over `node/src`, `p2p/`, `rpc/`), so `FindMostWorkCandidate` is always the selector. The p2p shim routes through `node.ActivateBestChain()` (peer_stack.cpp:136 → node_context.cpp:3009), which also runs `UpdateForReorg`.
5. **Latch.** Fork choice and connect consult the same latch, so they agree. Whether the latch itself is right is item D.

Failure-mode cross-check: l.444 (different coverage sources in gate and fork choice) does not apply. l.427 (bypass re-add paths) is re-gated in fork choice. l.426 (latched coverage counted in ranking) is present by design (CSM inv.2) and conflicts with PHS R9 (known; see the latch issue).

Confirm test: functional. Two branches, where the heavier one is covered only by an ACQUIRING aggregate that is a descendant of its tip. Assert that the candidate is selected and connects, and that removing the acquiring object (for example via a producer `CommitAggregate` of the same id) prevents both selection and connect.

### C. Single fail-closed verdict authority

Claim: coverage and admission verdicts each come from one classifier. Every memoizer or forwarder in front of a classifier returns rejection (not covered/MATCH) when its downstream is unwired or it has no entry, except for the `N ≤ AGG_LAG` ramp.

1. **One classifier each.** For coverage: `AggproofVerdict` + `ClassifyAggCoverage` (4202-4307). All acceptance consumers use `AggCovered` or the exhaustive switch in `AggproofAccept`: the gate lambda 557, mint 2098/2344, submit 3001-3002. `ObserveAggregate` only logs. The miner waits (`MineTo`, `generate` RPC) are advisory: the block still passes the chainstate gate. For admission: `VerifyBlockRootsForAdmission` (3881-3934) is the only fact-deriving site. `SubmitBlock` (2905-2925) and connect (`DeriveCheckedEffects`) recompute the same roots as additional necessary conditions. A block must pass all of them, so no weaker site can admit on its own.
2. **Classifiers fail closed.** Null verifier → −1 → `TransientUnavailable`. No VK → `VK_UNAVAILABLE` → `ConfigUnavailable`. No stored aggregate in range → `Pending`. An erroring daemon → −1 (prover_client.cpp:744-801). The ramp is `N ≤ AGG_LAG` (4226), short-circuited before the floor is computed, as PHS §1 requires. Admission returns `DEFER`/`TORN` on missing or torn bodies.
3. **Forwarders and memoizers.**
   - `PassesCoverageGate`: no gate → covered; latch hit → covered (item D).
   - The gate lambda: `!m_aggproof_enforce` → covered.
   - `AdmissionVerdictFor`: no sink → MATCH; memo hit → MATCH.
   - `CoinStateCommitSink::VerifyRootsForAdmission`: unwired → MATCH.
   - `IStateCommitSink` default → MATCH.
   **This is the gap.** These are fail-open defaults, and `CSM-STATE-MACHINE.md` §8 explicitly documents the admission ones.
4. **Reachability.** In production none of these defaults fire:
   - the gate is installed at `Startup`:553, right after `ChainstateManager` construction (549) and before any activation (841);
   - enforcement-off is refused off regtest (init.cpp:355-362);
   - the admission verifier is wired at 499, and the sink is set at 781, before 841;
   - the only other production `NodeContext` creator is regtest-only (node_run_main.cpp:71).
   For admission, connect re-derives everything anyway. For coverage there is no backstop. So the property is violated structurally (the forwarders fail open) but not exploitably. Filed at Info as a fragility.

Confirm test: in the issue's Reproduction section (unit test with no `SetCoverageGate`).

### D. Verdict and latch invalidation

Claim, strongest reading: every memoized verdict, verified-ancestor set and coverage latch (i) is scoped to the verifier and key it was derived under, (ii) is scoped to the branch, and (iii) is invalidated on disconnect, reorg, restart or key change. I argue (iii) as "invalidated wherever its inputs can change", because a memo whose inputs are immutable needs no invalidation. I flag the literal reading as an ambiguity.

1. **Inventory of memoized state** (grep over `node/src`, production only):
   - `m_agg_verified_ancestors`: positive aggregate verdict per index.
   - `m_coverage_latched`: per-block gate pass.
   - `m_admission_matched`: positive admission verdict.
   - `m_cov_memo_*` and `m_agg_active_neg_*`: store-presence walks.
   - The producer's `Cov()` memo.
   - `m_coverage_pending`/`m_coverage_stalled`: negative side-band, re-evaluated.
2. **Verifier and key scope.** The key is fixed per process. `FoldVkFor(rules_version, ring_depth)` is compiled in. `SetAggregateVerifier`/`SetOwnedAggregateVerifier`/`EnableMockVerifier` are called only from init.cpp:499/503/526/532, all before `Startup` (538). No RPC reaches them. `SetAggregateVerifier` clears the verified set anyway (3982). The daemon verifier re-checks the daemon's VK digest against the pin on every reconnect of the verify socket (`RequestResilient` → `CheckVerifyVk`, prover_client.cpp:615-618). So no verdict from one key is used under another within a process. Across a restart, all memos are in-memory and start empty. The cursor is re-verified (790). The exception is the latch, re-seeded for the whole recovered active chain with no re-verification. That is the known issue `coverage-latch-restored-at-restart-without-reverification`, cited and not re-filed.
3. **Branch scope.** `m_agg_verified_ancestors` and `m_admission_matched` are keyed by `CBlockIndex*`. Their inputs are a pure function of that entry:
   - aggregate verdict: header bytes, height, `nChainWork − genesis.nChainWork`, genesis id, and the constant genesis root (`DeriveAggVerifyInputs`);
   - admission verdict: the payloadRoot-authenticated own body, payloadRoot-authenticated maturity-ancestor bodies, the payloadRoot-authenticated parent body (`RequiredBaseFee` 168-173), and header fields.
   Index entries are immutable and never freed at runtime. So the verdict "A's aggregate verifies" or "B's roots re-derive" is branch-independent. Whether it *covers* a given block is decided at read time (`CoverageForBranch`, and the ancestor walk in `AggproofVerdict`). No invalidation on disconnect or reorg is needed for soundness. The latch records "B passed the gate". That fact rests on B's immutable ancestry plus verdicts that cannot be revoked within the process, so it too is branch-independent in-process.
4. **Byte-level invalidation.** A verified flag is erased before its bytes are overwritten (`CommitAggregate` 4643) or erased (4627). Peer writes happen only when nothing is held (4582). The flag-hit path additionally requires `Has()` (4252). Cursors whose bytes are overwritten are reset (4644-4654).
5. **Store-presence memos** are keyed by tip hash and store epoch. Every store mutation bumps the epoch (4.A.4), and a tip change invalidates by key. The producer `Cov()` memo is keyed by tip and `m_agg_gap_epoch`, which is bumped on erase. Producer coverage itself is unverified (known issue `producer-stores-and-folds-on-unverified-aggregates`).
6. **Atomicity of a verifier swap** (failure mode l.455). `SetAggregateVerifier` clears the set under `cs_main` and then swaps the pointer after releasing it. A verification in flight under the old verifier could re-flag. This is unreachable because no swap happens after `Startup`. Recorded, not filed (the latch issue already mentions the swap not clearing cursors or the latch).

Confirm/refute tests: (a) the latch-restart test in the cited issue. (b) A unit test with a fault injection that calls `SetAggregateVerifier` with a rejecting mock after `Startup`. Assert the gate still passes via the cursor and the latch. That documents that only the pre-Startup ordering guards the swap.

## Issues filed

- `/workspace/audits/aggregate-soundness/issues/plausible/coverage-and-admission-verdict-forwarders-default-to-covered-when-unwired.md` (Info), anchored to C.

Known issues cited (not re-filed):
- `coverage-latch-restored-at-restart-without-reverification` (D: restart latch seed; key change across restart).
- `aggregate-serving-selects-by-store-presence-not-verification` (A: serving reads use store presence; serving the ACQUIRING aggregate by hash).
- `producer-stores-and-folds-on-unverified-aggregates` (D: producer `Cov()`).
- `aggregate-acceptance-ignores-native-block-verdict` (A: a cursor or acquiring object can name a natively failed block).

Known and pending (operator), recorded once: the checked-in fold VKs, `docs/spec/verifier-profile.json` and derived fixtures predate the recursion-profile raise (23/59/62).

## Unanchored findings

- None.

## Out-of-batch findings

- (l.153 concurrency / l.155 publication ordering, not my label) `ProduceBundleUpTo` inserts the verified flag (4922) with no byte-equality re-check after the off-lock verify. It is safe only because `CommitAggregate` runs solely on the single producer thread and every other store writer writes verified bytes. A second producer path, or a `DriveProducerOnceForTest`-style call reachable at runtime, would break this. Not filed.
- (spec conformance, liveness) the cursor regresses in `CommitAggregate`, and `UpdateForReorg` promotes the ACQUIRING object even when it is lower than a flagged ancestor on the new branch. Both are conservative.
- (PHS §4.1, liveness and resource use) ACQUIRING accepts any verified off-branch aggregate when the slot is empty or off-target, not only aggregates on the acquisition target.

## Items to add to enumeration lists (proposals only)

- **To `security-properties.md`**: under l.164, `Fail-closed verdict plumbing — every forwarder, memoizer or interface default between an acceptance site and its classifier (coverage gate hook, admission sink, admission verifier hook) yields rejection or DEFER when unwired, so wiring order is not load-bearing`. Under l.165, reword "invalidated on disconnect, reorg, restart or key change" to "invalidated whenever any input it depends on can change, and never restored across restart without re-establishment", which the code satisfies except for the latch seed.
- **To `failure-modes.md`**: `Positive verified-flag inserted after off-lock verification without re-checking that the store still holds the verified bytes (relies on a single-writer invariant)`. Also `Coverage cursor adopted for a header-only descendant of the tip, leaving a cursor that names a block never on the active chain`.
- **To `code-locations.md`**: `node/src/chainstate/coin_state_commit_sink_graft.cpp:VerifyRootsForAdmission` (unwired → MATCH); `node/src/chainstate/state_commit_sink.hpp:VerifyRootsForAdmission` default; `node/src/node/node_producer_env.hpp:Cov` (store-presence memo keyed by tip and gap epoch); `node/src/consensus/fold/prover_client.cpp:RequestResilient/CheckVerifyVk` (VK re-check on reconnect, the key-change guard for D).
- **To `spec-statements.md`**: `PROOF-HANDLING-SPEC.md` §1 "Cursor monotonicity" and "Branch-currency" as two separate items (currently combined in `#phs-cursor-monotonic-branch-current`). Also `CSM-STATE-MACHINE.md` §8 lines 642-649 (the fail-open admission defaults) as its own item, to pair with the l.164 property, which contradicts it.

## Missing from targets

- None needed for this batch.

## Ambiguities / uncertainties

- D's literal wording ("invalidated on disconnect, reorg") would make the immutable-keyed verified set and admission memo violations. I argued the purpose (no verdict outlives its inputs), and those memos satisfy it. If the user intends the literal reading, `m_admission_matched` and `m_agg_verified_ancestors` are never invalidated on reorg, by design.
- C contradicts the node spec. `CSM-STATE-MACHINE.md` §8 documents MATCH-on-unwired as intended. The filed issue proposes changing both.
- A's "on the active chain": the code adopts descendants of the tip, which PHS §1 does not literally allow. I judged it harmless because every reader is branch-checked.
- PHS R9 ("Gate outcomes MUST NOT be memoized per block") versus the CSM latch is unresolved. See the cited latch issue.
- No dynamic confirmation was possible (no toolchain). Each step names its static evidence and a confirming test.
