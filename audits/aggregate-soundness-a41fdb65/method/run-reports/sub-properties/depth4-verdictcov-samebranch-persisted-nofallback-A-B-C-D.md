# Sub-property Audit Run: verdict coverage, same-branch predicate, persisted re-verification, no unverified fallback

**Batch**: `security-properties.md` l.157 (under Check-use identity across copies) and l.159-161 (under Node acceptance gating on verified aggregates)

## Items audited

- A (Verdict input coverage: a cached or reused verdict covers every field of its input that the caller later relies on, so it is never reused for an input that differs in an unchecked field): **the argument closes.** The only positive aggregate verdict cache is `m_agg_verified_ancestors`, a set of `CBlockIndex*`. Every verifier input (header bytes, so the state/ring/exec/bridge roots, base fee and rulesVersion; height; `nChainWork − genesis.nChainWork`; genesis id; pinned genesis root) is a pure function of that immutable index entry (`DeriveAggVerifyInputs`, `VerifyAggregateForAncestor`). Branch is applied at read time, not cached. Release verdicts are not cached positively: block connect re-verifies at the block's own height and placement (`BridgeState::ApplyBlock` via `block_commit.cpp:155-160`). Residuals are noted below; none of them is new.
- B (Coverage same-branch predicate: coverage is counted only from verified aggregates for the block itself, an ancestor or a descendant on the active or candidate branch, and is re-evaluated on reorg): **the argument closes for the live gate.** `CoverageForBranch` and the `AggproofVerdict` ancestor walk are branch-relative to the gated block, and the gate runs at every `ConnectTip` and fork-choice step. The one exception to "re-evaluated on reorg" is the coverage latch (D/C gap, filed as Info).
- C (Persisted aggregate re-verification: a cursor or aggregate restored from disk or cache is re-verified before it counts as coverage or a fold input): **closes for coverage, does not close for fold input.** The cursor restore and the gate's slow path re-verify. The fold input (`prev_agg`) is raw store bytes, a gap already filed as `producer-stores-and-folds-on-unverified-aggregates`, which I cite rather than re-file. The restart-seeded latch is a restored coverage *status* with no re-verification (filed, Info).
- D (No unverified fallback: no path such as an IBD exemption, latch, native-validation fallback or ramp heights lets blocks above the lag floor activate without verified coverage beyond what the spec allows): **closes except for the latch.** There is no IBD exemption (the code is stricter than PHS D2), no native fallback, and the ramp is exactly `N ≤ AGG_LAG = 6` (a constant). `-aggproof=0`, `-provefri≠0`, mock verifiers and no-fold builds are refused on value-bearing networks. Latch gap: filed `coverage-latch-restored-at-restart-without-reverification` (Info).

## Items deferred

- None.

## Items skipped

- None.

## Sub-leaves identified

- Inside A: `Aggregate verified-flag keying`. The verified mark (`m_agg_verified_ancestors`) is keyed by an index entry whose header, ancestry, work and genesis are immutable. It is invalidated on every overwrite or erase of the stored bytes and on verifier swap. **Closes.**
- Inside A: `Off-lock verify-then-adopt identity`. In `VerifyStoreAggImpl` and `ProduceBundleUpTo`, inputs are derived under `cs_main`, verification runs off-lock, and adoption back under `cs_main` requires either a fresh write of the verified bytes or byte equality with the store. **Closes.** Because the inputs are a pure function of the index entry, a reorg in between cannot change them.
- Inside A: `Release verdict reuse across placement or tip`. Mempool admission keeps only negative caches (`m_perm_reject`, `m_tip_reject`, cleared on connect/disconnect). Connect re-verifies. **Closes** for aggregate soundness. The known issue `release-admission-commits-snapshot-height-verdict-on-stale-tip` covers the admission side.
- Inside B: `Descendant coverage`. A cursor at a descendant D covers B because D's aggregate attests D's chain through in-circuit parent linkage. **Closes**, conditional on the in-circuit linkage, which belongs to other sub-properties.
- Inside B/D: `Coverage latch across disconnect and restart`. Sound in-process. The restart seed restores status from an earlier process. **Gap (Info, filed).**
- Inside C: `Fold-bake cache restored from disk`. The production-FRI cache is anchored to the pinned `fold_vk_sha256` (`fold_cache.rs:anchor_or_reject`), fail-closed. **Closes** against the in-scope adversary. Writing the cache needs local disk access.
- Inside D: `Ungated candidate-insertion paths` (`AddTipCandidate` from recovery leaf scan, old-tip re-add, invalidate/rollback parents). These cannot lead to activation, because `FindMostWorkCandidate` gates every non-active ancestor, including the candidate itself, and `ConnectTip` gates again. **Closes**, modulo the latch.

## Context loaded

- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `security-properties.md` (property paragraph, scope, out-of-scope, l.140-166); `context/specie/TARGET.md`.
- code-locations: the node coverage block (l.257-311: AggregateStore `Has`, IAggregateRelay, ChainstateManager coverage gate, latch, candidates, recovery seed, IBD) and the NodeContext coverage block (l.491-563, l.582: AggVerdict/ClassifyAggCoverage, cursors, `CoverageForBranch`, `BranchCoverage`, `CoverageHeight`, `VerifyStoreAggImpl`, `CommitAggregate`, Startup restore, producer `Cov`).
- spec-statements: `#aggproof-coverage-same-branch`, `#aggproof-deferral-no-fallback`, `#phs-coverage-def`, `#phs-gate-and-ramp`, `#phs-persisted-cursor-reverify`, `#phs-cursor-monotonic-branch-current`, `#phs-r9-retain-not-invalidate`, `#phs-d2-ibd-exemption`, `#phs-rationale-single-retained-shared-prefix`, `#fpsm-cov-derivation`, `#fpsm-verified-only`, `#csm-coverage-latch`, `#csm-inv2-covered-latched`, `#csm-sideband-sets-empty-on-restart`, `#rr-stored-aggregates-reverify`.
- Code read: `node/src/node/node_context.cpp` (Startup 416-870 selected, 3979-4110, 4116-4660, 4880-4930, 5095-5150, 5197-5223); `node/src/chainstate/chainstate_manager.cpp` (380-420, 495-535, 690-820, 855-895, 940-962, 1285-1352); `chainstate/chain_persistence_graft.cpp` (80-135); `chainstate/state_recovery.cpp` (40-140); `chainstate/block_commit.cpp` (140-200, 255-270); `node/init.cpp` (340-540); `consensus/fold/aggregate_verifier.hpp`; `prover/fold/specie-fold/src/fold_cache.rs` (1-80, 440-510); `mempool/release_admission.{hpp,cpp}` (cache sites only).
- Prior research: run logs `depth1-forkint-extbind-checkuse-gating-A-B-C-D.md` and `depth4-checkuse-anchoring-chainview-concurrency-storedrecord-A-B-C-D.md`; issues `aggregate-acceptance-ignores-native-block-verdict`, `aggregate-serving-selects-by-store-presence-not-verification`, `producer-stores-and-folds-on-unverified-aggregates`.

## Argument summary

### A. Verdict input coverage

Claim (strongest reading): every memoized or reused "verified/covered" verdict is keyed so that it cannot be applied to a different header, height, work, genesis, ruleset, key or branch than the one it was computed for.

1. **The verifier's inputs are all derived from one index entry.** `DeriveAggVerifyInputs(A)` and `VerifyAggregateForAncestor(A)` (node_context.cpp:4360-4398) take the header bytes from `A->GetBlockHeader().Serialize()`, `rules_version = A->rulesVersion`, `height = A->nHeight`, `cum_work = A->nChainWork − A->GetAncestor(0)->nChainWork`, `gid = A->GetAncestor(0)->GetBlockHash()`, and `groot = RGenesisStateRootBytes()` (a constant). None of these come from the peer or from the proof. The header hash identifies a `CBlockIndex`, and the index's `pprev` chain, `nHeight` and `nChainWork` are fixed when it is created. So (A's hash) → (all inputs) is a function.
2. **The cache is keyed by that same entry.** `m_agg_verified_ancestors` is a `std::set<const CBlockIndex*>` guarded by `cs_main`. Inserts happen only right after an rc-0 verify of exactly those bytes: `AggproofVerdict` 4264, `VerifyStoreAggImpl` 4558 and 4598 (after `Write` or a `held == agg` check), `ProduceBundleUpTo` 4922, and Startup 790. Index entries are not freed at runtime, so pointer identity equals block identity.
3. **The cache is invalidated when the bytes it vouches for change.** `CommitAggregate` erases the flag before writing (4643). `EraseProvablyBadAggregateAt` erases flag and bytes (4627). A peer write happens only when `!HasAggregate` (4582). The gate's flag hit also requires `Has()` (4252). A changed or removed file can therefore never inherit a flag.
4. **Key and ruleset.** `rules_version` is a header field and comes from A. The ring depth is fixed per process (`MakeFoldVerifier(RingDepth())`). `SetAggregateVerifier` clears the flag set (3982). The only production callers are `init.cpp:499/503`, before `Startup` (538). Within a process, the key is constant.
5. **Branch is never part of the cached verdict.** It is applied at read time: `CoverageForBranch` checks `OnSameBranch(cursor, block)` on each call (4116-4124), and the slow path walks `block->GetAncestor(h)` (4250). The verdict "A's aggregate is valid" holds on every branch. Whether it covers block B is recomputed per use.
6. **Off-lock interleavings.** In `VerifyStoreAggImpl`, inputs are derived under `cs_main` (4512-4532) and verification runs off-lock (4572). On re-entry, the code either writes the verified bytes or requires `held == agg` (4582-4597), and resolves the same `ancestor` hash to the same index entry. `ProduceBundleUpTo` (4900-4925) follows the same pattern. The only other writer of an id is the producer thread itself, and erasure happens only for provably bad bytes. No interleaving pairs a verdict with different bytes or inputs.
7. **Release verdicts (placement, chain id, anchor).** No positive release verdict is cached. Mempool admission caches only rejections. `BlockCommit` re-runs the release verifier through `BridgeState::ApplyBlock(bb, fee, height, m_release_verifier, ...)` with the block's real height and placement (block_commit.cpp:155-160). The aggregate verifies releases in-circuit.

Failure-mode cross-check: "memo keyed by an id that does not cover all inputs" — no, see 1-2. "Verdict reused after a key change" — not possible within a process (4). Across processes there is nothing to reuse, because the flag set starts empty. The one exception is the latch, covered under D. "Verdict reused across branches" — branch is evaluated per read (5).

Residual (not filed again): the store-presence readers (`CoverageHeight`, `ActiveAggregate`, `HeldAggregateForBlockHex`, `BranchCoverage`) use `Has()`/`Read()` with no verdict at all. They feed serving, pull/episode logic and `getaggproofstatus`, never the gate (I grepped every caller). Already filed as `aggregate-serving-selects-by-store-presence-not-verification`.

### B. Coverage same-branch predicate

Claim: block B at height N > AGG_LAG passes the gate only if a verified aggregate exists for some A with `height(A) ≥ N − AGG_LAG`, where A = B, A is an ancestor of B, or A is a descendant of B (`#aggproof-coverage-same-branch`). The check is re-run whenever B is considered for activation.

1. **One gate.** `PassesCoverageGate` (chainstate_manager.cpp:739-744) is called by `ConnectTip` (773, before `OnConnect`), `TryAddBlockIndexCandidate` (879) and `FindMostWorkCandidate` (1302). `coverage_gate_` is installed unconditionally in `Startup` (node_context.cpp:553-561) before any connect. The mint and submit paths (2098, 2344, 3000-3003) use the same `AggproofVerdict` and `AggCovered`, but only as an advisory pre-check. The chainstate gate still decides.
2. **Fast path.** `CoverageForBranch(B) ≥ N − AGG_LAG` takes the maximum over `m_agg_active` and `m_agg_acquiring`, each included only if `OnSameBranch(cursor, B)` (4081-4086: ancestor-at-height equality in one direction or the other). That is exactly the spec's "A = B, ancestor or descendant". Sharing only a common ancestor fails the test. Each cursor is set only from a verified or flagged index: `NoteAggregateAdopted` callers are at 4254/4256, 4266, 4559, 4599, 4923, Startup 791, `UpdateForReorg` 5115/5121 (acquiring, or flagged ancestor), and `CommitAggregate` 4648 (flagged ancestor).
3. **Slow path.** It walks `B->GetAncestor(h)` for h from N−1 down to N−AGG_LAG. Each step either requires flag ∧ `Has`, or reads and verifies the stored bytes under `cs_main`. Every candidate is an ancestor by construction.
4. **Re-evaluation.** Because the gate is evaluated on every `ConnectTip` and every `FindMostWorkCandidate` pass, a reorg re-gates each block it connects, using cursors that are branch-checked relative to that block. A stale cursor position mid-reorg (`UpdateForReorg` runs after activation) cannot widen coverage. Coverage-pending and stalled blocks are re-admitted through the gated door by `ReconsiderCoverage` and `ActivateBestChain` (395, 861-871).
5. **Store-presence coverage stays out of the gate.** `BranchCoverage`/`CoverageHeight` (store presence) are used only by `RefreshAggEpisode`, `getaggproofstatus`, `MineTo` logging and serving.

Gap: blocks in `m_coverage_latched` are not re-evaluated (see D). In-process this is sound, because coverage of B is a property of B's immutable ancestry plus a verdict that cannot be revoked within the process. Across a restart it is not re-established. Filed as Info.

"Active or candidate branch" ambiguity: the code does not require the covering aggregate to lie on the active or a candidate branch. It requires the aggregate to be on *B's* branch. That matches the normative consensus text (`#aggproof-coverage-same-branch`) and is the stronger, correct reading. The property wording should probably say "on the gated block's branch".

### C. Persisted aggregate re-verification

1. **Cursor.** `m_agg_active` is not persisted as a pointer. At startup, `Startup` (783-800) walks the active chain from the tip (up to `kServeWalkLimit`), `Read`s each stored aggregate, and adopts the first that passes `VerifyAggregateForAncestor`. The verifier is installed before `Startup` (init.cpp:499/503 vs 538), and the null verifier returns `VERIFIER_UNAVAILABLE` (−1 ≠ 0), so a missing verifier fails closed. This matches `#phs-persisted-cursor-reverify`. `m_agg_acquiring` and `m_agg_verified_ancestors` start empty.
2. **Stored aggregate as coverage.** The slow path reads and verifies, unless the bytes were flagged in this process (step A.3).
3. **Stored aggregate as fold input.** `NodeProducerEnv::Assemble` passes raw `store->Read(parent)` bytes as `prev_agg`, and the producer's `Cov()` counts `Has()`. This is the already-filed `producer-stores-and-folds-on-unverified-aggregates` (Info). I cite it and do not re-file. Not a false-acceptance path: the fold re-verifies its predecessor in-circuit, and the node verifies before counting coverage.
4. **Disk caches.** The production-FRI fold bake cache is anchored to the pinned VK sha256 and rejected otherwise (`fold_cache.rs:63-69`, 490-497). The dev-FRI cache is not anchored, but dev-FRI is refused on value-bearing networks (init.cpp:366).
5. **Restored coverage status.** `SeedCandidatesAfterRecovery` latches the whole recovered active chain with no re-verification. This is a "restored from disk" coverage fact that the cursor restore does re-verify and the latch does not. Filed together with D.

### D. No unverified fallback

1. **IBD.** `ConnectTip` receives `is_initial_download` but the gate ignores it. `AggproofVerdict` has no IBD branch. `AggproofHalted` uses IBD only for reporting. The code is stricter than `#phs-d2-ibd-exemption`, which permits enforcement only out of IBD.
2. **Ramp.** `N ≤ AGG_LAG` returns exempt (4226-4229). `AGG_LAG` is a `constexpr` 6 (consensus_constants.h:102), the same on every network and pinned to conformance. This matches `#phs-gate-and-ramp`. Above that, `floor_h ≥ 1`.
3. **Native fallback.** There is none. Any non-covered verdict (Pending, Invalid, TransientUnavailable, ConfigUnavailable) makes `AggCovered` false (`ClassifyAggCoverage` 4202-4215), so `ConnectTip` returns `ABORT_UNCOVERED` (withheld, not condemned).
4. **Configuration fallbacks.** On value-bearing networks the node refuses to start with `-aggproof=0` (init.cpp:355-362), with `-provefri≠0` (366), with a no-fold build (516-523), or with a mock verifier (`EnableMockVerifier` is regtest-only). `PassesCoverageGate` returns true when `!coverage_gate_`, but the gate is always installed in `Startup`.
5. **Candidate bypasses.** `AddTipCandidate` (ungated) only seeds the candidate set. Activation still passes `FindMostWorkCandidate`'s per-ancestor gate and `ConnectTip`'s gate.
6. **Latch.** `ConnectTip` latches after a passing gate, and the latch is never cleared on disconnect. In-process this is sound (B). `SeedCandidatesAfterRecovery` latches the recovered chain on the strength of an earlier process's gate. Those blocks reached the tip pointer only through `CommitConnect` after the gate (block_commit.cpp:262-266), and recovery never advances the pointer (`state_recovery.cpp`). So this is not a path for never-gated blocks. It is a path by which blocks reactivate after a disconnect with no coverage verifiable under the current key. **Gap → Info issue.**

Name the risk / confirm-or-refute test for each prior from the dispatch:
- "Verdict memo keys omit branch or placement": refuted. The memo key is the index entry. Branch is checked per read. To confirm statically: grep shows every `m_agg_verified_ancestors.insert` follows an rc-0 verify of the same bytes. A unit test that reorgs mid-`VerifyStoreAggImpl` (hook between the verify at 4572 and the re-lock) would confirm adoption is branch-correct.
- "Coverage cursor/latch omits branch": the cursor is branch-checked at read. The latch is keyed by block and omits verifier/session scope (filed).
- "Restart or IBD paths restore or assume coverage without re-running the verifier": the cursor is refuted (re-verified) and IBD is refuted (no exemption). The latch seed is confirmed (filed). Test: the restart-with-different-mock-verifier sequence in the issue's Reproduction section.

## Issues filed

- `coverage-latch-restored-at-restart-without-reverification` (Info): `audits/aggregate-soundness/issues/plausible/coverage-latch-restored-at-restart-without-reverification.md`

Known issues cited (not re-filed): `producer-stores-and-folds-on-unverified-aggregates` (C, fold input), `aggregate-serving-selects-by-store-presence-not-verification` (store-presence readers), `aggregate-acceptance-ignores-native-block-verdict` (acquiring cursor may point at a natively failed block; does not widen coverage of other branches), `release-admission-commits-snapshot-height-verdict-on-stale-tip` (release admission verdict timing).

Known and pending (operator), recorded once: the checked-in fold VKs, `docs/spec/verifier-profile.json` and derived fixtures predate the recursion-profile raise (23/59/62). The latch issue uses a key change only as an example.

## Unanchored findings

- None.

## Out-of-batch findings

- (node-liveness, not filed) `VerifyStoreAggImpl` returns `AGG_ALREADY_HELD` whenever a file exists for the ancestor and is not covering on its branch, but the held bytes are unflagged and fail re-verification (4519-4541, 4573-4577). The peer's possibly valid aggregate is discarded and the bad file is not erased. Coverage for that ancestor then waits until the gate's `erase_bad` walk reaches it. This is a stall, not an acceptance.
- (sibling l.162, not my label) `InvalidateBlock` and `ActivateBestChain`'s FAILED-tip rollback can leave `m_agg_active` at a descendant of the new tip that is off the active chain. `UpdateForReorg` only rewinds when `!OnSameBranch(m_agg_active, new_tip)`, and an off-chain descendant still satisfies that relation. This is harmless for the gate (branch-checked per block), but `AggPullTarget` and `getaggproofstatus` could report coverage from an abandoned block. It bears on "branch currency" (l.162).
- (sibling l.165) `SetAggregateVerifier` clears `m_agg_verified_ancestors` but not `m_agg_active`, `m_agg_acquiring` or `m_coverage_latched`. Not reachable after `Startup` in production. Mentioned in the filed issue.

## Items to add to enumeration lists (proposals only)

- **To `security-properties.md`**: under l.161 or l.165, `Session-scoped coverage latch — the per-block coverage latch is populated only by a live gate pass in the current process under the current verifier key, and is not seeded from persisted state`. Also suggest rewording l.159's "on the active or candidate branch" to "on the gated block's branch (self, ancestor or descendant)", which is what the consensus rule says.
- **To `failure-modes.md`**: `Positive per-block coverage memo re-seeded at restart from the recovered chain, outliving the verifier/key that established it`. Also `Verifier swap clears cached verdicts but not cursors/latches derived from them`.
- **To `code-locations.md`**: `node/src/chainstate/state_recovery.cpp:RecoverCoinState` (establishes that the tip pointer only moves through gated `CommitConnect`, the premise of the latch seed) and `node/src/chainstate/chain_persistence_graft.cpp:133` (`SetActiveTip` from the tip pointer at recovery).
- **To `spec-statements.md`**: `PROOF-HANDLING-SPEC.md` R7a/R11 and the R9 sentence "Gate outcomes MUST NOT be memoized per block" as its own item, plus CSM §1b's `m_coverage_latched` row, as a pair to reconcile.

## Missing from targets

- None needed for this batch.

## Ambiguities / uncertainties

- PHS R9 ("Gate outcomes MUST NOT be memoized per block") vs CSM §1b (latch seeded at restart). The user should decide which governs. The filed issue is Info because every seeded block passed some earlier enforcing gate.
- B's wording "active or candidate branch" is weaker or different from the consensus rule. I argued the consensus rule (same branch as the gated block).
- No dynamic confirmation was possible (no toolchain). Each step above names the static evidence, and the issue names a regtest mock-verifier test.
