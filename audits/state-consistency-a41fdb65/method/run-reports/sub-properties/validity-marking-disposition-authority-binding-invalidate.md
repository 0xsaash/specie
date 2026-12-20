# Sub-property Audit Run: disposition polarity, single verdict authority, body binding, invalidate/reconsider

**Batch**: `security-properties.md#block-index-validity-flags-and-invalidity-marking` — children A-D (the parent was already audited)

**Items audited** (aviation-style readback):
- A (Disposition polarity — outcomes are classified as block-invalid, local-fault or not-yet-available, and only block-invalid outcomes mark a block failed; local state, missing bodies, wrong ancestor reads and uncovered status never do): the argument closes for connect, selection, receipt-body binding, coverage and missing bodies. Two gaps remain. The receipt path condemns on unauthenticated ancestor reads (existing issue `receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies`, cited, not re-filed). The weak-subjectivity gate maps an uncomputable root to INVALID (filed, Info: `weak-subjectivity-gate-maps-uncomputable-root-to-invalid`). The process-lifetime deep-check memo is an existing issue (cited).
- B (Single verdict authority — the condemn-versus-retain decision is made by one authority per verdict, with a deep check that disambiguates block-intrinsic invalidity from local or stale-state causes): the deep-check part closes for connect: a coin-state check (memoized; existing issue) plus a per-condemnation bridge-root check, both anchored to the parent header's committed roots. The single-authority part does not close. The parent-relative-root verdict has three deciders with different polarities (receipt condemns, selection drops, connect parks), so a genuinely invalid block's FAILED flag depends on arrival order. Filed, Info: `parent-relative-root-failure-condemned-at-receipt-but-only-dropped-out-of-order`.
- C (Body binding before condemnation — a body is condemned or used for state only after it is bound to the header (payload root), so an unbound or wrong body cannot mark a header invalid or feed state): the argument closes for the block's own body on every condemn and state path (receipt, pending, reconstruct, mint). The `payloadRoot` leaf projection leaves no malleable bytes that structural checks consume. Ancestor bodies are bound at selection and indirectly at connect (via header-root equality). The gap is receipt-time ancestor reads, which is the existing issue (cited).
- D (Invalidate and reconsider — operator invalidation and reconsideration update flags, candidates and the active tip together, and a reconsidered block re-enters with state derived freshly from its parent; internal node): D's own claim closes at runtime. Both RPC wrappers hold `cs_main` across the mark, disconnect and candidate update and the following `ActivateBestChain`. A reconsidered block reconnects only through `OnConnect`, which re-derives effects and checks the live root against the parent. How the children compose is recorded below. The open gaps sit in the children and are covered by existing issues (`reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it`, `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`, `shim-best-header-stale-after-invalidate-reconsider`).

**Items deferred**: none. D's three children (operator marks durable/restart-reproducible, reconsider scope exact, operator marks bounded by the floor) were not audited on their own terms. They were not in the batch; see Notes.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Uncomputable-input polarity at every condemning gate`. A gate that condemns on a computed mismatch must treat "could not compute" as a local fault. Outcome: the weak-subjectivity gate violates this (Info, filed). The admission verdict (DEFER), `RequiredBaseFee` (io_err) and the receipt/connect io paths conform.
- Inside B: `Order-independence of condemnation`. Whether a block is condemned must not depend on whether its parent's body arrived before its own. Outcome: gap (Info, filed).
- Inside C: `payloadRoot leaf projection is injective over what validation consumes`. Every byte a structural, signature or effects check reads is inside a `payloadRoot` leaf, or is fixed by the leaf list. Outcome: holds. The tx count is implied by the leaf count. A tx leaf cannot alias a release leaf: the minimum tx wire size (with `WIRE_SIG_LEN`) is far above the fixed 188-byte release leaf. Batch witnesses are bound by digest. The coinbase leaf is always present (`n_cb >= 1`).
- Inside D: `Operator events are atomic under cs_main up to re-activation`. Outcome: holds for the RPC wrappers. The regtest-only `NodeContext::DisconnectTip` calls `InvalidateBlock` without `ActivateBestChain` (regtest-gated; noted only).

**Context loaded**:
- Docs: AUDIT-PROCESS (skimmed), AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; `security-properties.md` (property paragraph and the validity-flags subtree); the prior run `durable-ordering-recovery-storage-faults-validity-flags.md`; the headers of existing issues on receipt-time condemnation, deep-check memo, reconsider sibling subtree, unconnected-side-branch invalidation, unwired verifiers and the stale shim best header.
- failure-modes.md: lines 7, 9 (ancestor binding, body malleability), 137-140 (fault↔verdict), 150-170 (condemnation causes, single authority, memo, invalidate/reconsider), 173, 175, 180, 283.
- spec-statements.md: `#csm-polarity-three-classes`, `#csm-disambiguation-deep-check`, `#csm-deep-check-memo-stale-window`, `#csm-sink-single-authority`, `#csm-reconstruct-failure-park`, `#csm-content-hash-not-header-binding`, `#csm-no-condemn-unbound-body`, `#csm-known-limitation-receipt-condemn`, `#csm-uncovered-withheld`, `#csm-receive-body-bookkeeping`, `#csm-invalidate-disposition`, `#csm-reconsider-disposition`, `#csm-admission-verdict-definitions`, `#bbwf-payloadroot-binding`, `#bir-rc-*`, `#ph-r9-retain-not-invalidate`, `#fp-never-condemn`.
- Specs read directly: CSM-STATE-MACHINE.md §§1-8 (full); BLOCK-BODY-WIRE-FORMAT.md (full).
- Code read:
  - `chainstate/chainstate_manager.cpp`: Idx helpers, AcceptBlockHeader, ActivateBestChain, ConnectFromFork, pre-index reject cache, MarkHeaderFailedOnStructuralReject, InvalidBlockFound, ConnectTip, DisconnectTip, TryAddBlockIndexCandidate, ReceivedBlockTransactions, InvalidateBlock, ReconsiderBlock, AdmissionVerdictFor, FindMostWorkCandidate, PruneCandidates.
  - `chainstate/coin_state_commit_sink_graft.cpp` (full).
  - `chainstate/block_commit.cpp` (full) and `block_prescreen.hpp`.
  - `chainstate/bridge_state.cpp`: ApplyBlock release-verify mapping, Persist/LoadBound/Decode, HasCompleteRegWords.
  - `chainstate/chain_persistence_graft.cpp` (rebuild and ReloadFailedBlocks).
  - `chainstate/vendor/vendored_chainstate.cpp` (compiled, no production caller).
  - `node/node_context.cpp`: RequiredBaseFee, the checkpoint-gate install, FrontierRootOfAncestry, ConnectAssembledBlock, InvalidateBlock/ReconsiderBlock/DisconnectTip wrappers, SubmitBlock, GetBlockBody, ComputeRingTransition, DeriveV9Transition, DeriveCheckedEffects, VerifyBlockRootsForAdmission, VerifyPendingPayload, ReconstructConnectPayload, BridgeMatchesCommittedRoot.
  - `ledger/payload_root.cpp`; `tx/transaction.cpp::RegParamsChainId`; `node/history_service.hpp::RootAtCount`.
  - `p2p/shim/validation_shim.cpp` (ProcessNewBlockHeaders, ProcessNewBlock, Chainstate::ActivateBestChain, IsBlockMutated); `rpc/node_rpc.cpp` invalidateblock/reconsiderblock.

## Argument summary

### A. Disposition polarity

**Claim (strongest reading).** Against any peer, miner or environment fault, `BLOCK_FAILED_VALID` is set on a block only when the block is invalid to every node. Local storage, engine or configuration faults, missing bodies, wrong ancestor objects, stale memo/cache state, coverage gaps and wall-clock time never set it.

**Step 1: enumerate every writer of `BLOCK_FAILED_VALID`.** A grep over `node/src` (excluding leveldb) finds:
- `IdxMarkFailed`, reached from `InvalidBlockFound` (line 583) and `InvalidateBlock` (lines 1088, 1120);
- the descendant loop in `InvalidBlockFound` (line 590);
- restart re-derivation (`chain_persistence_graft.cpp:115`) and verbatim reload (`:108`, `:168`);
- `TestPersistFailedNoDisconnect` (no production caller; test hook).

The shell (`p2p/`, `bitcoin_shell/*.cpp`) never writes `nStatus`. `vendored_chainstate.cpp` only reads it and has no production caller. `InvalidBlockFound` is reached only from `ConnectFromFork` on `ConnectStatus::INVALID` and from `MarkHeaderFailedOnStructuralReject`. The only callers of `MarkHeaderFailedOnStructuralReject` are the five sites in `SubmitBlock`. So the condemning entry points are:
- (i) connect `INVALID`;
- (ii) receipt-time `SubmitBlock`;
- (iii) operator `InvalidateBlock` (D);
- (iv) restart re-derivation from persisted marks (children of D / the lattice).

**Step 2: connect `INVALID` sources** (`ConnectTip` lines 746-825).
- (a) `PassesCoverageGate` false → `ABORT_UNCOVERED` (withheld; never `INVALID`).
- (b) Body-less → `FATAL`.
- (c) Weak-subjectivity gate false → `INVALID`. A computed mismatch against shipped `r0` over header-ancestry-derived roots is intrinsic. **Gap:** `nullopt` also yields false (filed, Info).
- (d) Sink `REJECT_INVALID`. `OnConnect` maps each `CommitResult` exhaustively:
  - `STRUCTURE/SIGNATURE/EXPIRED_FAIL` → `REJECT_INVALID` directly. Each is a function of the bound body, the header height, and effects already checked against `executionRoot`/`ringRoot` (see C). `PrescreenBody` expiry is by height only, with no wall clock.
  - `BRIDGE_MISMATCH` → `REJECT_INVALID` only after `OurBridgeProvenSoundBeforeCondemn(pprev)`. That check is not memoized, runs after the bridge unwind guard has reverted to the parent, and compares the live bridge root to the parent header's `bridgeRoot`.
  - `VALUE_FAIL` → only after both the coin-state check and the bridge check.
  - `STATE_MISMATCH` and `COINSTATE_REJECTED` → only after the coin-state check.
  - Every local class (`COINSTATE_ERR`, `STATE_MISMATCH_POISONED`, `DB_*`, `BODY_WRITE_FAIL`, `JOURNAL_MISSING`, `RELEASE_VERIFY_UNAVAILABLE`) → `ENGINE_POISONED` → `FATAL`.
  - The oracle error (`LedgerIsLive` -2) → `COINSTATE_ERR` (`ClassifyValueGateResult`, `ledger_rc < 0`).
  - Bridge `LocalStateMissing`/`VerifierUnavailable`/`Internal` → `RELEASE_VERIFY_UNAVAILABLE` → halt.

  Before any of this, `OnConnect` requires the live coin-state root to equal `index.pprev->stateRoot`; otherwise `ENGINE_POISONED`. That anchors the deep check to the parent's committed root.

  Release verification: `rc > 0` → `BadReleaseProof` → `VALUE_FAIL`. Its local inputs are `RegWordsFor(cid)` (`vk_commit`, `burn_contract`) and `AnchorFor(cid)`. Registration words are not in the bridge root. However, `Decode` refuses any reg-words entry whose `RegParamsChainId(p) != key`, and the chain id is a hash over all reg-word fields and is a registry leaf. So corrupted reg-words cannot be loaded, and a wrong `vk_commit` cannot make a valid release look invalid. This step holds. The remaining dependency is verifier correctness, which is proof soundness and out of scope; the known fold VK/profile mismatch (23/59/62) applies here and is recorded once, not pursued.
- (e) `BODY_MISMATCH` (own `payloadRoot` miss, parent-relative root miss, or `Unavailable` body) → park in `m_reconstruct_failed`, never condemn. `BridgeOpDigestFromBody` failure → `BODY_MISMATCH` (park).

**Step 3: receipt sources** (`SubmitBlock` lines 2783-3007).
- Header-only failures (context-free header, `nBits`, MTP) return `INVALID` without marking.
- Future time → `TIME_FUTURE`; no mark, no wall-clock verdict.
- `payloadRoot` mismatch → `INVALID` without marking (line 2855).
- Condemnation is reached only after the own-body binding (C).
- Bound-body structural checks (ceiling, ordering, release height, capacity with zero matured, signatures by height) are intrinsic.
- `baseFee`: `RequiredBaseFee` re-binds the parent body to its `payloadRoot`. A miss → `io_err` → `SYSTEM_ERROR`, not a condemn.
- `DeriveV9Transition`: ancestor reads through `GetBlockBody` → `ReadBody` are content-hash only. **Gap** (existing Low issue, cited, not re-filed; also a spec "known limitation").

**Step 4: not-yet-available.**
- Coverage: `ABORT_UNCOVERED` → `m_coverage_pending`/`m_coverage_stalled`. `FindMostWorkCandidate` removes uncovered candidates and records them pending; `ReconsiderCoverage` re-admits them.
- Missing bodies: the door refuses; the selection walk re-parks; the admission verdict gives `DEFER`; receipt gives `SYSTEM_ERROR`.
- No fold-producer or aggregate path reaches any condemning entry point.

**Step 5: stale local state.**
- The coin-state check is memoized for the process; reset only by `RecoverCoinState`. Existing Low issue, cited.
- The bridge check is per condemnation.
- Pending effects are never trusted; they are re-derived by `VerifyPendingPayload`.

**Conclusion:** closes, except the existing receipt-ancestor and memo issues and the new Info gate issue.

### B. Single verdict authority

**Claim.** For each block-level verdict, one decision site maps evidence to condemn or retain. Where the evidence is ambiguous, a deep check anchored to an authoritative value decides.

1. **Connect condemn-versus-poison.** One switch in `OnConnect` decides; `BlockCommit::Connect` only reports evidence. `ConnectTip` adds exactly the three side rows §4 lists (gate, body-less, `BODY_MISMATCH` park) and consults no fatal latch for disposition. Holds.
2. **Deep check anchoring.**
   - Coin-state check: `CheckConsistency(true)` on the engine, plus the per-connect `Root() == pprev->stateRoot` check. Together these prove the engine is the parent's committed state, not merely self-consistent.
   - Bridge check: `BridgeMatchesCommittedRoot(pprev)` against `pprev->bridgeRoot`. It reads the parent body without binding, but a wrong parent body can only make the check fail, which halts (fail closed); it cannot make it pass.
   - Gap: the coin-state memo (existing issue).
3. **Admission verdict.** One classifier (`VerifyBlockRootsForAdmission`); the memoizer, forwarder and default only pass the result through (§8). Holds.
4. **Parent-relative-root condemn-versus-retain.** Three deciders:
   - `SubmitBlock`: condemns, only when the parent is counted at receipt;
   - the admission verdict: `LIE` → drop;
   - `DeriveCheckedEffects`: park.

   A genuinely lying block delivered body-first is never condemned. Delivered parent-first, it is condemned durably. **Gap → filed (Info):** `parent-relative-root-failure-condemned-at-receipt-but-only-dropped-out-of-order`. The spec itself encodes both polarities (§1c "still only dropped" vs §4a "rejects a mismatch as block-invalid"), against its own §8.
5. **Gate verdict.** Decided in `ConnectTip`, and separately at startup with a different `nullopt` polarity (A gap).

### C. Body binding before condemnation

**Claim.** No body is used to condemn a header or to produce committed state unless it is first shown to be the body committed by that header's `payloadRoot`. Ancestor bodies that feed the derivation are either re-bound or their influence is checked against a header-committed root.

1. **Receipt.** `ComputePayloadRoot(bb) == h.payloadRoot` (line 2854) precedes every condemning site and the body write. Rows get `BLOCK_HAVE_DATA` only after it. Holds.
2. **Connect, own body.**
   - `GetPayload` takes the pending body through `VerifyPendingPayload` → `DeriveCheckedEffects` (own `payloadRoot` first), or the durable body through `ReconstructConnectPayload` → `DeriveCheckedEffects`.
   - `OnConnect` refuses anything but `Ok`. `BlockCommit::Connect` then consumes only that body and the effects derived from it.
   - The row's prewritten position points at the receipt-written body, which was bound at receipt.

   Holds.
3. **Connect, ancestors.** `DeriveCheckedEffects` does not re-bind ancestors. The derived `ringRoot`/`executionRoot`/`baseFee` are compared to header-committed values, and the parent body is re-bound inside `RequiredBaseFee`. A wrong ancestor can therefore only produce a mismatch (park) or `io_err` (halt). It cannot feed state (matured outputs are bound through `executionRoot`) and cannot condemn. Before connect, every non-active block on the path has passed the admission verdict, which re-binds each maturity-window ancestor (`VerifyBlockRootsForAdmission` lines 3896-3917); all `ActivateBestChain` callers pass `nullptr`. Holds.
4. **Mint.** `ConnectAssembledBlock` derives roots from unbound ancestor reads, but the self-mined block still passes the selection-time admission verdict, which re-binds ancestors (`TORN` → not selected). Holds.
5. **Binding strength.** Validation reads only the coinbase leaf, the matured leaf, tx leaves (re-serialized from the decoded tx) and release leaves (statement plus batch-witness digest). Counts and length prefixes are implied by the leaf list. Tx and release leaves cannot alias (size argument above). Holds.
6. **Gap:** receipt-time ancestor reads (existing issue, cited).

### D. Invalidate and reconsider (internal node)

**D's own claim.** After an operator event returns, flags, the candidate set, best header and active tip are mutually consistent and equal to a fresh activation over the new flags. A reconsidered block that reconnects does so from state derived from its parent at that moment.

1. **Atomic envelope.** `NodeContext::InvalidateBlock` and `NodeContext::ReconsiderBlock` take `LOCK(::cs_main)` and call the manager operation and then `ActivateBestChain` under one hold (`node_context.cpp:2423-2452`). No reader sees the post-mark/pre-activation state.
2. **Invalidate.**
   - Floor and genesis are refused before any mutation.
   - Fork candidates are gathered before the mark.
   - The target is marked in RAM and persisted (`MarkFailedAtomic`); a failure latches fatal before any tip move.
   - The disconnect loop removes each disconnected tip and adds its parent (bypass door). Disconnect failure → `EmitFatalError`.
   - The target is removed from candidates; descendants are marked in RAM and removed.
   - Fork candidates are re-added through the door, which rejects failed blocks (`IdxValidTree`) and blocks below the tip's work.
   - Then `RecalculateBestHeader`, and `ActivateBestChain` with the old-tip override.

   Flags, candidates and tip move together. Holds.
3. **Reconsider.**
   - The failed subtree and failed ancestors are cleared per block. Each persists its row first, then removes its mark; a failure latches fatal. Each block goes through the door.
   - `m_reconstruct_failed` is erased for the subtree and ancestry, and those blocks are re-admitted.
   - The pre-index reject for the target hash is forgotten.
   - `RecalculateBestHeader`, then `ActivateBestChain`.
   - Residual: sibling subtrees under a reconsidered ancestor stay FAILED in RAM only (existing Low issue).
4. **Fresh re-entry.**
   - A reconsidered block is connected only via `ConnectTip` → `OnConnect`. That requires the live root to equal `pprev->stateRoot`, re-derives effects (pending effects are never trusted), and takes the bridge snapshot afresh (`SnapshotFor` overwrites an existing entry for the same hash).
   - `BlockCommit::Connect` re-runs every gate.
   - Retained memos are sound or already filed:
     - `m_admission_matched` holds only MATCH, which is a function of header-bound bodies.
     - `m_coverage_latched` is retained by design (see Notes).
     - `m_state_self_checked` is the existing issue.
   - Holds.
5. **Composition with the children** (not audited here):
   - Restart reproducibility rests on `MarkFailedAtomic`, row-then-mark on reconsider, re-derivation of descendants in `RebuildBlockTreeFromSubstrate`, and the startup FAILED-tip rollback in `ActivateBestChain`. Known gaps: a row-less parent (existing Medium issue) and sibling subtrees (existing Low issue).
   - Reconsider scope follows the upstream lineage semantics. It misses sibling subtrees and the shell-side caches.
   - Floor bounds: `InvalidateBlock` refuses at or below the floor and genesis. `ReconsiderBlock` has no floor check; the prior run left this unpursued.

   D holds iff those children hold. The children carry the known gaps.

**Issues filed**:
- `/workspace/audits/state-consistency/issues/plausible/parent-relative-root-failure-condemned-at-receipt-but-only-dropped-out-of-order.md` (Info; B)
- `/workspace/audits/state-consistency/issues/plausible/weak-subjectivity-gate-maps-uncomputable-root-to-invalid.md` (Info; A)

Existing issues cited (not re-filed): `receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies` (A, C), `coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn` (A, B), `commit-sink-unwired-admission-and-bridge-root-verifiers-default-permissive` (B), `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it`, `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`, `shim-best-header-stale-after-invalidate-reconsider` (D).

**Unanchored findings**: none.

**Out-of-batch / out-of-scope observations**:
- `m_coverage_latched` is never erased on disconnect or invalidation. A block that connected once, was disconnected or invalidated, then reconsidered (or re-selected) passes the coverage gate in-session without live coverage. After a restart, only the active chain is re-latched (`SeedCandidatesAfterRecovery`). In-session and post-restart selection can therefore differ for such a branch. This belongs to the coverage batch ("Coverage gate consistency"); it may be intended per invariant 2's "latched at connect". Not filed. Test: connect B covered, invalidate B, drop coverage, reconsider B; compare selection with and without a restart in between.
- `chainstate/vendor/vendored_chainstate.cpp` (an upstream `FindMostWorkChain`/`TryAddBlockIndexCandidate`) is compiled into `specie_chainstate` but has no production caller. It is a dormant second connectability authority (cf. §8). Not filed.
- The regtest-only `NodeContext::DisconnectTip` calls `InvalidateBlock` without `ActivateBestChain`. It is regtest-gated, so not filed.
- `IsBlockMutated` in the shim always returns false. Binding is enforced in `SubmitBlock` (returns `INVALID` without marking), so this is fine for A/C. Shell-side reject caches and peer handling belong to "Verdict polarity preserved across the shim" (not in this batch).
- The known fold verifying-key/profile mismatch (recursion profile 23/59/62) bears on release verification `rc > 0` → `VALUE_FAIL` → condemn. Recorded once, not pursued.

**Notes** (related, unlabeled):
- D's children (operator marks durable/restart-reproducible, reconsider scope exact, operator marks bounded by the floor) need their own labeled dispatches. The `ReconsiderBlock` floor check is absent in code; whether that matters is that child's question.
- "Verdict polarity preserved across the shim" is adjacent. The Specie side never lets the shim mark, but the shell's own caches were not reviewed.

**Items to add to enumeration lists** (proposed only; not applied):
- **To `security-properties.md`**, under "Block index validity flags and invalidity marking":
  - "Condemnation independent of arrival order — whether a block is marked failed does not depend on whether its parent's body arrived before its own body."
  - Under Disposition polarity: "Uncomputable inputs are local faults at every condemning gate — a gate that condemns on a mismatch treats an uncomputable value as local-fault."
- **To `failure-modes.md`**:
  - "Order-gated condemnation: a condemning check runs only when an availability precondition holds at receipt (parent counted), so the same intrinsic failure is condemned on one node and merely dropped on another."
  - "Boolean gate collapses 'mismatch' and 'cannot compute' into one false that a caller maps to block-invalid."
  - "Dormant duplicate authority: a vendored copy of a selection or admission routine compiled into production but unused, available to drift from the live one."
- **To `code-locations.md`**:
  - `node/src/node/node_context.cpp` checkpoint-gate lambda (lines 760-766);
  - `node/src/chainstate/block_prescreen.hpp::PrescreenBody`;
  - `node/src/chainstate/vendor/vendored_chainstate.cpp` (compiled, unused);
  - `node/src/tx/transaction.cpp::RegParamsChainId` (authenticates reg-words on decode);
  - `node/src/node/history_service.hpp::RootAtCount`.
- **To `spec-statements.md`**:
  - CSM-STATE-MACHINE.md §8: "Each disposition verdict — connectability, coverage, prover result, condemn-versus-park — MUST have a single authority" (if not already extracted as its own entry);
  - §1c: "LIE = `payloadRoot` matches and every consumed ancestor body authenticates, yet a PoW-committed root misses (a lying header, still only dropped)";
  - §4 weak-subjectivity row: "`ConnectTip` MUST return `INVALID` (block-invalid)" for `root_at(H0) != R0`.

**Missing from targets**: none.

**Ambiguities / uncertainties**:
- For the order-dependence issue, the spec sanctions both polarities (§1c and §4a). Severity is Info because no coin, bridge or history state diverges, only off-chain flags and the best header. A reviewer may read the property's "block index and its validity flags" clause as requiring flags for off-chain blocks to be order-independent; that would argue for Low.
- I assumed `CheckConsistency(true)` covers the off-root auxiliary maps (free/hole sets), so `COINSTATE_REJECTED` on corrupt auxiliary state halts rather than condemns. This rests on the ticked "Off-root state exactness" item; I did not re-read the engine's `check(deep)`.
- No build or test was run (no toolchain in the container). Each filed issue names the unit test that would confirm it.
