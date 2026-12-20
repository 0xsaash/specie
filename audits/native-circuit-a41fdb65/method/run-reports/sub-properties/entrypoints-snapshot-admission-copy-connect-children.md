# Sub-property Audit Run: Native entry points apply one rule set — children A–D

**Batch**: `security-properties.md` "Native entry points apply one rule set", children on lines 176–179.

**Items audited**:
- A (Single-snapshot verdicts): argument closes.
  - Every native verdict input is read by block hash or through `index.pprev`. That covers ancestor bodies, the parent index fields and `RequiredBaseFee(pprev)`.
  - The live coin state is checked against `pprev->stateRoot` before apply (`OnConnect`). A live bridge that has drifted is caught by the post-root equality check plus `OurBridgeProvenSoundBeforeCondemn`.
  - The witness bundle is gathered by an anchor hash, and the trailing replica is root-checked against the parent's `stateRoot` (`AssembleWitnessBundle` returns `BundleStale`). The bridge witness is root-checked against the parent's `bridgeRoot`.
- B (Admission verdict is computed, not defaulted): argument closes.
  - `SetAdmissionVerifier` is wired unconditionally in `NodeContext::Startup`.
  - `VerifyBlockRootsForAdmission` re-derives `ringRoot`, `executionRoot` and `baseFee` from the block's own header fields with the same `DeriveV9Transition` + `RequiredBaseFee` that connect uses.
  - MATCH is only a filter, because connect re-derives everything. The default-MATCH layers are unreachable with a sink, and `ConnectTip` asserts that a sink exists.
- C (Validated copy is the consumed copy): argument closes.
  - Connect parses, verifies signatures, gates value and bridge rules, and builds ops from one `body` byte vector.
  - The effects come from `DeriveCheckedEffects` over a parse of those same bytes, whether the source is pending or reconstruct. Caller-supplied effects are discarded.
  - `bridgeOpDigest` comes from the same bytes.
  - Every witness and public-input source is re-derived per hash from `payloadRoot`-checked stored bodies.
- D (Consensus rules live at block connect): argument closes for every rule except `rule:bodysize`. That rule is checked only in the `SubmitBlock` entry gate, and on the relayed encoding. Filed at Info as `rule-bodysize-enforced-only-at-submit-gate-not-at-connect` (masked today).

**Items deferred**: none.

**Items skipped with reason**: none. All four labels fit the batch: they share the submit, connect, reconstruct, admission and producer-assemble code path.

**Sub-leaves identified**:
- Inside A: `Producer witness gather pins one block identity and one parent state`. Every Assemble input is read by the anchor hash. The trailing coin-state replica and the bridge scratch state are each tied by root equality to the parent's header-committed `stateRoot` and `bridgeRoot`. Outcome: closes (`node_producer_env.hpp:Assemble`, `witness_emitter.cpp:385`, `node_context.cpp:BridgeReplayMatchesParentCommit`).
- Inside A: `Connect-time live bridge state is the parent's bridge state`. There is no pre-apply check. Instead, (i) acceptance requires `BridgeRoot(post) == index.bridgeRoot`, and (ii) every bridge-state-dependent reject (`VALUE_FAIL`, `BRIDGE_MISMATCH`) first proves `m_bridge` (after `RevertTo`) equals `pprev->bridgeRoot`, or else halts. Outcome: closes. Acceptance on a drifted bridge needs a root collision.
- Inside B: `Admission MATCH memo is sound`. The memo is keyed by `CBlockIndex*`, which is never freed (no erase of block index entries in `chainstate/`). The verdict depends only on hash-bound data: the block body via `payloadRoot`, ancestor bodies via their `payloadRoot` and fixed `pprev`, and constant parameters (`nCoinbaseMaturity`, `BaseFeeTarget`). Outcome: closes.
- Inside D: `Mempool and release-mempool admission checks all have connect counterparts`. Outcome: closes. See D.3.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (head), SECURITY-ISSUE-TEMPLATE; `security-properties.md` (property paragraph and the entry-points subtree); `context/specie/TARGET.md`; `missing.md`. Prior run `arith-reject-entrypoints-mirror-parents.md` §C, read as research only.
- failure-modes.md: lines 3–16 (enforcement-channel gap, mempool-only rule, one-copy check), 22–23 (TOCTOU), 93 (fold re-parse), 297–299 (witness bundle on the wrong snapshot), 373–383 (native entry points, admission cache, default-accept chain).
- spec-statements.md: `#rule-bodysize`, `#bodygrammar-exact-parse`, `#foldprod-pinned-snapshot`, `#foldprod-sequential-bridge`, `#foldprod-native-fold-same-transition`, `#csm-admission-roots-verdict`, `#csm-admission-lie-dropped-not-condemned`, `#csm-admission-default-match`, `#csm-derivecheckedeffects-order`, `#csm-one-authority-per-verdict`, `#csm-commit-c3-rooteq`, the release-verification statement at line 1127, and `#companion-futuretime-bodysize`.
- Code, all read directly:
  - `node/src/node/node_context.cpp`: `Startup` 416–800, `PruneUnappliableBridgeTxs`/`ApplyAutoTemplatePolicy` 254–397, `RequiredBaseFee` 153–195, `ConnectAssembledBlock` 2015–2125, `GenerateBlock` connect tail 2320–2400, `SubmitBlock` 2783–3006, `IndexConfirmedBlock` 3037–3119, `GetBlockBody`/`ComputeRingTransition`/`DeriveV9Transition` 3153–3316, `GetConfirmed*ByHash` and the ring/bridge witness 3318–3776, `BlockWireByHash` 3818–3836, `DeriveCheckedEffects`/`VerifyBlockRootsForAdmission`/`VerifyPendingPayload`/`ReconstructConnectPayload` 3843–3976, `UpdateForReorg` tail 5110–5150.
  - `chainstate/coin_state_commit_sink_graft.{hpp,cpp}`, all of them.
  - `chainstate/block_commit.cpp`, all of it.
  - `chainstate/block_prescreen.hpp`.
  - `chainstate/chainstate_manager.cpp`: `AcceptBlockHeader`, `AdmissionVerdictFor`, `FindMostWorkCandidate`, and the header wrappers.
  - `chainstate/state_commit_sink.hpp`; `chainstate/validation.cpp` (`CheckBlockHeaderFields`); `chainstate/consensus_graft.cpp` (`ContextualCheckBlockHeader`); `chainstate/bridge_state.cpp` (`ApplyBlock`, projection); `chainstate/block_transition.cpp` (`BuildBlockOps`, `SerializeEffects`, `BuildPlacedBlock`); `chainstate/body_store.cpp` (`ReadBody`).
  - `node/node_producer_env.hpp`, `node/producer_trailing.hpp` (`CatchUpTo`), `node/node_durable_blocks.hpp`, `node/producer_body.hpp`.
  - `consensus/fold/witness_emitter.cpp` (`AssembleWitnessBundle`); `consensus/fold/producer_driver.cpp` (empty `prev_agg` guard).
  - `mempool/mempool.cpp` (`Accept`), `mempool/release_admission.cpp` (`RunPhaseA`/`RunPhaseB`).
  - `p2p/shim/validation_shim.cpp` (`ProcessNewBlockHeaders`/`ProcessNewBlock`), `node/peer_stack.cpp` (block submitter); `node/consensus/ledger.hpp` (`validate_inner`, `validate`, `validate_bridge_lock`/`register`); `ledger/ledger_abi.cpp` (`specie_ledger_check_block_view` head); `prover/fold/specie-fold/src/screen.rs` (`accept_batch_release_inner` cfg and chain-id binding).

## Argument summary

### A — Single-snapshot verdicts
Claim (strongest reading): for block B with parent P, the following are all functions of `(B's bytes, P's committed header fields, the authenticated ancestry of P)`, read in a way no concurrent tip move or reorg can change:
- the connect verdict and post-state,
- the admission verdict,
- the `SubmitBlock` structural verdict,
- every input of the witness bundle and `prev_agg`.

The circuit proves against the same data, namely `prev_agg`'s post-roots, which equal P's header roots (step link, argued elsewhere). Adversary: block producer or peer choosing arrival order and timing to race a reorg.

1. **Height and parent.** `SubmitBlock` reads `height = parent->nHeight+1` under the first `cs_main` lock and re-looks-up `parent` by `h.hashPrevBlock` under the second. Index entries are immutable per hash, so the value is the same. Connect, reconstruct and admission use `index.pprev` and `index.nHeight`. `AcceptBlockHeader` sets these from the same `hashPrevBlock`.
2. **Ancestor data.** `ComputeRingTransition` and `RequiredBaseFee` read bodies by ancestor hash (`GetBlockBody(hash)`: the in-memory `m_blockindex` map keyed by hash, then disk at the index position, then pending by hash). `RequiredBaseFee` re-checks the parent `payloadRoot` (`node_context.cpp:178-183`). Admission re-checks every maturity-window ancestor `payloadRoot` (`3895-3916`). Nothing reads the live tip. The work done off-lock in `SubmitBlock` (parse, `payloadRoot`, signatures at `height`) depends only on block bytes and height.
3. **Coin-state pre-state at connect.** `OnConnect` requires `m_state.Root() == pprev->stateRoot` before `Connect` (`coin_state_commit_sink_graft.cpp:254-275`). Otherwise it returns `ENGINE_POISONED` (halt) and never gives a verdict. `ApplyPlaced` and `RootEq(computed, index.stateRoot)` then run on that state under `cs_main`.
4. **Bridge pre-state at connect.** There is no pre-apply equality check, but the argument still closes:
   - Acceptance requires `m_bridge->BridgeRoot(bd) == index.bridgeRoot` (`block_commit.cpp:203-207`).
   - Every reject that depends on bridge state routes through `OurBridgeProvenSoundBeforeCondemn`. That covers `VALUE_FAIL` (the ledger gate uses `m_bridge->Registry()`, and the release path uses `BadReleaseProof`/`NotRegistered`) and `BRIDGE_MISMATCH`. It runs `m_verify_bridge_root(*pprev)` after `BridgeUnwindGuard` has reverted `m_bridge`. On a mismatch it halts instead of condemning.
   - So a drifted bridge state can only cause a halt, never a verdict. Release verification reads `RegWordsFor`/`AnchorFor` from the running state after this block's registrations, which matches the sequential semantics (`#foldprod-native-fold-same-transition`).
5. **Witness bundle (`NodeProducerEnv::Assemble`).**
   - `CatchUpTo(H-1)` runs before the anchor hash is captured, so a reorg in that window is possible. That is tolerated: `AssembleWitnessBundle` returns `BundleStale` unless `trailing.Root() == parent_root`, where `parent_root = stateRoot` of `ParentHashOf(anchor)` (`witness_emitter.cpp:385-386`). This satisfies `#foldprod-pinned-snapshot` ("MUST emit bundle_stale … MUST NOT issue a FOLD on a stale bundle").
   - `ProducerTrailing::CatchUpTo` also checks the root against the header root (`producer_trailing.hpp:92-97`).
   - Effects and indices, ring witness, matured preimages, block wire and bridge witnesses are all read by `anchor`, with `idx->pprev`.
   - The bridge witness state comes from a retained snapshot or a genesis replay. Either way it is accepted only if `BridgeReplayMatchesParentCommit` against `pprev->bridgeRoot`.
   - `prev_agg` is read by `parent_hash`. An empty `prev_agg` for `H>1` is refused by the driver (`producer_driver.cpp:47`).
   - The final `anchor_after == anchor` check is a belt-and-braces guard.
6. **Failure-mode cross-check.** "Witness bundle built against the wrong snapshot" (fm 299) is excluded by step 5. "Verdict computed against state read at a different time" (fm 23) is excluded by steps 1–4. The fold receives `prev_agg` and a bundle that are both keyed to P.

Gaps: none that reach a verdict. Fault injections that would confirm this:
- `SetAssembleInterleaveHookForTest` triggering a reorg between `CatchUpTo` and anchor capture. Expect `BundleStale` or a false return, never a bundle.
- A test that corrupts `m_bridge` before connecting a lock block. Expect `ENGINE_POISONED`, not `REJECT_INVALID`.

### B — Admission verdict is computed, not defaulted
Claim: on every production configuration, `AdmissionVerdictFor(B)` comes from B's own header roots and body, and never makes a block connectable that connect would refuse. Equivalently, every non-MATCH result matches a connect-time non-accept.

1. **Wiring.** `NodeContext::Startup` unconditionally runs `m_sink->SetAdmissionVerifier(... VerifyBlockRootsForAdmission ...)` (`node_context.cpp:499-500`). It also runs `m_chainstate->SetCommitSink(m_sink.get())` (781) before any activation. `SetCommitSink` has no other call site. `ConnectTip`, `DisconnectTip` and `IsLive` assert that the sink is present (`chainstate_manager.cpp:681,762,843`; asserts stay on in Release, `-UNDEBUG`). So the no-sink branch that returns MATCH (1275) can never come before a connect.
2. **Derivation.** `VerifyBlockRootsForAdmission` checks, in order:
   - this block's `payloadRoot` (TORN),
   - the maturity-window ancestors' `payloadRoot` (TORN/DEFER),
   - `DeriveV9Transition(index.pprev, index.nHeight, bb)` (LIE on a structural failure),
   - `ringRoot`/`executionRoot` against `index.*` (LIE),
   - `RequiredBaseFee(pprev)` against `index.baseFee` (LIE).

   These are the block's own committed fields. `DeriveCheckedEffects` at connect runs the identical function sequence. A LIE means connect returns `Mismatch` → `BODY_MISMATCH`. TORN and DEFER mean a local body problem, which at connect is `LocalIoFault`. So no non-MATCH result hides a connectable block.
3. **MATCH is not acceptance.** Connect re-derives all three roots and adds `stateRoot`, `bridgeRoot`, signatures and the value and bridge rules. Even a hypothetical default MATCH could not cause acceptance. The documented default-MATCH layers (`#csm-admission-default-match`) are therefore safe by construction, not just by wiring.
4. **Memo.** See the sub-leaf. `m_admission_matched` is never cleared, but the verdict depends only on hash-bound data, and `CBlockIndex` objects live as long as the manager.

Gaps: none. Ambiguity: "agrees with the connect verdict" is read as "non-MATCH implies connect would not accept". MATCH is a deliberate subset check (no `stateRoot` or `bridgeRoot`), so a MATCH block can still be rejected at connect. That is by design.

### C — Validated copy is the consumed copy
Claim: the bytes and structs that pass each check are the ones from which post-state, `bridgeOpDigest`, witnesses and public inputs are computed.

1. **Connect.** `GetPayload` produces `body` in one of two ways:
   - **Pending path:** `pbody` → `VerifyPendingPayload` parses `pbody` → `DeriveCheckedEffects` (`payloadRoot`, roots, base fee) → `effects = derived`, `body = pbody`.
   - **Reconstruct path:** `b = ReadBody` → parse → `DeriveCheckedEffects` → `body = b`.

   Caller effects are dropped, and the code fails closed without a verifier (`coin_state_commit_sink_graft.cpp:59-82`). `Connect` then parses the same `body` once, verifies signatures on that parse, moves it into `bb`, and runs on `bb`: `PrescreenBody`, the ledger view, `ApplyBlock`, and `BuildBlockOps(matured_cb, bb, ...)`. `matured_cb` comes from the derived effects (ops tagged `0x00`), whose layout `SerializeEffects` fixes as matured inserts first (`block_transition.cpp:89-101,185-201`). `bridgeOpDigest` is `BridgeOpDigestFromBody(body, height)` over the same bytes. Parsing is a deterministic function of bytes, so the struct validated is the struct applied.
2. **Pending body vs durable body.** `SubmitBlock` writes `body` and stages the same `body` under one lock, and only if `!BLOCK_HAVE_DATA` was observed under that lock. `Connect` reuses `prewritten_body_pos` for the index entry. The bytes it validates are those at that position, or bytes identical to them. Mint paths stage serialized bytes with no prior disk copy, and `Connect` writes those exact bytes.
3. **Witness and public-input copy.**
   - `BlockWireByHash` re-serializes the parsed body (`SerializeProducerBody`) taken from `GetBlockBody(hash)`. The fold re-parses that and binds `payloadRoot` in-circuit (body-binding batch). Effects, ring and bridge witnesses are derived from the same hash-keyed body sources.
   - `m_blockindex` entries are parsed from validated bytes (`IndexConfirmedBlock` at 2113, 2387, 5141).
   - `GetBlockBody` itself does not re-check `payloadRoot`. For active-chain blocks every source is a validated copy, and the fold re-binds `payloadRoot`, so a stale or rotted copy produces an unprovable bundle (fail closed), not a wrong proof.
4. **Failure-mode cross-check.** fm 16 (check on one copy, use another): excluded by steps 1–2. fm 93 (fold re-parses separately): the re-parse is of the node-parsed struct and is bound by in-circuit `payloadRoot`. Parse-set differences are already filed (`producer-body-tx-count-bound-only-in-cpp-parser`).

Gaps: none.

### D — Consensus rules live at block connect
Claim: every consensus rule checked on an entry, relay, mempool or template path is also checked on the connect path that every block traverses: `AcceptBlockHeader` plus `OnConnect` → `DeriveCheckedEffects` → `Connect`. A hand-built block therefore gets the same verdict.

1. **Doors.**
   - P2P full and compact blocks: `ProcessNewBlock` → submitter → `SubmitBlock`.
   - P2P headers: `ProcessNewBlockHeaders` → `AcceptBlockHeader`.
   - RPC `submitblock` → `SubmitBlock`.
   - Local mint: `ConnectAssembledBlock` (coinbase-only) and `GenerateBlock`.

   All block verdicts go through `FindMostWorkCandidate` → `ConnectTip` → `OnConnect`.
2. **`SubmitBlock` checks and their connect counterparts.**
   - `CheckHeaderContextFree` (version, `rulesVersion`, PoW), nBits, MTP and future time: `AcceptBlockHeader` → `CheckBlockHeader`/`ContextualCheckBlockHeader`. Every index entry passes this.
   - `payloadRoot`: `DeriveCheckedEffects`.
   - Bridge-op ceiling and trailing suffix: `DeriveV9Transition` and `PrescreenBody`.
   - Release height ≤ `AGG_LAG`: `PrescreenBody` (`VALUE_FAIL`).
   - Capacity class: `DeriveV9Transition` with the real matured count, which is stronger.
   - Signatures: `Connect`.
   - Base fee and ring/exec roots: `DeriveCheckedEffects`.
   - **`MAX_PAYLOAD_BYTES` (`rule:bodysize`): no counterpart.** Gap D-1, below.
3. **Mempool (`Mempool::Accept`) and connect counterparts.**

   | Mempool check | Connect counterpart |
   |---|---|
   | `n_in`/`n_out` bounds | `validate_inner` (`MalformedNoInputs`, `TooMany*`, `MalformedNoOutputs`) |
   | Known version | parse |
   | Expiry | `PrescreenBody` and `validate` (mempool policy is stricter: `MIN_ADMISSION_EXPIRY_BLOCKS`) |
   | `MIN_LOCK_AMOUNT` | `validate_bridge_lock` |
   | Registration envelope | `PrescreenBody` and `CheckRegistration` |
   | Lock/register single output | `validate_bridge_*` |
   | Amount ≤ `A_MAX` | `validate_inner` |
   | Conservation, fee ceiling, below-floor | `validate_inner` (exact equality, `FeeCeilingExceeded`, `BelowFloor`, with the lock floor not exempt) |
   | Membership | `st.contains` |
   | Signatures | `Connect` |

   The remaining mempool checks (`fee ≥ F_FEE`, change-floor, conflict, TTL, full pool) are stricter policy. None is a consensus rule the circuit enforces that connect lacks.
4. **Release mempool (`ReleaseAdmission::RunPhaseA`/`B`) and connect counterparts.**

   | Release-mempool check | Connect counterpart |
   |---|---|
   | Mixed chain id | `ApplyBlock` `BadReleaseProof` |
   | cfg word and `chain_id_fold(params)` | `accept_batch_release_inner` inside `VerifyBatch` (`screen.rs:131-134`) |
   | `burn_contract`/`vk_commit` pins | same (`screen.rs:123-125`) |
   | `gross` ≤ u32 / `MAX_RELEASE_AMOUNT` / fee floor | `CheckRelease` |
   | Duplicate nf in batch, replayed nf | sequential `apply_releases` nullifier insert |
   | Reserve | `apply_releases` |
   | Ramp height | `PrescreenBody` |
   | NotRegistered | `ApplyBlock` |
   | Proof | `VerifyBatch` |

   The batch wire-size cap is the parse bound in `DeserializeBlockBody`.
5. **Template.** `PruneUnappliableBridgeTxs`, `EnforceBridgeOpCeiling`, `EnforceLoadCeiling` (pessimistic matured = `MAXCB`) and `TruncateToTemplateBytes` only shrink the block to satisfy connect rules. None replaces a connect rule.

**Gap D-1 (filed, Info): `rule-bodysize-enforced-only-at-submit-gate-not-at-connect`.**
- `MAX_PAYLOAD` is checked only in `SubmitBlock`, on the relayed encoding. The spec measures the producer body.
- At connect the only trace is `BodyStore::ReadBody`'s size cap, which callers classify as a local I/O fault (halt).
- It is masked today: every network body goes through `SubmitBlock`, and class-bounded bodies are a few MB against a 33.5 MB limit.
- Confirmation test: stage an oversize pending payload in a `SPECIE_TEST_SEAMS` build with a shrunken limit and observe `COMMITTED`, then a fatal error on reconstruct.

## Issues filed
- `audits/native-circuit/issues/plausible/rule-bodysize-enforced-only-at-submit-gate-not-at-connect.md` (Info)

## Unanchored findings
- None.

## Out-of-batch findings
These are not in A–D. They belong to sibling leaves, so nothing was filed.
- **Configuration and verdict independence (sibling leaf, not assigned).** On regtest (`m_require_release_verify == false`), when the release verifier is absent or returns `RELEASE_VERIFIER_UNAVAILABLE`, connect skips `VerifyBatch` (`bridge_state.cpp:653-701`). With it go the cfg word and `chain_id_fold(params)` self-cert, which the release mempool always checks. The connect verdict on regtest then depends on the build (fold vs fold-free). Regtest is not value-bearing. Suggest the "Configuration independence" dispatch looks at this.
- **Verdict-kind asymmetry (already recorded in a prior run).** The same body-bound root lie is condemned in `SubmitBlock` (`MarkHeaderFailedOnStructuralReject`) but dropped at admission (LIE) and parked at connect (`BODY_MISMATCH`). This is documented in CSM §1c. Not re-filed.

## Out-of-scope observations
- `SubmitBlock` with a parent whose body is only pending (a locally minted parent not yet connected, `HaveNumChainTxs` true and `BLOCK_HAVE_DATA` false) makes `RequiredBaseFee` set `io_err`, so it returns `SYSTEM_ERROR`. The window is transient, and the result is liveness only.
- `GetConfirmedRingWitnessByHash` pushes matured preimages unconditionally, while `ComputeRingTransition` pushes only those whose `CoinbaseCommitment` succeeds. The two can differ only for an ancestor coinbase that would itself have failed `DeriveV9Transition`, so the case is unreachable on the active chain.

## Items to add to enumeration lists
- **To `failure-modes.md`:**
  - Under "Native entry points apply different rule sets": `Consensus rule checked only at the block-entry gate (submit/receive) and not in the connect, reconstruct or admission authority, so a body that reaches connect by another door (mint, import, future fetch path) skips it.` This is the entry-gate variant of the mempool-only failure mode.
  - Under the TOCTOU node: `Witness gather advances the parent-state replica before pinning the block identity, relying on a later root-equality check to catch an interleaved reorg; if that check were removed or compared against a non-header value, the bundle would mix branches.`
  - Under "Native entry points": `Connect-time bridge state not checked against the parent's bridgeRoot before apply; correctness rests on the post-root equality and on the condemn-time soundness probe being wired for every bridge-dependent reject code.`
- **To `code-locations.md`:**
  - `node/src/mempool/mempool.cpp` (`Mempool::Accept`, the consensus-like policy checks).
  - `node/src/mempool/release_admission.cpp` (`RunPhaseA` cfg/self-cert/pin/CheckRelease checks, `RunPhaseB`).
  - `node/src/chainstate/body_store.cpp` (`BodyStore::ReadBody` `MAX_PAYLOAD_BYTES` cap).
  - `node/src/node/node_context.cpp` `RequiredBaseFee` (153–195; parent `payloadRoot` re-check).
  - `node/src/consensus/fold/producer_driver.cpp` (empty `prev_agg` guard, line 47).
- **To `spec-statements.md`:** none new. `#rule-bodysize`, `#foldprod-pinned-snapshot` and `#csm-admission-*` already cover what the argument cites.
- **To `security-properties.md`:** under "Consensus rules live at block connect", optionally a child `Entry-gate checks are re-checked by the verdict authority — every consensus rule in SubmitBlock is re-checked on the connect/reconstruct path.`

## Missing from targets
- None.

## Ambiguities / uncertainties
- D's wording names "mempool, relay or template policy". I read the `SubmitBlock` entry gate as "relay", because it is the P2P and RPC receive path. If the coordinator reads `SubmitBlock` as part of block connect, D-1 is a spec-encoding nit (relayed vs producer measure) and not a placement gap.
- B's "agrees with the connect verdict" is read as "non-MATCH implies connect would not accept". MATCH is intentionally weaker than connect.
- Known pending rebake (fold VKs and verifier profile, 23/59/62): not touched by this batch, recorded once as known.

## Coordinator note (audit-execute)

- Readback labels A–D matched the dispatch descriptions; ticked security-properties.md lines 176–179 only (parent and siblings untouched).
- Per operator instruction, the "Items to add to enumeration lists" proposals above were NOT applied in this run; they are recorded here only for a later run.
