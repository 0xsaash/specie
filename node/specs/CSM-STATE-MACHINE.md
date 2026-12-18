# ChainstateManager (CSM) — normative specification

This document specifies the required behavior of `ChainstateManager`, the fork-choice state machine. It states
what a conforming implementation MUST and MUST NOT do when it learns of a block, connects or disconnects it,
reorganizes, recovers after restart, or handles a fault. This section and the Conformance section are not part
of the conformance map: their MUST and MUST NOT describe the document's scope, not obligations on the
implementation.

The key words MUST, MUST NOT, SHALL, SHOULD, and MAY are to be read as requirement levels.

## Conformance

An implementation conforms if and only if it satisfies every MUST and MUST NOT in this document. Conformance is
verified by the test suite under `node/test/unit/chainstate/` together with three named companions, for
obligations that cannot be tested from that directory: `node/test/unit/ledger/` for coin-state and durable-record
behaviour, `node/test/integration/` for tests that need a real datadir or a killed process (`crash_matrix_test`
for §7), and the CI gates under `ci/` for obligations over a set rather than a behaviour (the registry of
durable-write ops, and the requirement that every crash-injection label is referenced by test code). A behavior
asserted here that no test exercises is unverified and MUST be treated as a requirement still to be pinned, not as
established fact. Where this document and the code disagree, the discrepancy is a defect in one of them and MUST
be resolved, not tolerated.

Verification markers: ✓ marks a requirement with a named pinning test; ⚠ marks a requirement no test yet
exercises. An unmarked statement is unclassified. `ci/csm_conformance_map.py` reports the classification, and
`--check` fails if a ✓ names no test in the locations above.

This document specifies disposition: what outcome each event demands.

---

## 1. Block disposition state

A block's disposition is the product of its persisted status, the transient side-band sets, and its derived
body-resolution state. An implementation MUST represent all three; none alone is sufficient. ✓ `persist_tests::full_field_survival`, `state_mismatch_poisoned_tests::classify_body_names_the_four_states_and_hasconnectablebody_is_isconnectable_of_it`, `csm_reconstruct_fail_tests::the_park_times_reconsider_matrix_under_both_sweep_settings`.

### 1a. Persisted status (`nStatus`, on `CBlockIndex`)

| level / flag | meaning |
|---|---|
| `BLOCK_VALID_UNKNOWN` (0) | no validity established |
| `BLOCK_VALID_TREE` | header accepted and indexed |
| `BLOCK_VALID_TRANSACTIONS` (3), `BLOCK_VALID_CHAIN` (4) | reserved; never stamped. Defined for upstream parity; `IsValid(TRANSACTIONS)` / `IsValid(CHAIN)` are satisfied transitively by a `SCRIPTS` block, never by a distinct stamped level |
| `BLOCK_VALID_SCRIPTS` | fully connected at least once: passed value, signatures, and `apply()==header.stateRoot` |
| `BLOCK_HAVE_DATA` | the body is durably stored |
| `BLOCK_FAILED_VALID` | condemned; invalid to every node. MUST be set on the block and every descendant. ✓ `invalid_block_tests::failed_descendants_are_failed_valid_not_child`, `persist_tests::failed_subtree_survives_reload` |

The validity ladder is exactly `UNKNOWN → TREE → SCRIPTS`; no other level is stamped. The transaction count
(`nTx`) is stamped by `ReceivedBlockTransactions` independently of the validity level and MUST NOT be treated
as one — a counted but body-less block stays at `BLOCK_VALID_TREE`. ✓ `csm_findmostwork_tests::counted_bodyless_parent_strands_grandchild_then_readmits_when_body_arrives`.

`BLOCK_VALID_SCRIPTS` is the level at which a block MAY be served off the active chain. A block that reached this
level MUST persist at it, so that recovery can distinguish a genuinely-connected block from a
received-but-never-connected one; recovery MUST NOT raise a block to `BLOCK_VALID_SCRIPTS` that did not earn it. ✓ `node_context_tests::restart_recovery_seeds_best_header`, `reorg_sim_tests::recovery_keeps_a_reconsidered_never_connected_block_below_scripts`.

### 1b. Side-band sets

| set | lifetime | meaning |
|---|---|---|
| `m_blocks_unlinked` (parent → child) | in-memory, persists within a run; not persisted, starts empty at restart | a block whose parent's body has not yet arrived, parked pending the gap |
| `m_counted_bodyless_strand` | in-memory, persists within a run; not persisted, starts empty at restart | children stranded because a counted-but-bodyless parent could not connect when they were selected |
| `m_reconstruct_failed` | in-memory, session-scoped: survives activations; erased per-block only by `ReconsiderBlock` (the parked-block rescue); dropped at restart | a block whose stored body did not reproduce its header |
| `m_coverage_stalled` | in-memory, per-activation: cleared at the top of every `ActivateBestChain` | a block whose coverage flipped covered→uncovered during a reorg |
| `m_coverage_latched` | in-memory, session-scoped: populated on `ConnectTip` and seeded from the recovered active chain in `SeedCandidatesAfterRecovery` | a block that has already connected under the coverage gate; satisfies `PassesCoverageGate` without re-querying the live gate so a mid-reorg verifier outage never strands below the prior tip (invariant 2) |
| `m_admission_matched` | in-memory, session-scoped: dropped at restart | a block whose parent-relative roots (`execRoot`/`ringRoot`/`baseFee`) the selection-time admission verdict confirmed MATCH; a positive memo so the `FindMostWorkCandidate` walk does not re-derive an already-cleared block each pass. Only MATCH is memoized (terminal for a block's lifetime); a non-MATCH verdict is recomputed each pass so a repaired or newly-available body re-clears without a restart |

### 1c. Body resolution (derived)

The implementation MUST derive a single body-resolution state per block — the four states are mutually
exclusive, evaluated as a first-match precedence chain `Pending` > `Durable` > `CountedBodyless` >
`Absent` — and MUST make connectability a function of it alone, as in the table below. ✓ `state_mismatch_poisoned_tests::classify_body_names_the_four_states_and_hasconnectablebody_is_isconnectable_of_it`.

| state | condition (first match wins) | connectable |
|---|---|---|
| `Pending` | a staged pending payload exists (mint path, body in hand) | yes |
| `Durable` | `BLOCK_HAVE_DATA` (on-disk body) | yes |
| `CountedBodyless` | `HaveNumChainTxs()` (`m_chain_tx_count != 0`) but neither of the above | no |
| `Absent` | none of the above (header only, or `nTx` stamped but not yet chain-counted) | no |

`Pending` outranks `Durable` so that a just-staged mint payload is used directly rather than read back from disk;
a block carrying both a staged payload and `BLOCK_HAVE_DATA` resolves `Pending`. `CountedBodyless` keys on
`HaveNumChainTxs()` (the propagated cumulative count), not on `nTx`. `nTx` is stamped at receive for every bodied
block, so the two diverge for two distinct objects. A *body-first orphan* parked in `m_blocks_unlinked` has its own
body written (`BLOCK_HAVE_DATA`) but no propagated count (its parent's is missing); it resolves `Durable` (it is
connectable; only its ancestry is not). The `Absent` case is a block whose body write was torn — `nTx` stamped but
`BLOCK_HAVE_DATA` never set — which has neither a durable nor a pending body. `CountedBodyless` is the third,
distinct case: a count-propagated block that likewise lost its body.

Candidate admission distinguishes a block's own body from its ancestry's. The normal door
(`TryAddBlockIndexCandidate`) gates three things: the own body (`Absent`/`CountedBodyless` is refused), the
coverage predicate (invariant 7; §4 `ABORT_UNCOVERED`), and work ≥ the current tip. What a candidate may
legitimately lack is *ancestry* connectability: a block with its own body but a body-less parent is admitted, then
dropped by `FindMostWorkCandidate`'s missing-data ancestry walk and re-parked (`m_blocks_unlinked` /
`m_counted_bodyless_strand`). Some re-add paths bypass the door by calling `AddTipCandidate` directly: the reorg
old-tip re-add, recovery's leaf-scan, the parent after an `InvalidateBlock` disconnect, the parent after a
FAILED-tip rollback, and genesis at `Initialize`. (`InvalidateBlock`'s re-add of the *fork* candidates uses the
door, `TryAddBlockIndexCandidate`, so the live gates re-apply.) A body-less block can thus enter the set via a
bypass, so ancestry connectability is enforced at selection (the missing-data walk + re-park), with `ConnectTip`'s
`HasConnectableBody` guard as the own-body backstop at connect — never as a verdict. Because of the bypass paths,
the `CheckBlockIndex` completeness check MUST NOT assert that every candidate is connectable. ✓ `csm_coverage_gate_tests::uncovered_interior_ancestor_with_bodies_does_not_abort_checkblockindex`, `csm_coverage_gate_tests::covered_candidate_over_an_uncovered_interior_ancestor_does_not_strand_or_abort`.

**Parent-relative root admission.** Because every insertion door, bypasses included, funnels into
`FindMostWorkCandidate`, the block's parent-relative consensus roots (`executionRoot`, `ringRoot`, `baseFee`) are
verified there too, at selection, before the block is ever chosen: a lazy per-block verdict
`{MATCH, TORN, LIE, DEFER}` (`IStateCommitSink::VerifyRootsForAdmission` →
`NodeContext::VerifyBlockRootsForAdmission`), computed the first time selection considers a block and memoized in
`m_admission_matched`. It re-derives those three roots from the block's body and its authenticated ancestry
(`DeriveV9Transition` + `RequiredBaseFee`) and compares them to the header without committing. It does not check
`stateRoot`, which needs the parent coin-state positioned at the parent, i.e. connect. Selection MUST NOT select
any block whose verdict is not MATCH (it can never connect as-is), so an unconnectable heavier leaf is refused
before the tip is unwound toward it, rather than being selected and then parked at connect. A non-MATCH candidate
MUST be retained in the candidate set and merely skipped for the current selection pass (a pass-local skip, never
a candidate-set removal). Removing it would strand a possibly-valid heavier branch (no re-park covers a verdict
drop, and a later plain `ActivateBestChain` cannot retry a candidate no longer in the set) and trip
`CheckBlockIndex`'s fork-choice-stall assert (which requires a heavier connectable block to be present). A
non-MATCH verdict is never memoized, so the next activation re-evaluates it and connects the branch once the cause
clears, with no resubmission. The drop polarity is the same as the connect-time park (§4): a non-MATCH block is
dropped from selection, never condemned (`BLOCK_FAILED_VALID`) from the verdict. The four verdicts: MATCH = the
three roots re-derive to the header (eligible; memoized); LIE = `payloadRoot` matches and every consumed ancestor
body authenticates, yet a PoW-committed root misses (a lying header, still only dropped); TORN = this block's
stored body does not reproduce its own header (a wrong or torn local body); DEFER = an ancestor body the derivation
needs is not usable yet. The TORN-vs-LIE split rests on authenticated ancestry: the verdict re-checks each
maturity-window ancestor body's `payloadRoot` against its own header, so a present-but-wrong ancestor yields
TORN/DEFER (our fault) and can never mis-condemn an honest child as LIE. Ancestor availability splits by the
ancestor's `BLOCK_HAVE_DATA`: a merely absent ancestor DEFERs silently (normal out-of-order arrival); a corrupt
local ancestor (flag set yet unreadable) DEFERs too but emits a throttled warning — retry-friendly, not a node halt
(the unrecoverable disconnect-through-corruption case still halts at `DisconnectTip`). The connect-time reconstruct
check (§4) remains the backstop for a body that rots between a MATCH verdict and connect, and it is where
`stateRoot` is checked. No third fork-choice state is introduced: a non-MATCH block is dropped exactly like a
missing-data or uncovered one. ✓ `node_context_tests::admission_verdict_classifies_match_lie_and_torn`, `csm_candidate_tests::admission_defer_retains_candidate_and_connects_after_recovery`.

---

## 2. Events

The CSM MUST handle the following events. Each is a transition. The `connect` outcomes are specified in §4; the
dispositions of the other events are specified in §4a. ✓ `connect_tristate_tests`, `csm_header_reject_tests`, `connect_tip_latch_independence_tests`, `csm_candidate_tests`, `csm_reorg_tests`, `csm_coverage_gate_tests`, `chain_persistence_graft_tests`, `state_recovery_tests` (per-event tests are cited in §4 and §4a).

| event | entry point |
|---|---|
| receive header | `AcceptBlockHeader` |
| receive body | `ReceivedBlockTransactions` |
| select | `FindMostWorkCandidate` |
| connect | `ConnectTip` → sink `OnConnect` → `BlockCommit::Connect` |
| disconnect | `DisconnectTip` → sink `OnDisconnect` |
| invalidate | `InvalidateBlock` |
| reconsider | `ReconsiderBlock` |
| coverage advance | `ReconsiderCoverage` |
| restart | `RebuildBlockTreeFromSubstrate` + `SeedCandidatesAfterRecovery` |

`InvalidateBlock`, `ReconsiderBlock`, and `ReconsiderCoverage` mutate index and/or side-band state (e.g.
`ReconsiderBlock` also clears the block from `m_reconstruct_failed`, which is not index state) but MUST NOT be
relied upon to re-activate. A caller that invokes any of them MUST subsequently run `ActivateBestChain`; the node-level
wrappers do this. ✓ `csm_candidate_tests::competing_fork_activates_after_main_invalidation`, `csm_candidate_tests::reconsider_restores_invalidated_chain`, and the `node_context_tests` cases that call `node.InvalidateBlock(...)`.

---

## 3. Disposition polarity

The CSM MUST classify every non-success connect outcome into exactly one of three polarities, and MUST act
according to that polarity: ✓ `submit_outcome_disposition_tests::only_three_dispositions_may_punish` (compile-time; `DispositionOf`'s switch has no `default:`).

1. **Block-invalid.** The block is invalid to every node (bad structure, signature, value rule, tx-expiry,
   bridge root, or a state-root mismatch with the local state proven sound). The CSM MUST mark the block and its
   subtree `BLOCK_FAILED_VALID`, and MUST punish the originating peer where one exists (the P2P receive
   path). The mint and RPC paths have no peer to punish; the durable condemnation still applies. ✓ `invalid_block_tests::failed_descendants_are_failed_valid_not_child`, `submit_outcome_disposition_tests`.

2. **Local-fault.** The failure is attributable to local storage, engine, or configuration, not to the block (a
   torn body read, a coin-state I/O fault, a failed in-memory revert, a required verifier unavailable). The CSM
   MUST NOT condemn the block and MUST NOT punish the peer. It MUST either halt (recovering durable state to its
   last checkpoint first) or park the block for later re-evaluation. Condemnation is durable and propagates to
   the subtree; condemning on a local fault therefore permanently rejects a valid chain, and MUST NOT occur. ✓ `csm_reconstruct_fail_tests::a_reconstruct_fail_leaf_is_parked_not_condemned`, `submit_outcome_disposition_tests::only_three_dispositions_may_punish`, `connect_tip_latch_independence_tests::engine_poisoned_halts_without_condemning`, `connect_tristate_tests::engine_poison_is_fatal_not_invalid`.

3. **Not-yet-available.** The block may be valid, but a transient prerequisite is missing (an aggregate not yet
   produced, a body not yet arrived, a verifier mid-operation). The CSM MUST withhold the block without
   condemning it, and MUST re-evaluate it when the prerequisite arrives. Coverage and body availability are live
   predicates that MAY change from available to unavailable and back; the CSM MUST treat them as availability
   state, never as a verdict on the block. ✓ `csm_coverage_gate_tests::uncovered_block_at_connect_is_withheld_not_condemned`, `csm_coverage_gate_tests::a_stalled_leaf_is_re_admitted_on_a_plain_activation_when_coverage_returns`, `csm_coverage_gate_tests::mid_reorg_coverage_flip_between_select_and_connect_reconnects_the_old_tip`.

**Disambiguation requirement.** When a connect outcome could be either block-invalid or local-fault, the CSM
MUST NOT condemn until it has established that the local state is sound. Specifically, before condemning on a
value-rule or state-root failure, the CSM MUST run a deep coin-state consistency check at least once per process;
if that check fails, the outcome MUST be treated as local-fault (halt), not block-invalid. ✓ `state_mismatch_poisoned_tests`: `value_fail_with_a_torn_coin_state_halts_instead_of_condemning`, `value_fail_with_a_sound_coin_state_still_condemns_the_block`, `state_mismatch_with_a_torn_coin_state_halts_instead_of_condemning`, `state_mismatch_with_a_sound_coin_state_still_condemns_the_block`.

**Scope of the check.** The deep check is `O(live coins)`, so running it on every condemnation would let an
attacker force repeated full scans by streaming crafted bad-`stateRoot` blocks. It is therefore memoized for the
process: once the coin state verifies clean, later condemnations trust that result. This leaves a stale-pass
window: if the coin state corrupts after a passing check, a subsequent value/state-root failure on an honest block
is condemned on a stale result. Ordinary mid-run corruption
surfaces on read as `COINSTATE_ERR` (its own local-fault → halt path), and startup corruption is caught by the
deep fsck only when recovery performed a ±1 repair (or `-checkstatedb` is set; see §6a). An unclean shutdown that
lands in-sync (coin state already equals the committed tip) performs no repair and skips the fsck, so a corruption
present in that window is caught only by `-checkstatedb`. The residual is the narrow class that is both silent
(checksum-preserving) and outcome-changing, arising strictly between two clean checks. An implementation MAY
tighten the bound by resetting the memo on any detected fault (so the next condemnation re-verifies), but MUST NOT
make the check unconditional per condemnation, which reopens the DoS. ✓ `state_mismatch_poisoned_tests::non_ok_consistency_check_does_not_latch_success_for_a_later_condemn`, `state_mismatch_poisoned_tests::throwing_consistency_check_is_engine_poisoned_and_does_not_latch`.

---

## 4. Connect disposition table

`BlockCommit::Connect` returns a `CommitResult`; the sink maps it to an `IStateCommitSink::Result`; `ConnectTip`
maps that to a `ConnectStatus`. The following mappings are required.

The single authority for the condemn-versus-poison verdict is the sink's `CommitResult → Result` mapping (§8);
`BlockCommit` does not decide disposition, it reports evidence. On a plain `STATE_MISMATCH` (`apply != stateRoot`, and the in-memory revert succeeded) the engine is still
functional, so the cause is ambiguous; the sink resolves it by running the deep soundness check.
`STATE_MISMATCH_POISONED` is the same mismatch whose revert then failed. A well-formed revert of the journal `Apply`
just emitted cannot fail unless the engine itself is broken, so this is a fast-path engine-fault signal, not an
independent verdict: it tells the sink the fault is already known to be local, and the sink maps it straight to
`ENGINE_POISONED`.

| `CommitResult` | polarity | required sink `Result` | required `ConnectStatus` |
|---|---|---|---|
| `OK` | success | `COMMITTED` | `CONNECTED` (advance tip; raise `BLOCK_VALID_SCRIPTS`) |
| `STRUCTURE_FAIL` | block-invalid | `REJECT_INVALID` | `INVALID` |
| `SIGNATURE_FAIL` | block-invalid | `REJECT_INVALID` | `INVALID` |
| `EXPIRED_FAIL` | block-invalid | `REJECT_INVALID` | `INVALID` |
| `BRIDGE_MISMATCH` | block-invalid iff local bridge sound | `REJECT_INVALID`; `ENGINE_POISONED` if the bridge check fails | `INVALID` / `FATAL` |
| `COINSTATE_REJECTED` | block-invalid iff local state sound | `REJECT_INVALID`; `ENGINE_POISONED` if the self-check fails | `INVALID` / `FATAL` |
| `VALUE_FAIL` | block-invalid iff local state sound | `REJECT_INVALID`; `ENGINE_POISONED` if the self-check fails | `INVALID` / `FATAL` |
| `STATE_MISMATCH` | block-invalid iff local state sound | `REJECT_INVALID`; `ENGINE_POISONED` if the self-check fails | `INVALID` / `FATAL` |
| `STATE_MISMATCH_POISONED` | local-fault | `ENGINE_POISONED` | `FATAL` |
| `COINSTATE_ERR` | local-fault | `ENGINE_POISONED` | `FATAL` |
| `RELEASE_VERIFY_UNAVAILABLE` | local-fault | `ENGINE_POISONED` | `FATAL` |
| `BODY_WRITE_FAIL` | local-fault (C1 blk*.dat append/fsync failed — disk full / I/O) | `ENGINE_POISONED` | `FATAL` |
| `DB_WRITE_FAIL` | local-fault (a leveldb durable write on C2/C4/C5 threw) | `ENGINE_POISONED` | `FATAL` |
| `JOURNAL_MISSING` | local-fault (disconnect: journal absent within depth D) | `ENGINE_POISONED` | `FATAL` |

`BODY_WRITE_FAIL`, `DB_WRITE_FAIL`, and `JOURNAL_MISSING` are local disk/I/O faults, never a verdict on the block.
The sink's `CommitResult → Result` switch is exhaustive with no `default:`, and is compiled with
`-Werror=switch` (a missing case is otherwise only a warning), so a newly-added `CommitResult` fails the build
rather than silently taking a punish polarity. `RELEASE_VERIFY_UNAVAILABLE` is always `ENGINE_POISONED` (halt): the
node does not skip-and-connect an unbacked mint, and there is no runtime degrade path; a release-required network
with no verifier halts for the operator to fix the verifier or registry.

Four connect outcomes arise below or beside the `CommitResult` layer and are equally required:

- **Weak-subjectivity checkpoint miss** (an installed `anchor_checkpoint_gate_` rejects the block —
  `root_at(H0) != R0` at the anchored floor height): `ConnectTip` MUST return `INVALID` (block-invalid). Dormant
  unless a checkpoint ships; when one does, it fires before the commit sink runs. ✓ `node_context_tests::connecttip_gate_rejects_wrong_root_h0_and_accepts_the_honest_one`.
- **Body-less block reaching `ConnectTip`** (a candidate with no connectable body slipped past selection): the
  own-body backstop MUST return `FATAL`. This is a should-not-happen guard against programmer error, not a verdict
  on the block, and never a condemn. ⚠ No test drives a body-less block through selection to `ConnectTip`; `sink_reconnect_tests::has_connectable_body_guard` covers only the `HasConnectableBody` predicate.
- **Reconstruct failure** (the stored body did not reproduce the header): the sink MUST return `BODY_MISMATCH`
  and `ConnectTip` MUST return `ABORT_BODY_MISMATCH`, recording the block in `m_reconstruct_failed`. The block
  MUST NOT be condemned. A torn *local* body is a different failure from a body that reads
  cleanly and does not reproduce the header: the read fault is classified a local I/O fault, `OnConnect`
  returns `ENGINE_POISONED` rather than `BODY_MISMATCH`, and the outcome MUST therefore be `FATAL`. The two
  are mutually exclusive at the sink: `ConnectTip` decides from the sink's result alone and consults no fatal
  latch, because a process-global latch would let a prior, unrelated fatal turn an honest block's verdict fatal.
  This is one classification made at the point of failure, not a precedence between two concurrent signals. ✓ `connect_tip_latch_independence_tests::body_mismatch_parks_not_condemns`, `csm_reconstruct_fail_tests::the_park_times_reconsider_matrix_under_both_sweep_settings`, `reorg_sim_tests::a_torn_body_read_is_our_fault_not_a_condemnation`, `connect_tip_latch_independence_tests::engine_poisoned_halts_without_condemning`, `connect_tristate_tests::engine_poison_is_fatal_not_invalid`.

  **What reaches this park.** The body store content-hashes every body read (`ReadBody` verifies a trailing
  `sha256(body)` written beside the record; ancestor reads via `GetBlockBody` that miss the session cache go
  through it). A bit-rotted or crash-torn record therefore fails the read → fatal error (→ `FATAL`, halt), never a
  silent wrong-bytes read. But that hash is record self-integrity, not a binding to the header's `payloadRoot`: it
  proves the bytes match the hash next to them, not that they are the body this index entry committed to. A
  content-hash-valid read can still be the wrong object: a rotted `nFile`/`nDataPos` or a substituted well-framed
  record points this block (or an ancestor) at a different, hash-valid body. `DeriveCheckedEffects` re-checks this
  block's `payloadRoot` first, then `ringRoot`/`execRoot`, then `baseFee`, but does not re-check the parent's or
  the ancestors' `payloadRoot`. A `BODY_MISMATCH` park therefore covers three shapes: (a) a lying header (invalid:
  this block's `payloadRoot` matches, the derived roots miss); (b) a wrong ancestor or parent object (honest header,
  this block's `payloadRoot` still matches, but a rotted or swapped ancestor coinbase skews `ringRoot`/`execRoot`,
  or a swapped parent body misses `baseFee`); (c) a wrong own object (this block's `nFile`/`nDataPos` points at a
  different hash-valid record, so this block's own `payloadRoot` fails). Shape (c) is distinguishable by the
  own-`payloadRoot` check, but the reconstruct collapses all three to a single `false` and parks; (a) and (b) are
  indistinguishable without a parent/ancestor `payloadRoot` re-check, which the code does not do. Only (a) is
  invalid; (b) and (c) are local faults over an honest block. A conforming implementation MUST NOT condemn at the
  reconstruct/connect step a block whose body, and every ancestor or parent body its derivation reads, it has not
  proven bound to the committed `payloadRoot`. This MUST NOT applies to the connect step only; the receipt path is
  described below. Isolating (a) requires a per-input `payloadRoot` re-check; the content hash does not provide
  it, so it MUST NOT be used as grounds for mapping `BODY_MISMATCH` to `BLOCK_FAILED_VALID`. Because the
  reconstruct collapses (a), (b) and (c) to one `false`, condemning on it would also condemn honest blocks in
  cases (b) and (c). ✓ `body_store_tests::corrupt_body_rejected`, `body_store_tests::torn_tail_recovery`, `body_store_tests::sub_header_torn_tail_is_truncated_not_refused`.

  **Known limitation (receipt path).** When the parent is already counted, `SubmitBlock` derives
  `ringRoot`/`execRoot` (`DeriveV9Transition`, reading ancestor bodies through the same content-hash-only path)
  and durably marks the block `BLOCK_FAILED_VALID` on a mismatch, without re-checking ancestor `payloadRoot`s.
  After a restart (session cache empty), a content-hash-valid but wrong ancestor record (case (b)) can therefore
  cause an honest block to be condemned at receipt. This does not conform to the connect-time rule above. It
  requires local record corruption and in-order arrival (out-of-order arrival parks instead), is bounded by proof
  of work, and is cleared by restart.
- **Uncovered** (the coverage predicate is false): `ConnectTip` MUST return `ABORT_UNCOVERED`. The block MUST be
  withheld and MUST NOT be condemned. ✓ `csm_coverage_gate_tests::uncovered_block_at_connect_is_withheld_not_condemned`, `csm_coverage_gate_tests::mid_reorg_coverage_abort_does_not_strand_below_oldtip`.

`ConnectStatus` obliges `ActivateBestChain` as follows:

| `ConnectStatus` | required action |
|---|---|
| `CONNECTED` | continue the connect loop |
| `INVALID` | mark the block + subtree `BLOCK_FAILED_VALID`, then re-find the next-best chain |
| `ABORT_BODY_MISMATCH` | drop the reconstruct-failed block from selection and reconnect the best remaining chain |
| `ABORT_UNCOVERED` (after a disconnect) | record the block coverage-stalled, then re-select within the same activation (see note) so the best covered chain wins |
| `ABORT_UNCOVERED` (linear extension) | leave the tip at the connected prefix (a *deferred halt*; see note) |
| `FATAL` | emit a fatal error and halt |

**Selection front-runs `ABORT_BODY_MISMATCH` for the parent-relative roots (§1c).** The selection-time admission
verdict re-derives `execRoot`/`ringRoot`/`baseFee` and drops a non-MATCH block before it is chosen, so in the
common case a lying or torn block never reaches `ConnectTip`. The reconstruct check remains the backstop, for a
body that rots between the MATCH verdict and connect, and because it is the sole site of the `stateRoot` check.
The polarity is identical either way: dropped or parked, never condemned.

**A deferred halt is a forward-progress stop, not a process halt.** On a linear `ABORT_UNCOVERED` the chain stops
advancing at its last covered block: the tip stays valid and the node keeps running, serving and relaying that
tip. The chain cannot extend past `AGG_LAG` without an aggregate. Nothing escalates this to `FATAL` (contrast the
`FATAL` row, which is a real halt). It is cleared by availability alone: when the awaited aggregate lands,
`ReconsiderCoverage` re-admits the withheld blocks and the next activation advances the tip. It is a liveness
pause, not a verdict.

**Retry means re-select within the current `ActivateBestChain`, not re-enter it.** `m_coverage_stalled` is
cleared exactly once, at the top of `ActivateBestChain`, before the activation loop begins — not once per
retry. The `ABORT_UNCOVERED`-after-disconnect action MUST loop back to candidate selection
(`FindMostWorkCandidate`) inside the same activation, where the just-recorded coverage-stall entry is still
live, so the uncovered branch is dropped and the previous tip reconnects. An implementation that instead
re-entered `ActivateBestChain` for the retry would re-run the top-of-function clear, lose the record, reselect
the same uncovered branch, and livelock; that reading is non-conforming. The recorded entry survives only to the
end of the current activation; the next activation clears it and re-admits the branch, so once its aggregate
lands it is retried. ✓ `csm_coverage_gate_tests::mid_reorg_coverage_flip_between_select_and_connect_reconnects_the_old_tip`, `csm_coverage_gate_tests::linear_extension_coverage_flip_between_select_and_connect_halts_at_the_covered_prefix`.

---

## 4a. Non-connect event dispositions

§4 covers `connect`. This section gives the required dispositions for `receive header`, `receive body`,
`disconnect`, `invalidate`, and `reconsider`. The other §2 events are specified elsewhere: `select`
(`FindMostWorkCandidate`) by invariants 1, 2, and 11; `coverage advance` (`ReconsiderCoverage`) by invariant 7 and
§4's `ABORT_UNCOVERED` rows; `restart` by §6.

**receive header (`AcceptBlockHeader`).** A receive-time rejection is a distinct layer from the §3 connect
polarities: §3 classifies connect outcomes, and at receive no index entry exists yet (except the duplicate
short-circuit), so a receive rejection never condemns anything. A rejection MAY carry a peer penalty, and that
penalty is one of two kinds, which MUST NOT be conflated. ✓ `ci/switch_tripwire.sh` (exhaustive switch in `MaybePunishNodeForBlock`, `node/src/p2p/net_processing.cpp`).

- **block-invalid signal**: the header is invalid to every node (non-canonical, bad proof of work, a
  `BLOCK_FAILED_VALID` ancestor, a known-cached-invalid re-announcement). Punishable, consistent with the §3
  block-invalid polarity but realized here with no index entry to mark.
- **relay/DoS-hygiene penalty**: the data is conflicting but not necessarily invalid. An unknown parent (step 5
  below) is rejected and the peer penalized for sending unconnectable data, yet the block may be valid to a peer
  that holds the parent. A future-dated timestamp (step 7) is the same class but is not penalized, since it may
  simply be early. Neither is a §3 consensus verdict on the block.

Applied in order, and, except for the duplicate short-circuit, before any index entry is created:

1. A non-canonical header (one whose derived id is the null id) MUST be rejected (`high-hash`), before the id is
   used as a lookup key. *(block-invalid.)* ✓ `csm_header_reject_tests::distinct_non_canonical_headers_share_the_null_id_and_are_all_rejected`.
2. A hash already indexed MUST short-circuit: if the existing entry has failed (`IdxFailed` = `BLOCK_FAILED_VALID
   | BLOCK_FAILED_CHILD`, the same gate as step 6; `BLOCK_FAILED_CHILD` is never written, so the
   behavior equals `BLOCK_FAILED_VALID`), reject it as cached-invalid (punish outbound peers only, spare inbound);
   otherwise return the existing entry unchanged. *(block-invalid.)* ✓ `csm_header_reject_tests::duplicate_valid_header_returns_existing`, `csm_header_reject_tests::known_invalid_header_reannounce_rejected`.
3. Proof of work MUST be re-checked; failure rejects (`high-hash`). *(block-invalid.)* This is a cheap
   context-free prefilter. Proof of work is verified a second time inside the context-free `CheckBlockHeader`
   structural check, which runs after the contextual timestamp/difficulty check (that check does not re-verify
   PoW). This list is the disposition-relevant ladder, not the exhaustive accept sequence: `CheckBlockHeader` also
   rejects a bad `nVersion`/`rulesVersion` before its PoW recompute, omitted here because those gates add no new
   disposition. ✓ `csm_validation_tests::check_block_header_bad_pow`, `csm_header_reject_tests::skip_pow_seam_still_enforces_field_checks`.
4. A header claiming to be genesis MUST be rejected — genesis enters only via `Initialize`. ✓ `csm_header_reject_tests::fake_genesis_rejected`.
5. An unknown parent MUST be rejected (`prev-blk-not-found`): the block cannot be connected or validated without
   it. This is not a verdict that the block is invalid (it may be valid to a peer holding the parent), and no
   index entry is created, so nothing is condemned. It is a relay/DoS-hygiene rejection of unconnectable data;
   the originating peer MAY be penalized for the protocol violation of sending it, which is not a §3 polarity. ✓ `csm_header_reject_tests::orphan_header_rejected`.
6. A parent that has failed MUST be rejected (`bad-prevblk`); no index entry is created. *(block-invalid: the
   invalidity is inherited and universal.)* The gate is `IdxFailed` (`BLOCK_FAILED_VALID` or
   `BLOCK_FAILED_CHILD`), so a parent that is itself a failed descendant is refused too (the same predicate the
   step-2 duplicate check uses). This is why §1a's "every descendant" rule needs no separate stamping pass for
   headers that arrive after their ancestor is condemned: they are refused entry, so an unstamped descendant is
   never admitted. Descendants already indexed at condemnation time are stamped by `invalidate` (below); on
   restart the flag is re-derived from the persisted parent's status during tree reconstruction. ✓ `invalid_block_tests::failed_descendants_are_failed_valid_not_child`.
7. Contextual header checks MUST pass. Difficulty is deterministic from the parent chain (*block-invalid* on
   mismatch); a timestamp at or below the parent's median-time-past is *block-invalid*, but a timestamp too far in
   the future is the not-necessarily-invalid class (it may become valid as clocks advance) and is not penalized. ✓ `mint_bits_source_tests::regtest_parent_bits_equal_next_bits`, `csm_manager_tests::contextual_timestamp_too_old`, `csm_blockindex_tests::median_time_past`, `csm_manager_tests::median_time_span_is_11`, `csm_manager_tests::contextual_timestamp_too_new`, `consensus_graft_timestamp_tests::network_bound_rejects_far_future_under_honest_adjusted_time`.

A header surviving every step is admitted as a body-less `BLOCK_VALID_TREE` index entry.

**Cached-invalid re-announcements (step 2).** This follows the upstream peer-punishment policy. A cached-invalid
re-announcement rests on the local invalidity cache, which a transient consensus disagreement or local database
corruption could populate, so it is treated as a weaker signal than fresh, provably-invalid data (which punishes
every peer). Discouraging an outbound peer that keeps feeding an already-rejected chain frees an outbound slot for
a different peer. Discouraging inbound peers on the same signal gains nothing and would let an adversary, during a
transient disagreement, cause honest inbound peers to be banned.

**receive body (`ReceivedBlockTransactions`).** This event is bookkeeping and admission only; it performs no
body-vs-header validation, and it MUST NOT mark any block failed. The body's structural binding to the header —
`payloadRoot`, the tree over the body's leaves: the coinbase outputs, each transaction's full wire form including
its signatures, and one leaf per release with its witness hashed in, in block order — MUST already have been
verified by the receive caller (`SubmitBlock`), which rejects a mismatch as block-invalid before this event is
reached, so a body that does not match its own header never arrives here. `payloadRoot` binds only this block's
body; the connect-time reconstruct of the parent-relative roots also reads other bodies (the parent's and the
coinbase-maturity window of ancestor bodies), each bound by its own `payloadRoot` and, on read,
content-hash-verified by the body store (§4). The check that the body reproduces the header's committed execution
root is a connect-time check, dispositioned in §4 as reconstruct-failure → `ABORT_BODY_MISMATCH` (content-hash-valid
reads whose derived parent-body-relative roots do not match this header, or whose read object is the wrong one
because this block's `payloadRoot` missed): parked, not proven `BLOCK_FAILED_VALID`. Given a bound
body, this event MUST: record `nTx`; then, if the block's whole
ancestry has data, propagate the cumulative transaction count and admit the block together with every body-first
descendant parked waiting on it; otherwise park the block under its still-data-less parent, to be admitted when
the gap fills. ✓ `connect_tip_latch_independence_tests::body_mismatch_parks_not_condemns`, `csm_reconstruct_fail_tests::the_park_times_reconsider_matrix_under_both_sweep_settings`, `reorg_sim_tests::a_spurious_matured_slots_body_is_refused_at_receipt_and_cannot_strand_the_child`.

**disconnect (`DisconnectTip` → sink `OnDisconnect`).** Every disconnect failure is local-fault: the block was
already validated when it connected, so no disconnect outcome is ever a consensus verdict, and none MUST condemn a
block or punish a peer. The sink maps any non-OK commit result to `ENGINE_POISONED`. The one exception, a null
parent returning `REJECT_INVALID`, is unreachable: `DisconnectTip` never disconnects genesis (it asserts a parent),
and the outcome is a halt regardless. A missing bridge-rewind snapshot (a reorg deeper than
the snapshot depth, or across a restart) MUST be recovered by rebuilding the bridge to the *parent* — fail-closed
against the parent's committed `bridgeRoot` — or, if that cannot reproduce it, `ENGINE_POISONED`. `DisconnectTip`
returning failure MUST raise a fatal error and halt after recovering durable state to its last checkpoint. ✓ `connect_tristate_tests::disconnect_failure_is_fatal`, `invalid_block_tests::disconnect_failure_during_invalidate_is_fatal_not_silent`, `state_mismatch_poisoned_tests::revert_failure_is_engine_poisoned_not_reject_invalid`.

**invalidate (`InvalidateBlock`).** First refuses to invalidate a block at or below the finality floor (that
history is anchor-final; invalidating it would wedge the node — the manual analogue of the reorg refusal of
invariant 9). It then stamps the target block `BLOCK_FAILED_VALID` durable-first, before moving the tip, records
the best-invalid tip, and disconnects the now-failed tip itself, down to the nearest non-failed ancestor,
re-admitting the exposed fork candidates via the door (`TryAddBlockIndexCandidate`). The descendant subtree is
also marked `BLOCK_FAILED_VALID` (this is the pass that condemns already-indexed descendants), but only in memory,
after the disconnect; the descendants' durability is re-derived on restart from the persisted parent's failed
status (§6), not written per descendant here. The durable-first-before-tip guarantee is therefore the target's
alone. It MUST NOT re-activate; per §2 the caller (the RPC wrapper) then runs `ActivateBestChain` to
re-find the next-best chain (§4's `INVALID` action, and the invariant-11 ineligibility carve-out). The disconnect
is `InvalidateBlock`'s, not `ActivateBestChain`'s. ✓ `csm_reorg_tests::finality_floor_refuses_invalidateblock_at_or_below`, `csm_reorg_tests::finality_floor_allows_invalidateblock_above`, `node_context_tests::invalidateblock_under_failed_mark_write_halts_before_disconnect`.

**reconsider (`ReconsiderBlock`).** MUST clear `BLOCK_FAILED_VALID` from the target, its subtree, and its failed
ancestors (a `reconsiderblock` un-fails the whole failed lineage, matching upstream's `ResetBlockFailureFlags`),
and re-admit the newly eligible blocks as candidates. It also erases the reconsidered subtree and ancestry from
`m_reconstruct_failed`, the one path that clears that session set, so a `BODY_MISMATCH`-parked block (which
carries no FAILED bit, and which nothing else un-parks) gets a fresh connect attempt, typically after the
operator re-fetched a torn body. Like `invalidate`, it MUST NOT be relied on to re-activate. ✓ `csm_candidate_tests::reconsider_descendant_clears_failed_ancestors`, `csm_candidate_tests::reconsider_restores_invalidated_chain`, `csm_candidate_tests::reconsider_unknown_and_noop`.

---

## 5. Invariants

The following MUST hold in every quiescent state: every state outside an in-flight commit or disconnect
(§7), and every state after restart recovery has completed (§6, §6a). They are not required to hold at the
intermediate durable points within a commit: the ordered writes of §7 pass transiently through
crash-reachable states in which, for example, the checkpointed coin-state root is one block ahead of the
committed tip pointer (a C4→C5 crash window). Recovery reconciles every such state back to a quiescent one
before the node serves (§6a); an implementation that leaves a quiescent state violating any invariant is
non-conforming even if the mappings in §4 are satisfied. ✓ `reorg_sim_tests::chaos_random_reorg_sequences_hold_the_invariants` (via `CheckBlockIndex`), `state_mismatch_poisoned_tests::disconnect_state_mismatch_recovers_coin_state_before_the_halt`.

1. **Candidate completeness.** Every block that is fully connectable (own body and whole ancestry to genesis
   bodied), available (covered, and parked neither as reconstruct-failed nor coverage-stalled), forking at or
   above the finality floor (invariant 9), and carrying at least as much work as the active tip MUST be in the
   candidate set. A block failing any of these (a body-less ancestor, uncovered, reconstruct-parked,
   coverage-stalled, or below the floor) is legitimately absent; `CheckBlockIndex` exempts exactly those cases.
   The demand is only that no available, connectable, ≥-tip block is silently missing, which would stall fork
   choice. ✓ `reorg_sim_tests::chaos_random_reorg_sequences_hold_the_invariants` (via `CheckBlockIndex`).
2. **Best-chain tip.** The active tip MUST be the chain of maximum cumulative work among chains that are fully
   bodied, not failed, covered, and above the finality floor. Here "covered" is latched at connect: coverage
   is a forward gate (invariant 7), so a block that connected while covered counts as covered for this invariant
   thereafter, even if the aggregate's live verdict later flaps to uncovered. Coverage withholds extending past
   the covered prefix (the deferred halt, §4 `ABORT_UNCOVERED`); it never retreats an already-connected tip, so an
   uncovered-live tip that connected covered does not violate this invariant. ✓ `reorg_sim_tests::chaos_random_reorg_sequences_hold_the_invariants`.
3. **Engine tracks tip.** The durable coin-state root MUST equal the active tip's committed `stateRoot`. ✓ `reorg_sim_tests::chaos_random_reorg_sequences_hold_the_invariants`.
4. **No tip on a failed subtree.** The active tip MUST NOT lie within a `BLOCK_FAILED_VALID` subtree. ✓ `reorg_sim_tests::chaos_random_reorg_sequences_hold_the_invariants` (via `CheckBlockIndex`).
5. **Connectability gate.** A block MUST NOT be *connected* while any ancestor is not connectable. (Candidate
   membership is not gated on ancestry connectability; the normal admission door does gate the block's own
   body, and re-add paths may bypass even that; see §1c.) ✓ `sink_reconnect_tests::has_connectable_body_guard`, `csm_findmostwork_tests::skips_bodyless_ancestor_then_connects_when_data_arrives`, `csm_findmostwork_tests::counted_bodyless_parent_strands_grandchild_then_readmits_when_body_arrives`.
6. **Cumulative-count integrity.** A block's cumulative transaction count MUST be either unset or exactly the
   sum of its own and its parent's counts. A stale value indicates upstream corruption of the count and MUST be
   handled as a local integrity fault (§3 local-fault): the implementation MUST halt and MUST NOT condemn the
   block or punish a peer. This implementation enforces it with a consistency assertion (an abort; assertions are
   on in production), which is a fail-fast halt, never a block verdict. ✓ `csm_manager_tests::cumulative_count_consistency_holds_and_catches_each_corrupt_shape` (predicate `CumulativeCountIsConsistent`, `chainstate_manager.hpp`).
7. **Availability is not a verdict.** Coverage and body availability MAY transition available→unavailable and
   back. A transition to unavailable MUST NOT condemn a block. ✓ `csm_coverage_gate_tests::a_stalled_leaf_is_re_admitted_on_a_plain_activation_when_coverage_returns`, `gbt_submit_realpow_tests::a_counted_bodyless_block_is_dropped_by_selection_never_condemned`.
8. **Bridge as derived cache.** The bridge reserve is a function of the active chain: it MUST rewind when a
   crediting block leaves the active chain, re-apply when it returns, and be reconstructable from the chain on
   restart. ✓ `node_context_tests::a_reorg_after_snapshot_exhaustion_rebuilds_the_bridge_once_not_per_block`, `node_context_tests::a_full_node_reorg_past_bridge_retention_rebuilds_and_keeps_coin_spendable`, `node_context_tests::a_deep_reorg_rebuild_primes_a_bounded_suffix_not_the_full_height`.
9. **Finality floor.** A reorganization whose fork point is at or below the anchored finality floor MUST be
   refused, even if the competing chain carries more work. The best valid chain forking above the floor MUST
   still be adopted. ✓ `csm_reorg_tests::finality_floor_refuses_subfloor_reorg`, `csm_reorg_tests::finality_floor_refusal_still_adopts_the_best_above_floor_chain`, `csm_reorg_tests::finality_floor_below_tip_allows_forward_progress`.
10. **Order independence (distinct work).** For a set of inputs whose fully-connectable chains carry pairwise
    distinct cumulative work, the settled tip MUST be independent of the order in which blocks, headers, and
    bodies arrive. Chains of equal cumulative work are exempt: they resolve first-seen (invariant 11), so
    which equal-work chain settles is a function of arrival order, not of work alone, and two nodes seeing the
    same equal-work chains in different orders MAY settle on different tips. Restart convergence is a separate,
    stronger guarantee that holds unconditionally: recovery reloads the persisted tip (§6) and stickiness
    rejects equal-work siblings, so a node re-settles on the exact tip it held before restart. ✓ `reorg_sim_tests::bounded_exhaustive_arrival_orderings_all_converge_to_the_heaviest_valid_tip`, `reorg_sim_tests::chaos_headers_first_arrival_orderings_converge_to_the_heaviest_bodied_chain`.
11. **Equal-work stickiness — among eligible candidates, while the tip stays eligible.** *Eligible* here means
    fully bodied, not failed, and above the finality floor: the invariant-2 predicate minus coverage.
    Coverage is excluded because it is a forward gate (invariant 7), not a retroactive eligibility
    criterion, so a tip losing its live coverage does not become ineligible and does not trigger the carve-out
    below (see invariant 2's latched-at-connect definition). While the current tip
    is eligible, the active tip MUST NOT switch to another eligible candidate carrying less than or equal
    cumulative work; a switch between eligible candidates requires strictly greater work. This makes
    fork choice deterministic under equal-work ties (first-seen wins) and, with §6, makes restart convergence
    hold. It is not a prohibition on required reorgs: when the current tip becomes ineligible — condemned by
    InvalidateBlock or otherwise marked into a `BLOCK_FAILED_VALID` subtree (invariants 2, 4) — the CSM MUST
    re-find the best remaining eligible chain per invariant 2 and adopt it, even if it carries strictly less
    work than the now-ineligible former tip. Coverage and body availability are handled by invariant 7, not
    here: losing coverage never retreats an already-connected tip, and a coverage flip encountered mid-reorg
    reconnects the prior tip (equal or greater work) rather than dropping to a lighter chain, so neither is a
    stickiness-violating switch. ✓ `csm_reorg_tests::equal_work_no_reorg`, `csm_reorg_tests::equal_work_tie_break_is_first_seen`, `csm_candidate_tests::competing_fork_activates_after_main_invalidation`.

---

## 6. Restart recovery

On restart the implementation MUST reconstruct the full block tree from durable storage and MUST restore each
block's persisted status verbatim. The following are required: ✓ `chain_persistence_graft_tests::rebuild_main_chain_from_substrate`, `persist_tests::full_field_survival`, `persist_tests::conditional_serialize_contract`.

- A block persisted at `BLOCK_VALID_SCRIPTS` MUST be restored at that level; recovery MUST NOT raise other
  blocks to it. Consequently a received-but-never-connected block MUST return below `BLOCK_VALID_SCRIPTS` and
  MUST NOT be served off-chain. ✓ `node_context_tests::restart_recovery_seeds_best_header`, `reorg_sim_tests::recovery_keeps_a_reconsidered_never_connected_block_below_scripts`.
- Durable `BLOCK_FAILED_VALID` marks MUST be restored (re-deriving descendant marks from the persisted fork
  root), so a condemned chain remains condemned across restart. ✓ `persist_tests::failed_subtree_survives_reload`, `chain_persistence_graft_tests::an_off_main_failed_fork_and_its_clean_descendant_reload_failed_across_a_reopen`, `chain_persistence_graft_tests::reconsider_window_stale_failed_mark_does_not_refail_a_cleared_block`.
- All four in-memory side-band sets of §1b — `m_reconstruct_failed`, `m_coverage_stalled`,
  `m_blocks_unlinked`, and `m_counted_bodyless_strand` — are unserialized maps of live block-index pointers;
  they MUST start empty on restart and MUST NOT be assumed to survive it (nor may pending payloads or header-only
  blocks with no durable body). Recovery does not rebuild the two body-first-orphan sets (`m_blocks_unlinked`,
  `m_counted_bodyless_strand`), and correctness MUST NOT depend on their being rebuilt: candidate re-seeding
  scans every non-failed leaf of the reconstructed tree, and `select` (`FindMostWorkCandidate`) independently
  withholds any candidate whose ancestry still lacks a durable body (the missing-data ancestry walk, §1c). A
  durable body-first orphan reloaded from disk (a bodied block above a still-body-less parent) is therefore held
  back at selection without any parked entry, and is admitted once the parent's body arrives, which repopulates
  the two orphan sets through the ordinary `receive body` path and through `FindMostWorkCandidate`'s re-park
  during selection, exactly as in a fresh run. Any block whose situation cannot
  yet be resolved MUST be re-evaluated from scratch. ⚠ No test shows that the four sets start empty. The re-seeding and ancestry-withholding behavior is covered by `chain_persistence_graft_tests::a_valid_heavier_off_main_branch_is_materialized_on_restart`, `csm_findmostwork_tests::skips_bodyless_ancestor_then_connects_when_data_arrives` and `csm_findmostwork_tests::counted_bodyless_parent_strands_grandchild_then_readmits_when_body_arrives`.
- The bridge state MUST be reconstructable from the recovered active chain; a stale or missing derived bridge
  file MUST NOT be fatal. ✓ the `node_context_tests` bridge-rebuild cases cited at invariant 8; `bridge_state_tests::absent_snapshot_is_genesis_not_a_failure`, `bridge_state_tests::truncated_snapshot_does_not_half_load`, `bridge_state_tests::corrupted_reg_words_section_is_refused_on_reopen`, `bridge_state_tests::reg_words_count_or_trailing_corruption_is_refused_on_reopen`.
- The implementation MUST reload the committed tip pointer (the durable pointer written in the C5 batch, §7)
  as the starting active tip, and MUST reconcile the coin state to it per §6a. Invariant 10's
  restart-convergence guarantee depends on this reload: a node re-settles on the exact tip it committed. ✓ `state_recovery_tests::in_sync`, `state_recovery_tests::absent_tip_with_committed_index_is_not_fresh`, `state_recovery_tests::truly_empty_datadir_is_fresh`, `state_recovery_tests::behind_by_one`, `state_recovery_tests::ahead_by_one`, `body_store_tests::close_sync_fault_restart_preserves_the_committed_body`.
- A restored committed tip that lies within a `BLOCK_FAILED_VALID` subtree MUST be rolled back. The
  invalidate ordering (§4a: the target's FAILED mark is durable before the disconnect completes, the subtree is
  in memory) makes a crash reachable in which the durable tip pointer still names a block inside a now-failed
  subtree. `FindMostWorkCandidate` only ever moves the tip toward more work, so it will not roll a
  heavier-but-failed tip back on its own; the startup activation MUST therefore explicitly disconnect the failed
  tip down to the nearest non-failed ancestor (reconciling the coin state per §6a's disconnect direction, and
  re-admitting that ancestor via the §1c bypass "the parent after a FAILED-tip rollback"), completing the
  interrupted invalidate. Without this, invariant 4 is violated in a quiescent post-recovery state. In steady
  state (no interrupted invalidate) this is a no-op. ✓ `node_context_tests::a_crash_after_the_durable_invalidate_mark_still_rolls_back_and_stays_failed`, `node_context_tests::crash_mid_invalidate_restart_resurrects_the_rolled_back_tx`, `node_context_tests::an_invalidated_heavier_subtree_stays_invalid_and_is_not_re_adopted_after_restart`.
- After reconstruction the implementation MUST re-seed the candidate set and `m_best_header`, then activate the
  best chain (which performs the rollback above when needed). ✓ `node_context_tests::restart_recovery_seeds_best_header`.

---

## 6a. Recovering a partial commit

The §7 commit is not atomic across its steps; a crash can stop between any two. Recovery MUST reconcile the
durable state to a single quiescent point — the committed tip pointer written at C5, which is the
linearization point — by rolling the coin state either forward or back to it. The committed tip pointer is
authoritative; the coin-state checkpoint is reconciled to it, never the reverse. ✓ `state_recovery_tests::in_sync`, `state_recovery_tests::behind_by_one`, `state_recovery_tests::ahead_by_one`, `node/test/integration/crash_matrix_test`.

Recovery handles three cases, in this order. Only cases 2–3 consult a durable artifact (the coin-state
checkpoint root vs the committed tip, disambiguated by the connect-intent marker); case 1 (the orphan body) uses
no marker and is resolved by body-store integrity alone. All of this MUST be idempotent: running
recovery again on an already-reconciled datadir is a no-op (`RepairTail` finds no torn tail, `RecoverCoinState`
returns `IN_SYNC`), so a crash during recovery is itself recoverable by re-running it. ✓ `node/test/integration/crash_matrix_test`, `state_recovery_tests::in_sync`.

1. **Surplus / orphan body (any crash before C5).** The body is durable from C1 (or from the receipt-time write),
   but its index entry and tip pointer become durable only together at C5 (§7). A crash before C5 can leave a body
   on disk that no committed index entry references, including a crash in the C1→C2 window, before the
   connect-intent marker exists to name it. Recovery handles the two write outcomes differently:
   - **Torn trailing record** (a crash during the C1 write — magic present, content incomplete, or the
     content-hash fails): `RepairTail` truncates it and resets the body-store append point to the end of the last
     intact record.
   - **Complete unreferenced record** (C1 finished and fsync'd but C5 never landed; likewise the receipt-time body
     of a fork block that never won fork choice): it is retained. `ScanValidLength` counts it as a valid
     framed record, so the append point lands past it; it is neither overwritten nor garbage-collected. There
     is no scan of the body store against the index, and no unreferenced-body GC.

   No detection of a complete orphan is needed, and none is done: it is inert by construction, because no
   committed index entry references it and `RebuildBlockTreeFromSubstrate` ignores it. The connect-intent marker
   plays no part here; it exists only for the coin-state ±1 reconciliation of cases 2–3 (a C4→C5 concern), and a
   crash before C4 leaves the coin state at its last checkpoint (IN_SYNC), so a C1→C2 orphan needs no
   reconciliation. The cost is a rare, bounded disk artifact (one small body per such crash), reclaimed only by a
   reindex. The recovery guarantee is an inertness invariant (no surplus body is ever treated as a connected
   block), met whether the tail was truncated (torn) or retained (complete); it is not a MUST-drop obligation. ✓ `chain_persistence_graft_tests::an_uncommitted_orphan_record_is_ignored_by_the_rebuild`.

2. **Coin state one block ahead of the tip pointer (C4→C5 crash).** The checkpoint (C4) captured the child's
   root while the tip flip (C5) did not land, so the durable coin-state root is the child's while the committed
   tip is still the parent: the transient state that momentarily violates invariant 3. The connect-intent
   marker recorded at C2 names exactly this surplus block (the one at `tip.height + 1`). Recovery MUST roll
   back: revert that block's journal, require the reverted root equals the committed tip's `stateRoot`, and
   checkpoint. The block returns to not-yet-connected and re-connects normally on the following activation. ✓ `state_recovery_tests::ahead_by_one`, `state_recovery_tests::ahead_by_one_non_policy_sparse_rolls_back_the_exact_allocator`.

3. **Coin state one block behind the tip pointer (disconnect crash).** The symmetric case: the tip pointer moved
   but the coin-state checkpoint did not. Recovery MUST roll forward: re-apply the committed tip block's
   effects, require the result equals the committed tip's `stateRoot`, and checkpoint. This reads the tip block's
   own mutation journal (C2). The node keeps all block bodies and mutation journals; it has no depth-`D` pruning
   path or reorg-depth cap. A missing journal is a local fault (`JOURNAL_MISSING` → `ENGINE_POISONED`, §4), not an
   expected result of reaching a retention horizon. The bridge-snapshot horizon is a separate depth
   (`kSnapshotDepth`). ✓ `state_recovery_tests::behind_by_one`, `state_recovery_tests::behind_by_one_non_policy_sparse_restores_the_exact_allocator`, `state_recovery_tests::process_crash_in_the_sparse_connect_windows_recovers_the_exact_allocator`.

If the coin-state root matches none of {in-sync, one-ahead-of, one-behind} the committed tip, the state is
outside the ±1 crash model — recovery MUST fail closed (a clean startup failure), never reconcile to a guessed
root. After a roll-forward or roll-back repair — not after every unclean shutdown — the implementation MUST
run a deep coin-state consistency check before serving; a device-durability tear (a lying fsync) is detected
there and the derived state is reindexed, never repaired in place or served. An unclean shutdown that lands
in-sync (no ±1 repair needed) does not trigger this fsck, which is why §3's residual window exists: a
checksum-preserving corruption present in that in-sync window is caught only by `-checkstatedb`. ✓ `state_recovery_tests::last_resort`, `state_recovery_tests::torn_parent_refuses_before_rollforward_replay`, `state_recovery_tests::torn_parent_deep_fsck_read_fault_refuses`, `state_recovery_tests::body_repair_refuses_when_a_committed_index_entry_cannot_decode`, `state_recovery_tests::body_repair_refuses_on_iterator_read_failure`.

The connect-intent marker MUST be cleared once recovery reaches a quiescent state, so a subsequent clean restart
does not re-interpret a stale marker. The code calls this the *pending-connect* marker. ✓ `state_recovery_tests::a_cleared_marker_makes_the_next_clean_recovery_in_sync`.

---

## 7. Commit protocol

`BlockCommit::Connect` MUST perform the durable writes in the execution order below (body → apply → journal →
checkpoint → pointer). The `C`-numbers are role labels, not a sequence: in particular C3 (apply) runs before
C2 (journal), because the journal is the output of `Apply` (it is not known until the coin state has allocated
its indices). If the process stops between any two steps, the resulting durable state MUST be reconcilable to the
committed tip pointer by §6a; the ordering exists so that every crash-reachable state is one of §6a's
three decidable cases. ✓ `node/test/integration/crash_matrix_test` (crash points on the step boundaries: `c1_done`, `c2_journal`, `c2_done`, `engine_commit_pre`, `engine_commit_post`, `c5_pre`, `c5_post`, `d4_pre`, `d4_post`, among 15 labels); `ci/crash_seam_lint.sh` requires every label to be referenced by test code.

```
C1  write the body durably (blk*.dat, fsync)                       — BODY_WRITE_FAIL on failure;
      OR reuse the prewritten receipt-time position (no re-write)      body-on-receipt path
C3  apply the transition → computed root + the mutation journal;   — the journal is Apply's output,
      require RootEq(computed, header.stateRoot)                       so C3 precedes C2
C2  write the journal durably (effects ‖ journal) + record the connect intent
C4  checkpoint the coin state durably
C5  one synced batch: index entry (at BLOCK_VALID_SCRIPTS) + tip pointer + erase the connect-intent
      marker   — the linearization point (committed + no-surplus as one atomic fact)
```

C2 serves recovery, not the connect itself: the journal is the revert-undo that rolls an ahead-by-one coin state
back (and whose forward effects roll a behind-by-one state forward), and the connect intent names the surplus
block so a C4→C5 crash is reconciled to the exact block to revert (§6a case 2).

Requirements:

- The index entry's persisted status MUST reflect `BLOCK_VALID_SCRIPTS`, and MUST become durable only at C5, so
  that any entry that reaches durable storage has passed every gate through C3 (which, per the order above,
  precedes C2/C4/C5). ✓ `reorg_sim_tests::recovery_keeps_a_reconsidered_never_connected_block_below_scripts`, `persist_tests::full_field_survival`.
- On any non-success return, this block's bridge operations MUST be unwound before the call returns; the tip
  MUST NOT be advanced. ✓ `bridge_unwind_tests::a_block_refused_on_the_state_root_does_not_advance_the_bridge`, `bridge_unwind_tests::a_block_refused_on_the_bridge_root_does_not_advance_the_bridge`, `bridge_unwind_tests::a_ramp_release_is_rejected_at_connect_before_any_apply`.
- Disconnect MUST reverse the transition (revert the coin state, require the reverted root equals the parent's
  `stateRoot`, checkpoint, flip the tip pointer) with the same recoverability guarantee. ✓ `state_mismatch_poisoned_tests::disconnect_revert_to_a_wrong_root_is_state_mismatch`, `state_mismatch_poisoned_tests::disconnect_state_mismatch_recovers_coin_state_before_the_halt`, `node/test/integration/crash_matrix_test`.

---

## 8. Design rule: one authority per verdict

Each disposition verdict — connectability, coverage, prover result, condemn-versus-park — MUST have a single
authority. An implementation MUST NOT decide the same verdict independently in more than one place: divergent
copies of a decision rule will drift. New behavior MUST extend the existing authority for a verdict rather than
introduce a second. ⚠ Not enforced by a test or CI gate.

The admission verdict has one authority, reached through a chain. Four sites produce `AdmissionVerdict` values;
only one decides it:

- `ChainstateManager::AdmissionVerdictFor` — memoizer: cache hit → MATCH, no sink → MATCH, else delegate.
- `CoinStateCommitSink::VerifyRootsForAdmission` — forwarder: calls the admission verifier; unwired → MATCH.
- `NodeContext::VerifyBlockRootsForAdmission` — the classifier, the only site deriving a verdict from facts.
- `state_commit_sink.hpp`'s virtual default — returns MATCH.

The verifier is wired in `node_context.cpp` (`SetAdmissionVerifier`, a lambda onto
`VerifyBlockRootsForAdmission`). The memoizer, the forwarder and the interface default only return a cached or
default value or pass the call through; none of them derives a verdict.
