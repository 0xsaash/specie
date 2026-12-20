# The same parent-relative root or shape failure is condemned at receipt but only dropped at selection, so a block's FAILED flag depends on arrival order

**Severity**: Info
**Impact**: Whether a block whose `ringRoot`, `executionRoot` or matured-dependent capacity class is genuinely wrong ends up `BLOCK_FAILED_VALID` depends on whether its parent's body had arrived before its own. Two honest nodes, or one node before and after a reordering of deliveries, then disagree on the block's validity flag, on whether its descendants' headers are admitted, and on the best-header pointer and `getchaintips` status built from those flags.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` (`SubmitBlock` lines 2901-2939; `VerifyBlockRootsForAdmission` lines 3881-3937; `DeriveCheckedEffects` lines 3843-3879); `node/src/chainstate/chainstate_manager.cpp` (`FindMostWorkCandidate` lines 1282-1334, `AdmissionVerdictFor` lines 1272-1280, `MarkHeaderFailedOnStructuralReject` lines 568-579, `RecalculateBestHeader` lines 690-697, `AcceptBlockHeader` lines 91-138)
**Found by agent:** sub-property-auditor, batch = security-properties.md#block-index-validity-flags-and-invalidity-marking/single-verdict-authority
**Violates security property:** `security-properties.md#block-index-validity-flags-and-invalidity-marking/single-verdict-authority` (also bears on `#active-tip-and-best-header-selection/best-header-tracking`)
**In scope of audit?** Yes. Validity flags and best-header selection are listed derived state. CSM-STATE-MACHINE.md §8 requires one authority per condemn-versus-park verdict.

## Description

Three sites decide what happens to a block whose parent-relative roots (`ringRoot`, `executionRoot`, `baseFee`) or matured-count-dependent shape do not re-derive to its header. They give different polarities:

| Site | When it runs | Polarity on a genuine mismatch |
|---|---|---|
| `SubmitBlock` receipt check (lines 2905-2939) | only if `parent->HaveNumChainTxs()` at receipt | `MarkHeaderFailedOnStructuralReject` → `InvalidBlockFound` (durable `BLOCK_FAILED_VALID` on the block and its subtree if the header is indexed; RAM pre-index reject otherwise) |
| `VerifyBlockRootsForAdmission` via `FindMostWorkCandidate` (selection) | every activation, for every non-active candidate ancestry | `LIE` → pass-local skip; never memoized and never condemned (§1c: "a lying header, still only dropped") |
| `DeriveCheckedEffects` via `OnConnect` (connect) | backstop at connect | `PayloadOutcome::Mismatch` → `BODY_MISMATCH` → parked in `m_reconstruct_failed`, never condemned |

The receipt check is gated on the parent being counted. A block that arrives before its parent's body skips it:

```cpp
// node_context.cpp:2905-2939 (abridged)
if (parent->HaveNumChainTxs()) {
  ... if (h.baseFee != required) { MarkHeaderFailedOnStructuralReject(self_hash); return O::INVALID; }
}
if (parent->HaveNumChainTxs()) {
  if (!DeriveV9Transition(parent, height, bb, effects, ringRoot, execRoot, &io_err)) { ... MarkHeaderFailedOnStructuralReject(self_hash) ... }
  if (ringRoot != h.ringRoot) { ... MarkHeaderFailedOnStructuralReject(self_hash) ... }
  if (execRoot != h.executionRoot) { ... MarkHeaderFailedOnStructuralReject(self_hash) ... }
}
```

The block is then stored (`WriteBody`, `BLOCK_HAVE_DATA`) and parked in `m_blocks_unlinked`. When the parent's body arrives, `ReceivedBlockTransactions` admits it as a candidate. It is never resubmitted through `SubmitBlock`, because `known->nStatus & BLOCK_HAVE_DATA` returns `ALREADY_HAVE` at lines 2825 and 2891. From then on only the selection verdict sees it:

```cpp
// chainstate_manager.cpp:1305-1310
if (!fFailedChain && !fMissingData && !fUncovered && !fReconstructFailed && !fCoverageStalled
    && AdmissionVerdictFor(pindexTest) != specie::chainstate::AdmissionVerdict::MATCH) {
  skipped_deferred.insert(pindexNew);
  fDeferBranch = true;
  break;
}
```

`LIE` is never written to any flag. The same intrinsic fact about the block therefore produces `BLOCK_FAILED_VALID` on one node and an unflagged, permanently retained candidate on another.

This is separate from `receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies`. That issue concerns condemning an *honest* block because the receipt check reads unauthenticated ancestors. This one concerns a *genuinely invalid* block: it is condemned or not depending on arrival order, because the decision has two authorities whose rules differ.

## Attack Scenario and Steps

1. A miner with real proof of work mines block X on top of an honest block P, with a wrong `ringRoot` (or a matured section that makes `BlockCapacityClass` zero once matured outputs are counted). Its `payloadRoot` is correct.
2. To node A it sends P's body first, then X. `SubmitBlock` runs the receipt check, X fails it, and X is durably `BLOCK_FAILED_VALID` (header indexed by headers-first sync). X's descendants' headers are refused with `bad-prevblk`.
3. To node B it sends X's header and body before P's body. B stores X as a body-first orphan. When P's body arrives, X becomes a candidate. Every activation computes `LIE` and skips it. X never gets a FAILED flag.
4. The miner extends X's branch with more headers or bodies. On B, `AcceptBlockHeader` accepts them (the parent is not failed), `RecalculateBestHeader` can pick a header on X's branch as `m_best_header`, and `getchaintips` reports the branch as `valid-headers`/`headers-only` rather than `invalid`. On A, the branch is refused and reported `invalid`.

Neither node adopts X as its tip. The divergence is in validity flags, best header and header admission, not in coin state.

**Attack Requirements and Assumptions:**
- The attacker mines X with real proof of work (block X is otherwise worthless to them).
- The attacker controls delivery order to a peer, which any directly connected peer does.

## Impact on Users

Validity flags and the best-header pointer stop being a function of the block tree and become a function of delivery order. That violates the §8 single-authority rule the spec gives to stop exactly this drift. In practice the effect is limited to off-chain bookkeeping: header sync decisions, `getchaintips`/`getblockchaininfo` output and peer handling differ between nodes. There is also a liveness cost (out of scope here): the retained `LIE` candidate's ancestry is re-derived on every activation. No coin, bridge or history state diverges.

## Technical Details / Code Analysis

- Receipt site: `node/src/node/node_context.cpp:2905-2939`, quoted above. The bound-body structural checks at lines 2859-2878 (bridge ceiling, tx-after-bridge, release height, capacity class with zero matured, signatures) do not depend on the parent and run in both orders. Only the parent-relative checks are order-gated.
- Selection site: `VerifyBlockRootsForAdmission` (`node_context.cpp:3920-3935`) returns `V::LIE` on `DeriveV9Transition` failure without an IO error, on `ringRoot`/`execRoot` mismatch, and on `baseFee` mismatch. `AdmissionVerdictFor` (`chainstate_manager.cpp:1272-1280`) memoizes only `MATCH`.
- Connect site: `DeriveCheckedEffects` (`node_context.cpp:3856-3875`) returns `PO::Mismatch`. `OnConnect` maps that to `Result::BODY_MISMATCH` (`coin_state_commit_sink_graft.cpp`, `switch (m_payload_outcome)`), and `ConnectTip` parks the block (`chainstate_manager.cpp:797-802`).
- Spec: CSM-STATE-MACHINE.md §8 says "Each disposition verdict — connectability, coverage, prover result, condemn-versus-park — MUST have a single authority." §1c says a LIE block is "still only dropped". §4a (receive body) says the receive caller "rejects a mismatch as block-invalid". The spec itself specifies two polarities for one verdict.

## Reproduction

None (static reading; no compiler in this container). A unit test in the style of `csm_candidate_tests` or `node_context_tests` would confirm it: on regtest, build P and a child X with a wrong `ringRoot` and correct `payloadRoot`. (a) Submit P's block, then X's block, and assert `X->nStatus & BLOCK_FAILED_VALID`. (b) In a fresh node, accept P's header, submit X's block, then submit P's block, run `ActivateBestChain`, and assert X is not FAILED, is still in `DebugCandidateHashes()`, and that a header extending X is accepted by `AcceptBlockHeader`.

## Recommendations

Give the parent-relative verdict one authority. Either:
- condemn a `LIE` verdict from the selection-time classifier, which already authenticates ancestors before it returns `LIE`; or
- drop the receipt-time condemnation and let receipt only reject (no mark), as selection does.

Update §1c/§4a so the spec names one polarity.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
