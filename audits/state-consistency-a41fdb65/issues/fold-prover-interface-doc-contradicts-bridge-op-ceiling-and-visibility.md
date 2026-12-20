# The fold prover interface, which the bundle codec calls normative, still says one bridge op per block checked against parent roots, while code and the node spec use up to 32 ops on running roots

**Severity**: Info
**Impact**: Two normative documents give contradictory state-transition rules for blocks with bridge operations. An implementer following `fold-prover-interface.md` §4/§5 would build a fold, precheck or witness builder that refuses multi-op blocks or checks later ops against parent roots. That component would then attest, or refuse, a different transition from the one native connect derives.
**Validation Status**: Plausible
**Location**: `prover/fold/docs/fold-prover-interface.md` §4 (lines 78-90), §5 (lines 104-116), §5.3 size budget (line 139) versus §5.3 bundle grammar (lines 194-197); `prover/fold/specie-fold/src/bundle.rs:5` (declares the doc normative); `prover/fold/specie-fold/src/fold_core.rs:964-1080` (`precheck_sequential_bridge_witness`); `node/src/chainstate/bridge_state.cpp:741-745`; `node/src/consensus/bridge_op_ceiling.hpp`
**Found by agent:** sub-property-auditor, batch = security-properties.md#determinism-and-replay-equivalence/multiple-implementations-of-one-transition-agree
**Violates security property:** `security-properties.md#determinism-and-replay-equivalence/multiple-implementations-of-one-transition-agree/spec-documents-agree-on-state-rules` (also `.../native-and-fold-bridge-semantics`)
**In scope of audit?** Yes. The property paragraph puts disagreement between implementations or code paths of one rule in scope, and the sub-property asks that conflicting spec statements be resolved to one rule.

## Description

The sub-property requires that "conflicting statements across spec, design and interface documents (bridge operations per block, intra-block visibility, ...) are resolved to one rule that all implementations follow."

The code follows one rule consistently. Native connect, the Rust validity crate and the fold all allow up to `MAX_BRIDGE_PROOFS = 32` bridge operations per block. All three apply them sequentially against running registry and nullifier roots, so a registration or lock earlier in the block is visible to later operations:

- C++ ceiling: `MAX_BRIDGE_PROOFS = 32` (`node/src/consensus/consensus_constants.h:87`) and `BridgeOpsWithinCeiling` (`bridge_op_ceiling.hpp`).
- C++ visibility: `bridge_state.cpp:741-745`: "Releases apply to the running trees, after this block's registrations and locks, so a lock earlier in the block can fund a release."
- Rust ceiling: `registry_w24.rs:28` `MAX_BRIDGE_PROOFS: u32 = 32`. The bundle decoder accepts flag 2 with a count of 2..=32 (`bundle.rs:572-583`).
- Rust visibility: `precheck_sequential_bridge_witness` threads `cur_reg` / `cur_null` through every lock, register and release (`fold_core.rs:991-1080`).
- `node/specs/FOLD-PRODUCER-STATE-MACHINE.md` §7c (spec-statements `#fp-7c-sequential-bridge-execution`) and `SPEC-COMPANION.md` §11 (`#sc-bridge-sequential-visibility`) describe the same rule.

`prover/fold/docs/fold-prover-interface.md` states the opposite rule in two places. It also contradicts itself:

```
fold-prover-interface.md:80-83
The fold verifies a bridge aggregate on every block. A block may contain at most one bridge
operation (`MAX_BRIDGE_PROOFS = 1`). The producer refuses a block with more, and the circuit cannot
prove one, ...

fold-prover-interface.md:112-116
**Registry and nullifier roots.** Registry and nullifier paths prove against the roots of the
previous block, `registryRoot` and `nullifierRoot` at H−1, never against a root partway through the
block. A later bridge operation in a block therefore does not see an earlier one's update: a lock
cannot fund a release in the same block. With one bridge operation per block this follows
automatically; the format fixes it as the rule.

fold-prover-interface.md:139   (MAX_BUNDLE_SIZE budget)
                + STREAM2_MAX_BYTES                                    one bridge operation (6102)

fold-prover-interface.md:194-196   (same document, bundle grammar)
- `bridge_flag` is 0, 1 or 2. ... with 2 a `count` from 2 to `MAX_BRIDGE_PROOFS` (32) and that many tagged
  witnesses follow, in block order.
```

The code treats this document as authoritative: `bundle.rs:5` says "The normative layout is prover/fold/docs/fold-prover-interface.md section 5.3". The node spec points to it for the bundle wire format and the daemon checks (FOLD-PRODUCER-STATE-MACHINE.md lines 20, 142, 408, 486). The spec-statements list already records the conflict (`#fpi-one-bridge-op-per-block`, `#fpi-reg-null-paths-against-parent-roots`), and it is unresolved in the target.

The code is consistent today, so no current component diverges. This is a specification gap: the document that defines the fold's contract gives a rule under which a lock-then-release block, or a 2..32-op block, is either unprovable or provable against different roots than native connect uses.

## Attack Scenario and Steps

No direct attack on the current code. The risk is a future or alternative implementation built from the interface doc:
1. A second fold or witness implementation (or a refactor of `precheck_sequential_bridge_witness`) follows §5 and checks every release's registry path against `registryRoot(H−1)`.
2. A miner publishes a block that registers chain X (or locks into X) and releases from X in the same block. That block is valid natively: `bridge_state.cpp` applies releases to the running trees.
3. That implementation rejects the block, or, if it uses parent roots throughout, attests a different post-state. Coverage for the chain stalls, or aggregates bind a transition the node did not derive.

**Attack Requirements and Assumptions:**
- Needs a component written or changed to follow the interface doc. The shipped components do not.

## Impact on Users

None today. The fragility is real: the doc labelled normative for the fold's wire format encodes a per-block bridge rule and an intra-block visibility rule that contradict native connect and the node spec.

## Technical Details / Code Analysis

See the Description for the quoted lines. Cross-checks that close the code side:
- The C++ ceiling and Rust ceiling are both 32. `MAX_RELEASE_BATCHES` is 4 in both (`consensus_constants.h:89`, `registry_w24.rs:30`). The batch count and `b_cnt` checks agree (`bridge_state.cpp:609-621`, `tx_wire.rs:536-545`).
- Both sides gate releases at `height > AGG_LAG` (`block_prescreen.hpp:40`, `bridge_state.cpp:608`, `block_transition.cpp:77`).

## Reproduction

None. This is a documentation and specification conflict, confirmed by reading the cited lines.

## Recommendations

Update `fold-prover-interface.md` §4, §5 ("Registry and nullifier roots") and the `MAX_BUNDLE_SIZE` budget line to the implemented rule: up to `MAX_BRIDGE_PROOFS = 32` ops, applied sequentially against running roots, with a stream-2 budget of `2 + 32 · STREAM2_OP_MAX_BYTES`. Add a conformance vector with a same-block register → lock → release sequence so that any implementation following a stale reading fails a KAT.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
