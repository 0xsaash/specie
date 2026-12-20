# `specie_fold_prove_bundle` turns any caught panic into permanent halt code 15, but the node spec classifies a caught panic as transient (re-issue), and an uncaught panic in the same daemon is retried

**Severity**: Info
**Impact**: No verdict disagreement and no condemnation of a block. A panic inside the stateless fold, including one from a transient cause, stops the node's aggregate producer at that height (`DriveResult::Halted`). The node spec says such a panic must be retried. A panic that escapes the catch kills the daemon, and the node then retries it. The class a failure gets therefore depends on where in the daemon the panic happens, not on what it means. Coverage for node-valid blocks can stall on a producer that a retry would have unblocked.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/abi.rs:601-665` (`specie_fold_prove_bundle`, line 654); `prover/fold/specie-fold/src/fold_rc.rs:77-112`; `node/src/consensus/fold/stateless_fold.hpp:49-59` (`ClassifyFold`); `node/src/consensus/fold/producer_driver.cpp:67-92`; `node/src/consensus/fold/prover_client.cpp:687-709` (`ProveBundle`); `node/specs/FOLD-PRODUCER-STATE-MACHINE.md` §3 (line 99); `prover/fold/docs/fold-prover-interface.md` §6.1 (lines 275, 282)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#node-prover-trust-boundary-and-build-agreement/linked-code-and-abi-agreement/abi-failure-semantics-preserve-verdicts` (line 203)
**Violates security property:** `security-properties.md#node-prover-trust-boundary-and-build-agreement/linked-code-and-abi-agreement/abi-failure-semantics-preserve-verdicts` (line 203): "panics or exceptions crossing the C ABI or the daemon protocol, map to the same verdict class on both sides". The bearing on the main property is the in-scope completeness outcome "halting coverage".
**In scope of audit?** Yes, as an ABI failure-class mismatch whose outcome is a coverage halt. It is not a block-verdict disagreement.

## Description

The node's producer spec defines three dispositions for a `FOLD` result (`node/specs/FOLD-PRODUCER-STATE-MACHINE.md` §3):

> 2. **Retriable, non-consensus (rc < 0).** ... *transient* (daemon unavailable, **caught panic**, resource failure): the node MUST re-issue `FOLD` with identical arguments.
> 1. **Permanent (rc > 0).** ... The node MUST halt production visibly (HALTED, §5) ...

The Rust entry `specie_fold_prove_bundle` (`abi.rs:633-654`) wraps the whole fold in `catch_unwind`. It maps a caught panic to `FoldFailReason::ProveFailedDeterministic.signed_rc()`, which is **15**, a positive code. `ClassifyFold` maps every `rc > 0` to `Permanent`, and `DriveToTarget` returns `DriveResult::Halted` (`producer_driver.cpp:91-92`). So a caught panic halts instead of being re-issued.

The prover's own interface doc (§6.1) lists -11 `ProveFailedTransient` as "reserved for a transient resource failure; not currently produced". In fact the code does produce it, for plonky2 `TooManyPermArgFailures` (`fold_core.rs:654-658`, `fold_rc.rs:128-140`). The doc says nothing about panics. The two specifications disagree, and the code follows neither consistently:
- A panic **inside** the catch (any panic in `fold_stateless`, for example in witness generation, in a rayon worker joined back, or in a vendored-gadget edge case) gives 15, Permanent, Halt.
- A panic **outside** it, in the pre-catch part of `specie_fold_prove_bundle` or in the daemon's `serve` loop, cannot unwind through `extern "C"`. It aborts `specie-proverd`. The node's `RequestResilient` fails, `ProveBundle` calls `RestartOwnedDaemon` and returns `PRODUCER_UNAVAILABLE` (-1), Transient, so the request is re-issued.

The same root cause therefore lands in opposite classes depending on where the panic happens. Spec #foldif-failure-code-sign gives the intent: "a positive one is a disagreement that sending the same inputs again cannot fix". A panic is not shown to be such a disagreement.

The in-process sibling entries treat panics differently again. `specie_accept_batch_release_stateless` maps a caught panic to -3 ("a local verifier fault (negative), never a positive submitter-fault reject", `abi.rs:735-737`). The node maps that to VerifierUnavailable.

## Attack Scenario and Steps

There is no attacker-driven path shown:
1. A node runs `-prove`. While folding a node-valid block, the daemon hits a panic with a transient cause, for example a rayon or thread-spawn failure under memory pressure, which panics rather than aborting.
2. `specie_fold_prove_bundle` returns 15. The node classifies it Permanent and halts its producer at that height (HALTED), as the spec requires for real disagreements.
3. Had the same panic escaped the catch, the daemon would have died and been restarted, and the fold re-issued and likely succeeded.
4. Coverage for the block now depends on another producer or on operator action. Spec §3 says no block is condemned, so there is no verdict split, only a coverage stall.

**Attack Requirements and Assumptions:**
- A panic reachable during an honest fold. A deterministic panic would recur on retry, and halting would then be the better outcome. So the question is whether panics are classed as the node spec says or as the prover code does. The spec and code need to agree.

## Impact on Users

A `-prove` node can stop producing aggregates on a one-off panic and needs operator intervention, contrary to its own spec. On a network with few producers this delays `rule:aggproof` coverage, so node-valid blocks are not attested and cannot activate. This is the "halting coverage" completeness outcome. No funds or state are affected.

## Technical Details / Code Analysis

`prover/fold/specie-fold/src/abi.rs:633-655`:
```rust
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<Vec<u8>, i32> {
        ...
        match prover.fold_stateless(prev_proof.as_ref(), hdr_arr, body_slice, &wb, load_class as usize) {
            Ok(agg) => Ok(encode_aggregate(&agg)),
            Err(reason) => Err(reason.signed_rc()),
        }
    }));
    let encoded = match result {
        Ok(Ok(bytes)) => bytes,
        Ok(Err(rc)) => return rc,
        Err(_) => return FoldFailReason::ProveFailedDeterministic.signed_rc(),   // 15
    };
```
`prover/fold/specie-fold/src/fold_rc.rs:101`: `FoldFailReason::ProveFailedDeterministic => 15,`

`node/src/consensus/fold/stateless_fold.hpp:52-59`:
```cpp
inline FoldDisposition ClassifyFold(int32_t rc) {
  if (rc == kFoldSuccess) return FoldDisposition::Success;
  if (rc > 0) return FoldDisposition::Permanent;
  if (rc == kFoldBundleDecode) return FoldDisposition::BundleDecode;
  return FoldDisposition::Transient;
}
```
`node/src/consensus/fold/producer_driver.cpp:91-92`: `case FoldDisposition::Permanent: return DriveResult::Halted;`

`node/src/consensus/fold/prover_client.cpp:700-705` (daemon died, so transient):
```cpp
  if (!RequestResilient(m_sock, m_sock_path, p, rc, &out_agg, false, &timed_out)) {
    if (timed_out || IsOwnedDaemonDead())
      RestartOwnedDaemon(recovery_deadline);
    return PRODUCER_UNAVAILABLE;   // -1
  }
```

## Reproduction

None run (no toolchain). Fault injection: under the `fault-injection` feature, add a one-shot `panic!()` at the top of `FoldCore::fold`. On regtest with `-prove`, mine past `AGG_LAG`. Expect the producer state HALTED (rc 15) at the first folded height and no retry. Then move the panic before the `catch_unwind` in `specie_fold_prove_bundle`. Expect a daemon abort, a restart, and coverage continuing once the one-shot panic has fired.

## Recommendations

- Decide on one class for a caught panic and write it in both specs. If panics count as transient, as the node spec says, map the caught-panic arm to -11 `ProveFailedTransient` and let the node's re-issue limit catch a deterministic panic. If they count as permanent, change `FOLD-PRODUCER-STATE-MACHINE.md` §3 and treat a daemon abort the same way.
- Update `fold-prover-interface.md` §6.1: -11 is currently produced, for permutation-argument retry exhaustion.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
