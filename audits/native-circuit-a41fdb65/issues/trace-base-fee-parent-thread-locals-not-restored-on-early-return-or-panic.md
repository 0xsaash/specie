# Thread-local trace base fee and parent triple are not reset on early-return or panic exits from block builds

**Severity**: Info
**Impact**: A block build that refuses or panics leaves its header base fee and parent (base fee, payload length, load) in the thread-local trace context, so that block's values carry over to the next block on the same thread. Today every production reader sets these values again before it reads them, so there is no current effect on consensus.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/prove.rs` (`FoldProver::try_build_block_with_batch_witnesses`, lines 1000-1150; `build_block_from_body_with_batch_witnesses`, lines 885-915), `prover/fold/specie-fold/src/fold_core.rs` (`FoldCore::fold`, lines 817-869), `prover/validity/src/air/block_tx24.rs` (`TRACE_BASE_FEE` / `TRACE_PARENT`, lines 1591-1601; readers at 2171, 2432, 3109)
**Found by agent:** sub-property-auditor, batch = `security-properties.md` → Soundness → No ambient context in consensus values → Ambient context is scoped per block and per thread
**Violates security property:** `security-properties.md#soundness-circuit-acceptance-implies-node-acceptance/no-ambient-context-in-consensus-values/ambient-context-is-scoped-per-block-and-per-thread`
**In scope of audit?** Yes

## Description

The sub-property says trace context set for one block "is reset on every exit, including panics caught at the C ABI or daemon boundary, so it never carries into another block". The prover keeps four kinds of trace context in thread-locals:

| Context | Thread-local | How production scopes it |
|---|---|---|
| Signing domain (network, fork id) | `signing_domain::TRACE_DOMAIN` | `TraceDomainGuard`, an RAII `Drop` guard (`prove.rs:101-116`) |
| Recorded slots | `block_tx24::TRACE_SLOTS` | `TraceSlotsGuard`, an RAII `Drop` guard (`prove.rs:245-250`) |
| Header base fee | `block_tx24::TRACE_BASE_FEE` | explicit `set_trace_base_fee` and a hand-written `restore()` closure |
| Parent triple (base fee, payload length, load) | `block_tx24::TRACE_PARENT` | explicit `set_trace_parent_triple` and a hand-written `restore()` closure |

The two guard-scoped values are reset on every exit, including unwinding. The base fee and parent triple are reset only where the code calls `restore()` by hand:

1. **Early returns in the stateful producer path.** `try_build_block_with_batch_witnesses` sets both values at `prove.rs:1000-1002`. Between there and the first `restore()` at `:1142-1150` there are 21 `return { fold_reject_at(line!()); None }` exits that do not call `restore()`: lines 1011, 1018, 1035, 1038, 1044, 1051, 1055, 1061, 1068, 1071, 1076, 1079, 1083, 1086, 1090, 1103, 1107, 1112, 1115, 1119 and 1123. They cover r_old desync, the bridge-op ceiling, lock credit overflow, registration, release batch count/coverage, chain id, vk commit, release proof verify, D_release suffix, statement digest, amount, fee floor, balance and nullifier. The caller `build_block_from_body_with_batch_witnesses` (`prove.rs:893-915`) restores the tree state (`restore_state(saved)`) on `None`, but not the thread-locals.
2. **Panics in either path.** `FoldCore::fold` (`fold_core.rs:819-869`) and `try_build_block_with_batch_witnesses` call `restore()` on their `Err` returns and on success. A panic between set and restore (in `build_trace_wots_from_witnesses`, `prove`, or the class wrap) unwinds past the closure. It is caught at `build_block_from_body_with_batch_witnesses` (`prove.rs:894`), at `specie_fold_prove` (`abi.rs:397`) or at `specie_fold_prove_bundle` (`abi.rs:637`). None of these resets the two thread-locals. The stateless bundle path does not poison the prover either, so the next call on the same thread goes ahead with the leaked values in place.

So after a refused or panicking build, the thread holds block N's header base fee and parent triple. The next block built on that thread starts with these values instead of the defaults or the values the caller had before.

### Why there is no current consensus effect

The positive argument closes at two further steps, neither of which is the scoping the sub-property names:

- **Every production reader sets the values first.** The readers are `build_from_witnesses` (`block_tx24.rs:2171` `trace_base_fee()`, `:2432` `trace_parent_triple()`) and the PI builder `public_inputs_fee_msgs_active_slots` (`:3109`). They are reached in production only from `FoldCore::fold` (sets at `fold_core.rs:819-821`) and `try_build_block_with_batch_witnesses` (sets at `prove.rs:1000-1002`), plus the bake-time sample builders in `pipeline.rs` (set at `:1392-1393` and `:1884-1885`). A grep for `build_trace_wots*`, `build_from_witnesses` and `public_inputs_fee_msgs*` outside tests and `testkit.rs` found no other production caller.
- **The constraints pin the values.** Even a stale read could not change what an accepted proof attests. The AIR prices fees from `PI_FEE`, and the fold welds `PI_FEE` to the header `baseFee` limbs (`canonicity.rs:920-927`). The AIR ties `PI_PARENT_*` to the `BFN_*` bits (`block_tx24.rs:3983-3986`), and the fold welds `PI_PARENT_*` to the inner aggregate's carried values or the genesis sentinel (`canonicity.rs:1159-1176`). A stale value can only make the honest trace unsatisfiable (`BlockTraceUnsatisfiable`, rc 17), which would be a completeness and liveness failure. That cannot happen today because of the first point.

This is a hint-quality finding: the "reset on every exit" step of the argument does not hold. Safety rests on the undocumented invariant "every reader sets before it reads". A future reader that relies on the previous value breaks that invariant: a new trace or PI builder, a re-ordered set, or a `?` added before the set. The failure modes are a halt-class `BlockTraceUnsatisfiable` on a node-valid block, or, if the value reaches an unwelded witness, a divergence that only the constraints catch.

## Attack Scenario and Steps

No attack reaches a consensus outcome today. Concrete leak scenario:

1. A producer node runs `specie_fold_prove` on a thread. It builds block N with header baseFee B_N and parent triple P_N.
2. Block N's body fails one of the release screens after line 1002, for example `verify_proof_against_vo` at `prove.rs:1083-1086` because a relayed batch proof is bad. `try_build_block_with_batch_witnesses` returns `None` at line 1086 without `restore()`.
3. The thread's `TRACE_BASE_FEE = B_N` and `TRACE_PARENT = P_N` persist. The caller sees rc 2 and the tree is restored.
4. The next build on that thread overwrites both values at lines 1000-1002 before reading them, so the leaked values are never observed.

**Attack Requirements and Assumptions:**
- The leak needs only a body that reaches line 1002 and then fails a screen, or any panic in trace building or proving.
- The leak becomes observable only if a reader is added, or the set is reordered, so that a read happens before the set on a thread that previously refused or panicked.

## Impact on Users

None today. The latent impact is a completeness halt (a node-valid block becomes unprovable, rc 17, coverage stalls) or a cross-block value in witness generation, if the "set before read" invariant is broken by a later change.

## Technical Details / Code Analysis

`prover/fold/specie-fold/src/prove.rs:998-1012`:
```rust
        let block_base_fee = specie_prover::header::Header::deserialize(header).base_fee;
        let prev_trace_bf = specie_prover::air::block_tx24::set_trace_base_fee(block_base_fee);
        let (p_bf, p_pl, p_ld) = *self.parent_triple.lock().unwrap();
        let prev_trace_parent = specie_prover::air::block_tx24::set_trace_parent_triple(p_bf, p_pl, p_ld);
        let (trace, _ro, _rn) = build_trace_wots_from_witnesses(
            &c, STATE_DEPTH, emission, &segs, &sigmas, &digits, &kps, n_real, &active, Some(&xw), &txfe,
            block_height, &witnesses, r_old, r_new,
        );
        if r_old != self.tree.root() {
            ...
            return { fold_reject_at(line!()); None };   // line 1011: no restore()
        }
```
20 more such returns follow, through line 1123. `restore` is defined only at `:1141-1144`:
```rust
        let restore = || {
            specie_prover::air::block_tx24::set_trace_base_fee(prev_trace_bf);
            specie_prover::air::block_tx24::set_trace_parent_triple(prev_trace_parent.0, prev_trace_parent.1, prev_trace_parent.2);
        };
```

`prover/fold/specie-fold/src/fold_core.rs:819-869` uses the same pattern. Its `restore()` calls sit only on the `check_trace` error, the three wrap errors and the fall-through, so a panic skips them.

Compare the guard used for the domain (`prove.rs:101-116`), which is reset on unwinding:
```rust
impl Drop for TraceDomainGuard {
    fn drop(&mut self) {
        specie_prover::signing_domain::set_trace_signing_domain(self.0);
    }
}
```

The leak is visible in test builds. `block_tx24.rs:4516-4517` (`sample_cache_pristine_for_test`) requires `trace_parent_triple() == (BASE_FEE_GENESIS, 0, 0) && trace_base_fee() == BASE_FEE_GENESIS`. After a leaked refusal on a test thread, the sample cache is silently bypassed.

## Reproduction

None. There is no toolchain in this container. Two unit tests would confirm the leak (under `test-seams`, on one thread):
1. Build a `FoldProver`, record `trace_parent_triple()` and the base fee (both defaults). Call `build_block_from_body_with_release_witnesses` with a body whose release witness fails `verify_proof_against_vo` (line 1086). Assert that `trace_parent_triple()` and `trace_base_fee()` still equal the recorded defaults. Expected today: the assertion fails, because the thread holds the block's header base fee and the prover's parent triple.
2. Fault-inject a panic inside `build_trace_wots_from_witnesses` (for example through an existing forge seam that trips an `assert!`). Call `specie_fold_prove_bundle`. Assert the same after rc `ProveFailedDeterministic`.

## Recommendations

Replace the manual `restore()` closures in `FoldCore::fold` and `try_build_block_with_batch_witnesses` with an RAII guard, for example `TraceFeeParentGuard::set(base_fee, (p_bf, p_pl, p_ld))` whose `Drop` restores both. This matches `TraceDomainGuard` and `TraceSlotsGuard`. Alternatively, pass the base fee and parent triple to `build_from_witnesses` and `public_inputs_fee_msgs_active_slots` as explicit arguments and remove the thread-locals, as the code already does for `base_fee` in `public_inputs_fee_msgs_active`. Add a test that a refused build and a panicking build both leave the thread-locals unchanged.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
