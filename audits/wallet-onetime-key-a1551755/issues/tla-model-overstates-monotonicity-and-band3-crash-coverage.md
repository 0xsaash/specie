# The TLA+ model's "monotonic, no rollback" invariant is a state predicate, and Band-3 signing merges commit and emit (model-fidelity gap)

**Severity**: Info
**Impact**: No current exploit. The design paper reports TLC assurance for "monotonic epochs without rollback" and for commit-before-sign crash safety in both signing paths. The checked model establishes neither: the monotonicity invariant never compares successive states, and Band-3 evacuation has no crash point between commit and emit. A regression in either area would pass TLC while the paper still claims it is checked.
**Validation Status**: Plausible
**Location**: `formal/banded-xmss/BandedXMSS.tla:115-125` (`SignEvac`), `:319-323` (`MonotoneEpochNoRollback`), `formal/banded-xmss/BandedXMSS.cfg` (listed under `INVARIANTS`), `docs/papers/specie-banded-xmss.tex:529-533` and `:618-623`, `formal/banded-xmss/README.md`
**Found by agent:** sub-property-auditor, batch = security-properties.md line 221 (Formal and bounded models match the shipped code)
**Violates security property:** `security-properties.md#formal-and-bounded-models-match-the-shipped-code/tla-model-covers-the-shipped-signer-and-handoff-steps`
**In scope of audit?** Yes. The scope names `formal/banded-xmss/` "including whether they model the code that ships".

## Description
There are two independent fidelity gaps.

**1. `MonotoneEpochNoRollback` is a state predicate.** (`BandedXMSS.tla:319-323`)
```tla
MonotoneEpochNoRollback ==
  /\ \A i \in Inst: c[i] \in 0..Beta2
  /\ \A i \in Inst: epoch[i] \in 0..4
  /\ \A i \in Inst: mode[i] = "inactive" => c[i] = 0
  /\ \A i \in Inst: mode[i] = "active" => epoch[i] >= 1
```
It bounds the ranges of `c` and `epoch`. It never relates `c'` to `c` or `epoch'` to `epoch`, and the cfg lists it under `INVARIANTS`, not `PROPERTIES`. An action that lowered an active installation's cursor from 3 to 1, or an epoch from 2 to 1, satisfies it. The intact model happens to be monotone: `SignMonotonicCommit` sets `c' = ell+1` with `ell >= c`, `HandoffActivate` takes a max and requires `t.e > epoch`, and only the mutant `RollbackStore` lowers `c`. So TLC has never checked "no rollback"; it holds by construction of today's actions.

The paper still lists "monotonic epochs without rollback" among the seven safety invariants TLC verified (`specie-banded-xmss.tex:621-623`). The model's own `BindingPersistent` shows the authors know the temporal form `[][...]_vars`.

**2. `SignEvac` is one atomic commit-and-emit action.** (`BandedXMSS.tla:115-125`)
```tla
\* ----- SignEvac: unordered Band-3 draw, atomic commit+emit -----
SignEvac(i, ell, d) ==
  ...
  /\ U' = [U EXCEPT ![i] = @ \cup {ell}]
  /\ M' = [M EXCEPT ![i] = [@ EXCEPT ![ell] = d]]
  /\ emitted' = emitted \cup {<<ell, d>>}
```
The normal band is split into `SignMonotonicCommit` and `EmitSig` with a `Crash` in between. Band 3 has no pending state, so `Crash` (which requires `pendingLeaf # NoPend`) never fires between a recovery commit and its emission. `WriteAheadBarrier` is therefore trivial for Band 3.

The paper says "Both SignMonotonic and SignEvac follow the standard commit-before-sign ordering ... a crash after commit ... permits byte-identical replay" (`:529-533`).

The shipped code separates more steps:
- `BindOnceSigner::sign_recovery_leaf` commits the journal (`persist_records`: `bindings.dat.next`, then the installation head, then rename).
- It then signs (`sign_bound_recovery`).
- walletd writes `used.dat` (`PreparedSpend::recovery`), then broadcasts.

The verified-resumption logic (`recovery_use()` comparing journal coverage) exists precisely for crashes inside this window, and the model does not explore any of them.

Neither gap makes the shipped code unsafe today. Run 2026-12-20-1336 argued Band-3 crash safety directly from the code. The concern is assurance: the paper and README present TLC coverage that the model does not provide.

## Attack Scenario and Steps
There is no attacker scenario. The failure is a regression that the model would miss:
1. A future change makes handoff activation take `t.c` instead of `max(t.c, c)`, or adds a "reset after reclaim" action that lowers `c`.
2. TLC still reports `MonotoneEpochNoRollback` satisfied, because `c` stays within `0..Beta2`.
3. Similarly, a change that emits a recovery signature before the head is durable cannot be expressed in the model, so no mutant or invariant guards it.

**Attack Requirements and Assumptions:**
- None. This is a verification-coverage gap.

## Impact on Users
Readers of the paper and README may rely on model-checked guarantees that do not exist, and code changes in these two areas get no model-level regression check.

## Technical Details / Code Analysis
See the two snippets above. For contrast, `BindingPersistent` is the temporal form (`BandedXMSS.tla:315-317`):
```tla
BindingPersistent ==
  [][\A i \in Inst, ell \in Leaves:
       M[i][ell] \in Digests => M'[i][ell] = M[i][ell]]_vars
```
The shipped Band-3 path splits commit and sign. `wallet/core/src/recovery_sign.cpp:233-249`:
```cpp
  storage_failed_ = true;
  persist_records(next_bindings, next_leaves, coverage, blind_repeat);
  map_.swap(next_bindings);
  recovery_leaves_.swap(next_leaves);
  storage_failed_ = false;
  ...
    result.sigs.push_back(sign_bound_recovery(paths.at(addr)));
```

The model also differs from the code in other ways. These are noted for the record and are not separately filed:
- Activation is guarded by an epoch counter in the model. The code uses a pinned (source, transfer id) in the installation record (`installation.cpp:172-191`).
- Staging and retirement are one action in the model (`HandoffQuiesceRetire`), while the code stages, then re-validates the stage byte-for-byte at retirement.
- `MergeM` silently prefers the local digest on a conflicting import, where the code freezes the owner.

## Reproduction
None run (no Java/TLC in this container). To confirm gap 1, add a mutant action `LowerCursor(i) == mode[i]="active" /\ c[i] > 0 /\ c' = [c EXCEPT ![i] = c[i]-1] /\ UNCHANGED <<...>>`. TLC with `BandedXMSS.cfg` will report no violation of `MonotoneEpochNoRollback`. It may report `NoLeafReuse` at greater depth, which shows the named invariant is not what catches it.

## Recommendations
- Replace or supplement `MonotoneEpochNoRollback` with temporal properties `[][\A i: c'[i] >= c[i] /\ epoch'[i] >= epoch[i]]_vars` (excluding the mutant), listed under `PROPERTIES`.
- Split `SignEvac` into `SignEvacCommit` (sets `U`, `M` and a pending slot) and `EmitSig`, so `Crash` and `Replay` explore the Band-3 window. Add a mutant that emits before commit.
- Reword the paper's §sec:tlc sentence on monotonicity until the property is checked.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
