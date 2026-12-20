# The TLA+ model has no action for walletd's Tier-2 sole-device reclaim, a shipped second path to normal-band signing authority (model-fidelity gap)

**Severity**: Info
**Impact**: No new exploit. The TLC result for `SingleActiveNormalWriter` and `NoLeafReuse` says nothing about wallets that used `importmnemonic sole_device=true`. That shipped path makes a new installation a primary normal-band signer (`Reclaimed`) on a human assertion, while the old installation may still be alive. Yet the model and the paper present TLC as covering "offline resurrections" across the signer and handoff protocol.
**Validation Status**: Plausible
**Location**: `formal/banded-xmss/BandedXMSS.tla:209-224` (`HandoffActivate`, the only action that grants `mode = "active"`), `:263-271` (`EnterFirstRecovery`, grants only `rec_only`), `:301-302` (`SingleActiveNormalWriter`); `formal/banded-xmss/README.md`; `docs/papers/specie-banded-xmss.tex:600-623`; `wallet/walletd/src/wallet_restore.cpp:159-178, 289-311`; `wallet/walletd/src/installation.cpp:267-316` (`register_wallet_device` reclaim, `finish_wallet_reclaim`)
**Found by agent:** sub-property-auditor, batch = `security-properties.md` › "Formal and bounded models match the shipped code" › "TLA+ model covers the shipped signer and handoff steps" (label C)
**Violates security property:** `security-properties.md#formal-and-bounded-models-match-the-shipped-code/tla-model-covers-the-shipped-signer-and-handoff-steps`
**In scope of audit?** Yes. The scope names `formal/banded-xmss/` "including whether they model the code that ships".

## Description
In `BandedXMSS.tla` an installation can become `mode = "active"` (allowed to run `SignMonotonicCommit` over `Bnorm ∪ Beol`) in exactly two ways:

- `Init`: A starts active.
- `HandoffActivate`: requires a transfer `t` that the active source emitted while retiring itself (`HandoffQuiesceRetire`).

The only loss-recovery action, `EnterFirstRecovery`, sets `mode = "rec_only"`. That mode signs only `Brec` through `SignEvac`. The model's "offline resurrection of A" scenario (witness `NotResurface`) is therefore always A (active, `Bmono`) against B (rec_only, `Brec`), which band disjointness makes safe.

walletd ships a third transition that the model lacks. `importmnemonic` with `sole_device=true` on an installation that is not the registered primary runs a Tier-2 reclaim:
- `DeviceRegistration::Reclaim` → `scan_wallet` → `finish_wallet_reclaim` (`wallet_restore.cpp:289-311`).
- `finish_wallet_reclaim` rotates the installation salt and records `Reclaimed` (`installation.cpp:310`).
- `Reclaimed` counts as primary (`installation.cpp:267`) and gets the ordinary signer over the normal and end-of-life bands. There is no retirement proof from the previous primary.

The safety of this transition rests on:
- the user's `sole_device` assertion (`SECOND_DEVICE_UNCONFIRMED` text, `wallet_restore.cpp:170-176`);
- a chain-floor scan;
- the spec's +1024-leaf safety stride and cool-down (`specie-wallet-spec.tex:882-890`).

The design paper states that such assertions do not bound the old signer: "Chain-tip scans, cooldowns, and local 'sole device' assertions do not shrink Reach_A for an unconstrained monotonic signer" (`specie-banded-xmss.tex:260-266`). So if the old primary is resurrected after a reclaim, there are two installations with normal-band authority. `SingleActiveNormalWriter` is false by construction, and `NoLeafReuse` depends on the stride heuristic.

None of this is visible in the model, the README or §sec:tlc:
- The README describes the model as covering "the Banded XMSS signer and retire-before-export handoff protocol ... and offline resurrection of A after B enters recovery".
- The paper says TLC verifies that "no interleaved sequence of crashes, replays, passive backup imports, offline resurrections, or mid-handoff failures violates the state machine" and lists "at most one active normal writer" among the checked invariants (`:600-623`).

A reader of either would take the single-normal-writer result to cover every way the shipped wallet grants normal-band authority.

This complements `tla-model-overstates-monotonicity-and-band3-crash-coverage`, which covers the monotonicity invariant and the merged Band-3 commit/emit. That issue does not mention reclaim except as a hypothetical future action.

## Attack Scenario and Steps
There is no new attack. The code-level behaviour of Tier-2 reclaim is covered by existing issues: `sole-device-reclaim-ignores-foreign-writer-replicas-in-backup-folder`, `sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation`, `tier2-cool-down-shorter-than-mempool-expiry-and-quarantine-not-held`. The concern is assurance, which fails in two ways:

1. The user's phone (A) is lost and later found. Meanwhile the user ran `importmnemonic sole_device=true` on a laptop (B), which became `Reclaimed`. A comes back online and signs normally.
2. The model has no state in which A and B are both normal-band signers, so TLC has never explored this interleaving. A change to the reclaim stride, fence or cool-down gets no model-level regression check. In the mutant set, `no-first-loss-guard` covers only the `rec_only` analogue.

**Attack Requirements and Assumptions:**
- None. This is a model-correspondence gap.

## Impact on Users
The paper and README overstate what TLC establishes. Operators reading "at most one active normal writer" as model-checked may treat `sole_device=true` as safe whenever its prompts are satisfied. The design paper itself says the assertion behind it does not bound the old signer's reach.

## Technical Details / Code Analysis
Model, the only two writers of `mode` to `"active"` and `"rec_only"` (`BandedXMSS.tla`):
```tla
HandoffActivate(i, t) ==
  /\ t \in channel /\ t.has /\ t.to = i /\ alive[i] /\ prepared[i]
  /\ t.e > epoch[i]
  /\ mode[i] = "inactive"
  /\ mode'  = [mode EXCEPT ![i] = t.role]
  ...
EnterFirstRecovery(i) ==
  /\ alive[i] /\ mode[i] = "inactive"
  /\ (MUTANT = "no-first-loss-guard" \/ NoPriorRec)
  /\ mode' = [mode EXCEPT ![i] = "rec_only"]
```
Code, the Tier-2 reclaim that grants primary without a transfer (`wallet/walletd/src/wallet_restore.cpp:289-311`):
```cpp
  const auto registration = sole_device ? DeviceRegistration::Reclaim : DeviceRegistration::Open;
  if (!unlock_seed_wallet(w, unlock_seed, err, registration))
    return false;
  const bool reclaim = w.installation_device && w.installation_device->reclaiming;
  ...
    if (reclaim) {
      ...
      scan_wallet(w, true);
      ...
    }
    ...
    if (reclaim)
      finish_wallet_reclaim(*w.installation_device, w.keys_dir, master, w.net);
```
`wallet/walletd/src/installation.cpp:309-316`:
```cpp
  record.data[1] = Reclaimed;
  record.data.insert(record.data.end(), identity.range_owner.begin(), identity.range_owner.end());
  record.save(seed_for);
  identity.lease->saved_reclaim(record);
  identity.lease->share();
  identity.reclaiming = false;
  identity.primary = true;
```

For the record, this run checked the model's other merged steps against the code and found the abstraction sound. Details are in run log `runs/sub-properties/2026-12-20-wots-expansion-leaf-secrets-and-model-fidelity.md`:
- Normal and end-of-life commit: the binding journal is written first, then the tree cursor. The effective next leaf is `max(cursor, highest bound + 1, floor)`.
- Handoff activation: the `Installing` record gates signing, and `materialize` is idempotent.
- Stage and retire: the stage is re-validated byte-for-byte under the source lease.

## Reproduction
None run (no Java/TLC in this container). To confirm, add an action
`ReclaimSole(i) == alive[i] /\ mode[i] = "inactive" /\ mode' = [mode EXCEPT ![i] = "active"] /\ epoch' = [epoch EXCEPT ![i] = 1] /\ c' = [c EXCEPT ![i] = Beta2 - 1] /\ UNCHANGED <<...>>`
(the stride, clamped below the band edge) to `Next` and run `BandedXMSS.cfg`. Prediction: TLC reports `SingleActiveNormalWriter` violated at depth 2 (`ReclaimSole(B)` while A is active), and `NoLeafReuse` violated once both sign leaf 2 with different digests. That would show the shipped transition lies outside the checked guarantee.

## Recommendations
- Add a `ReclaimSole` action with the guards walletd actually applies (scan floor, stride, cool-down, no foreign claims). Either show which weaker invariant still holds under it, or list it as an explicit exclusion like assumption (A4).
- In the README and §sec:tlc, state that the single-normal-writer and no-reuse results assume no Tier-2 reclaim ran while a prior primary could still sign.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
