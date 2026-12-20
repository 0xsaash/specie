# The vault state model records every signature but never checks cross-device leaf reuse, and models pay as one atomic step (model-fidelity gap)

**Severity**: Info
**Impact**: No current exploit. The bounded vault/backup/conflict model, and the trace-replay test that ties it to walletd, check leaf monotonicity only per device. A model or code change that let two installations each sign leaf 0 would pass both. Payment, durable binding, cursor and vault autosave are one atomic model step with no crash action, so the commit/autosave/release ordering the code depends on is not exercised.
**Validation Status**: Plausible
**Location**: `wallet/model/vault_state_model.py:74-80` (`World.signed`), `:268-299` (`Model.pay`), `:427-468` (`explore`); `wallet/walletd/test/walletd_model_replay_test.cpp:183-193`
**Found by agent:** sub-property-auditor, batch = security-properties.md line 221 (Formal and bounded models match the shipped code)
**Violates security property:** `security-properties.md#formal-and-bounded-models-match-the-shipped-code/vault-state-model-corresponds-to-implementation`
**In scope of audit?** Yes. The scope names `wallet/model/`.

## Description
`World.signed` accumulates every `(branch, leaf, tag)` the model signs (`vault_state_model.py:296`). No invariant reads it. The only leaf-reuse check is per device. `Model.pay` (`:282-286`) compares the next leaf against `w.last_leaf[w.idx(d)]`, that device's own last leaf:
```python
        prev_leaf = w.last_leaf[w.idx(d)][0]
        if nxt <= prev_leaf:
            self.violations.append(("I_CURSOR_MONOTONIC", f"{d} reused leaf {nxt} <= {prev_leaf}"))
```
Cross-device safety is checked only indirectly:
- `I_PASSIVE_COPY_NO_SIGN` fires if a device flagged `passive_copy` signs or is promoted.
- `fresh_install` refuses a second install without logging a violation; it bumps `forbidden_installs`, which nothing checks.

Any path that lets a non-passive second device reach `sole_whole_tree` would sign leaf 0 again with no invariant firing. Examples: a new import or rewrite action, a mis-modelled handoff, or a future knob. The six knobs each trip their own named invariant (`--selftest`), but none targets cross-device reuse.

The replay test that "replays [traces] through the real entry points" (module docstring) inherits the same blind spot. `walletd_model_replay_test.cpp:183-193` checks `signed_leaf <= ins.last_leaf` per installation only.

Second, `pay` (`:268-299`) updates `bindings_dat`, `cursor`, the vault replica (`_autosave`) and `signed` in one step, and the model has no crash action. The shipped order (`BindOnceSigner::reserve` → `XmssTree::sign_at` persist → verify → `autosave_vault(w,true,true)` → `persist_wire` → broadcast) and its crash windows are outside the model. That is the "atomic pay and autosave" merge named in `failure-modes.md`.

The model also omits:
- branch 1 signing (change)
- high-water and chain floors
- bindings with digests (bindings are opaque tags, so a binding conflict cannot be expressed)
- handoff and recovery

## Attack Scenario and Steps
There is no attacker scenario. The failure is a missed regression:
1. A change to `_ensure_sole_owner` or `import_blob` (mirrored in walletd) grants whole-tree claims to a second fresh device. For example, a reclaim path is modelled as clearing the other writer's claims.
2. Device B pays at leaf 0, which device A already signed.
3. `explore` reports no violation, because each device's own `last_leaf` increases. `walletd_model_replay_test` passes for the same reason.

**Attack Requirements and Assumptions:**
- None. This is a verification-coverage gap.

## Impact on Users
The model and its replay test give less assurance about the single-signer property than their framing suggests ("bounded model checker" of the single-signer backup and conflict state machine). Regressions that cause cross-installation leaf reuse, the main property of this audit, are not caught by them.

## Technical Details / Code Analysis
`vault_state_model.py:292-296`:
```python
        tag = f"{d}@{w.tip}#{len(m.bindings)}"
        new_b = (0, nxt, tag)
        ...
        w = replace(w, signed=w.signed | {new_b}, last_leaf=tuple(ll))
```
`grep -n "signed" vault_state_model.py` finds only the field declaration (line 79) and this write (line 296); there is no read.

## Reproduction
None run. To confirm, add a knob `second_install_allowed` that skips the `already` refusal in `fresh_install`, then run `python3 wallet/model/vault_state_model.py --knob second_install_allowed --depth 6`. Expected: no violation is reported even though `signed` holds `(0, 0, "A@...")` and `(0, 0, "B@...")`. With the invariant from the recommendation added, it should fire at depth about 4.

## Recommendations
- Add a global invariant over `w.signed`: no two entries share `(branch, leaf)` with different tags. Add the matching cross-installation check in `walletd_model_replay_test.cpp`.
- Add a knob that admits a second fresh signer, and require `--selftest` to show the new invariant catches it.
- Split `pay` into commit / autosave / release sub-steps with a crash action, or state in the module docstring that crash ordering is out of scope for this model.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
