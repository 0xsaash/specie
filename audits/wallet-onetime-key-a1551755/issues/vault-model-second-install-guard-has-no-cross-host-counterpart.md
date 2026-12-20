# Vault state model blocks a second signer with a global "any device exists" check that walletd cannot perform; the replay test pins all installs to one installation directory (model-fidelity gap)

**Severity**: Info
**Impact**: No new exploit. The bounded vault/backup/conflict model's "at most one active ordinary signer" result rests on a guard with no implementation counterpart across hosts or OS accounts. Its trace-replay test only checks that guard where walletd happens to share one installation directory. So the model and its replay never see the real cross-installation bootstrap paths: the sealed-seed copy, and a fresh data directory on another account or host. If walletd's per-installation guard is used in the model, two devices sign leaf 0 and the model reports nothing.
**Validation Status**: Plausible
**Location**: `wallet/model/vault_state_model.py:199-209` (`fresh_install`), `:211-223` (`bringup_copy`), `:373-400` (`actions`); `wallet/walletd/test/walletd_model_replay_test.cpp:120-140` (install step, shared `base / "installation"`), `:146-153` (copy step, per-device `inst_<d>`); `wallet/walletd/src/installation_directory.cpp:9-14`; `wallet/walletd/src/wallet_signer_setup.cpp:300-306`
**Found by agent:** sub-property-auditor, batch = `security-properties.md` › "Formal and bounded models match the shipped code" › "Vault state model corresponds to implementation" (label D)
**Violates security property:** `security-properties.md#formal-and-bounded-models-match-the-shipped-code/vault-state-model-corresponds-to-implementation`
**In scope of audit?** Yes. The scope names `wallet/model/` and asks "whether they model the code that ships".

## Description
Two model actions let a device into the world:

- `install`: a fresh device with the seed and no vault.
- `copy`: a passive copy brought up from another device's replica.

The model keeps a second signer out at `install` with a check over every device in the world (`vault_state_model.py:202-204`):
```python
        already = any(f.exists for f in w.folders)
        if already:
            return replace(w, forbidden_installs=w.forbidden_installs + 1), "REFUSED_INSTALL"
```
walletd has no such global view. Its counterpart is the installation record in the calling OS account's home directory (`installation_directory.cpp:9-14`):
```cpp
  return std::filesystem::path(pw->pw_dir) / ".specie-wallet-installation";
```
`build_bind_signer` refuses with `DEVICE_TRANSFER_REQUIRED` only when that per-account record names another primary (`wallet_signer_setup.cpp:302-306`). A data directory holding the same seed under a different OS account or on a different host finds an empty installation directory. It registers as `Unclaimed` → `Assigned` (`installation.cpp:248-268`), and nothing in walletd knows the first device exists.

The replay test that ties the model to walletd ("replays them through the real entry points") hides this difference:

- Every `install` step uses one shared installation directory (`walletd_model_replay_test.cpp:126,134`: `base / "installation"`). The second install therefore hits the first device's record and returns `REFUSED_INSTALL`, as the model predicts.
- The `copy` step gets its own `inst_<d>` (`:152`), but always carries the source's vault replica, whose foreign claims block self-claim.

No trace exercises a seed-only second installation in a separate installation directory. That is exactly the shape of the already-filed Low issue `sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation`, and of a fresh data directory restored on another OS account.

The model's other guards against a second signer (`_ensure_sole_owner` refusing when `m.claims` is non-empty, the frozen-branch check in `pay`) do correspond to walletd's range and freeze checks. The gap is confined to the entry guard. Without it, the model's `pay` path signs leaf 0 on any device that holds `sole_whole_tree`.

This gap is separate from `vault-state-model-never-checks-cross-device-leaf-reuse` (no invariant reads `World.signed`). Fixing that invariant alone would not catch the cross-host case, because the oracle stops the model from ever reaching it. Fixing the oracle alone would let the model reach it silently. Both are needed.

## Attack Scenario and Steps
There is no new attack; the code-level path is already filed. The concern is assurance:
1. A maintainer changes `register_wallet_device` or `ensure_sole_device_ranges`. Say a seed-only data directory on a new installation now self-claims without `rescan restore=true`, or the `sole_device` confirmation is dropped from `importmnemonic`.
2. `vault_state_model.py --selftest` and `walletd_model_replay_test` still pass. The model refuses the second install globally, and the replay puts the second install in the first device's installation directory.
3. The release ships with two hosts able to sign the same leaves. Both checks would have reported green.

**Attack Requirements and Assumptions:**
- None. This is a model-correspondence gap.

## Impact on Users
The model and its replay test present the single-signer property ("at most one active ordinary signer holds sole whole-tree ownership", module docstring) as model-checked and tied to walletd. The check holds only under an assumption walletd does not enforce: that every installation of a seed shares one OS-account installation directory. Users and reviewers relying on that result get no assurance about the second-host case, which is the main way two signers arise in practice.

## Technical Details / Code Analysis
Model-level demonstration (`audits/wallet-onetime-key/poc/vault-model-second-install-guard-has-no-cross-host-counterpart/`): replace the global check with a per-host check that mirrors walletd, put B on another host, and run `install A; pay A; install B; pay B`:
```
pay/A        -> OK               leaf=0 iv=0,4
install/B    -> CREATED
pay/B        -> OK               leaf=0 iv=0,4
violations reported by the model: none
leaves signed by more than one device: {(0, 0): ['A@10#0', 'B@10#0']}
Full bounded exploration with the per-host guard:
188 states; invariant violations: none
```

Other places where the model differs from walletd (recorded for completeness, not separately filed):
- The model's `W` (freshness window) is never read. This is consistent with walletd for the modelled configuration: the freshness predicate returns true whenever the device holds sole whole-tree ownership (`wallet_signer_setup.cpp:355-358`), and devices without it are refused for range before `require_fresh` runs (`binding.cpp:152-185`, `binding_sign.cpp:56-90`). `W` is a dead parameter, and the test's `REFUSED_STALE` class can never be predicted.
- `Mem.passive_copy` is a volatile flag carried across `boot` (`vault_state_model.py:239, 261`). walletd has no such durable flag. Its passive status comes from foreign claims in the copied replica. The flag feeds only the invariant check, not a guard, so it does not mask a gap.
- Replica records carry no writer identity, sequence or checkpoint, so the model cannot express the writer-scoped checks (`own-vault-replica-writer-identity-not-checked-on-load`, `vault-writer-checkpoint-unverified-and-sequence-restarts-on-reclaim`).
- The model has no restore, fence or Tier-2 reclaim action. The docstring's list of modelled actions states this explicitly.

## Reproduction
`python3 -I per_host_install.py /workspace/targets/specie/specie/wallet/model` in the PoC directory. It runs the real model module with one overridden method. It is not walletd.

To confirm on the real code (needs a build): in `walletd_model_replay_test.cpp`, give each `install` step its own installation directory (`base / ("inst_" + d)`, as `copy` already does) and replay the corpus. The prediction: traces with a second `install` diverge (model `REFUSED_INSTALL`, wallet `CREATED`), and a following `pay` succeeds at leaf 0 on the second device.

## Recommendations
- Model the installation record per host or per OS account. Add the shipped ways a seed reaches a second installation: seed-only copy with `rescan restore=true`, `importmnemonic` with and without `sole_device`, and Tier-2 reclaim. Use the gates walletd actually applies to each.
- In the replay test, give each `install` its own installation directory. Add traces where two installations share a seed but not an installation directory.
- Add the cross-device `World.signed` invariant from `vault-state-model-never-checks-cross-device-leaf-reuse`, so the newly reachable states are actually checked.
- Until then, state in the module docstring that single-signer safety across installation directories is assumed, not checked.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
