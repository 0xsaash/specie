# A replay-metadata mismatch on one shared binding drops every non-conflicting binding from vault import

**Severity**: Info
**Impact**: If an imported backup holds one binding with the same path and digest as a local binding but a different replay blob, input placement or payment ID, the whole union is cancelled. Every other new binding in the backup is silently left out. The spec requires non-conflicting records to merge even when conflicts exist elsewhere.
**Validation Status**: Plausible
**Location**: `wallet/core/src/binding_merge.cpp:6-49` (`stage_binding_records`), `wallet/core/src/vault.cpp:420-430` (`Vault::merge`), `wallet/core/src/binding.cpp:273-298` (`adopt_bindings`), `wallet/walletd/src/wallet_vault_store.cpp:111-130` (`merge_and_freeze`)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 89 (Encrypted vault and backup integrity)
**Violates security property:** `security-properties.md#encrypted-vault-and-backup-integrity/pure-set-union-merge`
**In scope of audit?** Yes

## Description

`#ws-union-merge-pure` says: "a merge MUST NOT delete or overwrite existing records, and non-conflicting records MUST merge even when conflicts exist elsewhere."

`stage_binding_records` treats a *digest* conflict (same path, different `dig`) correctly: it records it and keeps going, the local binding wins, and every other incoming record is still staged. A *metadata* inconsistency is handled differently. The case is the same path and the same `dig`, but `replay` differs, or both `input_slots` are non-empty and differ, or both `request`s are present and differ. That case sets `inconsistent = true`, and after the loop the function throws `VaultReplayConflict` with nothing staged:

```cpp
// wallet/core/src/binding_merge.cpp:19-47
    if (prior.dig != record.dig) {
      result.conflicts.push_back({path, prior.dig, record.dig});
      continue;
    }
    if (!(prior.replay == record.replay) || ... ) {
      inconsistent = true;
      continue;
    }
  ...
  if (inconsistent) {
    VaultReplayConflict error;
    for (const auto& conflict : result.conflicts)
      error.freezes.owners.emplace(conflict.path.change, conflict.path.index);
    throw error;
  }
```

Callers (`Vault::merge` → `merge_and_freeze`, and `BindOnceSigner::adopt_bindings`) catch it. They persist the digest-conflict owner freezes, the incoming freezes, any range-conflict branch freezes and the incoming recovery-band observations. Then they rethrow, so `vaultimport` or unlock fails. None of the incoming *bindings* at other paths are adopted. The owner of the inconsistent path is also not frozen; only digest-conflict owners are.

## Attack Scenario and Steps

No concrete leaf-reuse attack was found within the threat model:
- Band-3 exclusions survive, because `error.recovery_leaves` includes the recovery paths of incoming bindings and is adopted (`wallet_vault_store.cpp:125-126`).
- Bindings from another writer normally come with conflicting range records. Those freeze the branch through `error.freezes.branches`.
- A retired predecessor's backup is a subset of the receiver's journal (`require_backup_coverage`).

The cases left over (two installations sharing one writer ID after a Tier-2 reclaim, or a recovery installation that needs bindings for exact replay of recorded batches) only lose replay or detection information. Their leaf exclusions are kept.

**Attack Requirements and Assumptions:**
- Needs an authenticated backup that holds a same-digest record whose replay metadata differs from the local one. Honest software should not produce this. A version difference in replay encoding, or a payment-ID mismatch, would.

## Impact on Users

Bindings that should be preserved for exact replay and for double-sign detection are dropped. The import then fails as a whole, which is fail-closed for the import but not the spec's partial-union behaviour. Recorded as a spec deviation and fragility.

## Technical Details / Code Analysis

See the excerpt above. `Vault::merge` (`vault.cpp:420-430`) adds the incoming freezes and range-conflict branches to the exception, then rethrows. `merge_and_freeze` (`wallet_vault_store.cpp:123-129`) persists those freezes and recovery leaves and rethrows. `adopt_bindings` is never reached with the staged additions.

## Reproduction

None (static). Unit test suggestion: in a `BindOnceSigner` with binding P1 (dig d, replay r1), call `adopt_bindings({P1: (d, r2), P2: (d2, r3)})`. Today it throws and P2 is absent. Per the spec, P2 should be adopted.

## Recommendations

Stage additions at other paths even when a metadata inconsistency is present. Report the inconsistent path separately (and consider freezing its owner) instead of cancelling the whole union.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
