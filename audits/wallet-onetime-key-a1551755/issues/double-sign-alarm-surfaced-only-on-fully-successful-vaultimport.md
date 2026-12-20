# The double-sign alarm is surfaced only by a fully successful `vaultimport`; conflicts found at unlock, refresh or autosave, or in an import that fails later, only freeze silently

**Severity**: Info
**Impact**: A same-path/different-digest conflict is always frozen durably before anything else, which is correct. But the user is told "a one-time key was signed twice" only when a `vaultimport` completes every later step. Conflicts that appear while loading the own replica (unlock, pre-spend refresh, autosave) get a generic Info log line. Conflicts in an import that later fails, for example because the backup folder is unwritable or the replay metadata mismatches, return an unrelated error. The spec requires the alarm to be surfaced immediately.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_vault_store.cpp:111-130` (`merge_and_freeze`), `:132-147` (`load_own_vault`), `:246-303` (`import_vault`); `wallet/core/src/binding_merge.cpp:41-47` (`stage_binding_records`); `wallet/walletd/src/wallet_rpc_vault.cpp:171-199` (`vaultimport`); `wallet/ui/src/screens/Settings.tsx:290`
**Found by agent:** sub-property-auditor, batch = security-properties.md "Encrypted vault and backup integrity" children (item B)
**Violates security property:** `security-properties.md#encrypted-vault-and-backup-integrity/double-sign-alarm-on-conflicting-bindings` ("immediately raise an alarm")
**In scope of audit?** Yes

## Description

`#ws-double-sign-alarm`: "Two bindings for the same signing path with distinct dig values constitute a double-sign alarm: the wallet MUST surface the alarm immediately, MUST freeze all coins at the affected owner, and MUST refuse all further signing on that path."

The freeze and refusal parts hold. `Vault::merge` adds the owner to `freezes.owners` (`vault.cpp:451-452`), `merge_and_freeze` persists it through `BindOnceSigner::freeze_conflicts` (`binding.cpp:98-111`), and every signing entry point checks `require_unfrozen` (`binding.cpp:140-149`, `binding_sign.cpp:37`, `recovery_sign.cpp:94,175`).

The alarm itself reaches the user on only one path: the `conflicts` array of a `vaultimport` response, plus a `*** DOUBLE-SIGN ALARM ***` log line. Both are emitted only after every later step of `import_vault` has succeeded:

```cpp
// wallet/walletd/src/wallet_vault_store.cpp:267-301 (abridged)
  res.conflicts = merge_and_freeze(w, local, *incoming, rconf, &res.frozen_coins);   // freeze persisted here
  res.added = adopt_vault_payments(w, local);                                       // may throw
  ...
  if (ranges_changed)
    save_range_assignment(w, false);        // store_ranges + required autosave; on failure wallet_lock + throw
  ...
  if (!from_retired_source || !res.conflicts.empty())
    remember_writer(w, *incoming);          // may throw (ranges.dat write)
  if (!res.conflicts.empty() && w.tracker && w.km) {
    wlog(LogLevel::Info, "vault", "*** DOUBLE-SIGN ALARM ***: " ...);
  }
  return res;
```

Failure modes:
1. **Import fails after the freeze.** An import from another writer almost always changes `w.ranges`, so `save_range_assignment` runs a *required* autosave. If the configured backup folder is unwritable or missing, the wallet locks and the RPC returns "could not …". The digest conflict is already frozen. Neither the response nor the log mentions it.
2. **Replay-metadata mismatch in the same blob.** `stage_binding_records` collects every digest conflict, then throws `VaultReplayConflict` (`binding_merge.cpp:42-47`). `merge_and_freeze` persists the conflict owners and rethrows. The user sees only "VAULT_REPLAY_CONFLICT: authenticated records disagree on the same payment; preserve both copies". The conflicts carried in the exception are never reported.
3. **Own-replica merges.** `load_own_vault` runs at unlock, before every spend (`refresh_signing_replicas`) and in every autosave (`seal_vault_merged`). It freezes digest conflicts but only logs `"Conflicting vault claims or bindings found; affected branches or owners frozen"` at Info (`:145-146`). No RPC exposes frozen owners. `vaultstatus` and the balance RPCs list neither the alarm nor `frozen_owners()`. The user later meets `VAULT_BINDING_CONFLICT: signing is frozen for this address` or sees coins counted as frozen, with no statement that a key was disclosed.

## Attack Scenario and Steps

There is no leaf-reuse path, because the freeze is durable in every case. Scenario for missing the alarm:
1. A second installation of the same seed signed leaf L of owner O with digest d2. This installation bound L to d1.
2. The user imports the second installation's backup while the configured backup folder is offline or read-only (or the blob also carries one replay-metadata mismatch).
3. Owner O is frozen durably, but `vaultimport` returns a folder-write or `VAULT_REPLAY_CONFLICT` error. The user is never told that leaf L's key was disclosed and that coins at O are exposed to a forger.

**Attack Requirements and Assumptions:**
- A real double-sign across installations (in the threat model: a second installation, a stale backup), plus either an unwritable backup location or a replay-metadata mismatch in the imported blob, or a conflict that first appears through the own replica.

## Impact on Users

The user is not told promptly that a one-time key may have been disclosed, so they do not act on the warning. The double-sign alarm exists to prompt evacuation and investigation. Funds are not lost by this alone. Whether the frozen coins can then be moved at all is tracked separately in `conflict-freezes-block-disaster-evacuation.md`.

## Technical Details / Code Analysis

See the excerpts above. `vaultimport` (`wallet_rpc_vault.cpp:171-199`) builds `conflicts` only from a returned `VaultImportResult`. The UI shows "DOUBLE-SIGN ALARM" only from that array (`Settings.tsx:290`). `VaultReplayConflict` carries `freezes.owners` for the digest conflicts but not the conflicts themselves (`binding.h:124-130`).

## Reproduction

None (static). Unit test sketches:
- (a) Make the configured vault directory read-only, then `vaultimport` a blob from another writer with one conflicting path. Expect an error response with no `conflicts`, and `owner_conflicted` true afterwards.
- (b) Import a blob with one digest conflict and one same-digest replay mismatch. Expect a `VAULT_REPLAY_CONFLICT` error that does not name the double-signed path.

## Recommendations

Emit the double-sign alarm, as a high-severity log and a durable, queryable status flag such as a `frozen_owners` list in `vaultstatus` or `getwalletinfo`, at the point the conflict is frozen (`merge_and_freeze`) rather than at the end of `import_vault`. Include the conflicts in `VaultReplayConflict` and in any error returned after the freeze.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
