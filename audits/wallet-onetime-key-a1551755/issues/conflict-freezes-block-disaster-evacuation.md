# Double-sign and range-conflict freezes also block disaster-recovery evacuation, so frozen coins have no exit

**Severity**: Low
**Impact**: The double-sign alarm fires when a one-time key may already be disclosed. After that, the coins at the affected owner, or on the whole affected branch, can no longer be moved by any wallet path, including the disaster-recovery evacuation the documents point to. The funds stay exposed to a forger, and the user has no supported way to rescue them.
**Validation Status**: Plausible
**Location**: `wallet/core/src/binding.cpp:140-149` (`require_unfrozen`), `wallet/core/src/recovery_sign.cpp:160-176` (`sign_recovery_leaf` calls `require_unfrozen`), `wallet/walletd/src/wallet_rpc_recovery_preview.cpp:59-60` (`RECOVERY_OWNER_FROZEN`), `wallet/walletd/src/wallet_vault_store.cpp:111-130,246-283` (`merge_and_freeze`, `import_vault` on a recovery installation), `wallet/walletd/src/wallet_coins.cpp:128-143` (`reconcile_conflicted_coins` puts frozen-owner coins into `used_coins`)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 133 (No operation strands funds the user controls)
**Violates security property:** `security-properties.md#no-operation-strands-funds-the-user-controls/freezes-and-quarantines-have-an-exit`
**In scope of audit?** Yes

## Description
Two kinds of freeze are sticky:
- an owner freeze, from a double-sign alarm (two bindings for one path with different digests);
- a branch freeze, from overlapping range claims.

No operation clears either. Both are carried into vault snapshots and handoff packages, and imported by union.

Disaster recovery is the documented last resort. Wallet Rule `wr:restore` (2) and `restore-trust-model.md` tell the operator to "import any passive backup for exact replay of recorded batches, exclusions and conflict freezes". A recovery-only installation that does this inherits the freeze:
- `import_vault` → `merge_and_freeze` → `signer->freeze_conflicts(...)`, also in recovery mode;
- `reconcile_conflicted_coins` adds every coin at a frozen owner to `used_coins`.

From then on, every evacuation step refuses the frozen coins:
- `previewrecoverysweep` refuses with `RECOVERY_OWNER_FROZEN: resolve conflicting wallet records`;
- `sign_recovery_leaf` calls `require_unfrozen`, which throws `NoLeafRange` for a frozen branch and `VAULT_BINDING_CONFLICT` for a frozen owner;
- `guard_inputs_unused` refuses coins listed in `used_coins`.

There is no RPC, CLI or documented procedure that "resolves" the conflict. Disaster-band leaves are disjoint from every ordinary leaf, and Band-3 allocation already excludes observed and imported disaster leaves, so evacuating a frozen owner through the disaster band reuses no ordinary leaf. That makes it exactly the rescue path that ought to remain open. The spec requires the owner freeze ("MUST freeze all coins at the affected owner"), but neither the spec nor the code gives those coins an exit.

The only remaining way out is undocumented: open a recovery installation that deliberately does not import the backup holding the freeze. That gives up the backup's Band-3 exclusions and recorded batches, which the documents describe as needed for safety.

## Attack Scenario and Steps
This is a user-mistake and failure path, not an attacker-driven one.
1. Through a user mistake the property lists as in scope (the seed restored and used on a second device), two installations sign different digests at the same `(owner, leaf)`. Or two writers' whole-tree claims overlap on a branch.
2. One installation imports the other's vault. The double-sign alarm fires, and the owner (or the branch) freezes durably. Its coins are added to `used_coins`.
3. Following the documentation, the user moves the funds by disaster evacuation: a recovery-only installation, importing the backups.
4. `previewrecoverysweep <frozen address> <destination>` returns `RECOVERY_OWNER_FROZEN`. `signrecoverysweep` would hit `require_unfrozen`. With a branch freeze, every address on that branch is blocked.
5. The disclosed key stays forgeable while the legitimate owner cannot move the coins.

**Attack Requirements and Assumptions:**
- A prior conflict (double sign or overlapping range claim) recorded in a vault that the recovery installation imports.
- Anyone who saw both signatures can steal the coins. This finding is about the legitimate exit being closed.

## Impact on Users
Funds at a frozen owner (for a branch freeze, every address on the branch) are stranded on every supported wallet path. For a double-sign freeze they are also exposed to theft. The user is told to "resolve conflicting wallet records" with no tool for doing so.

## Technical Details / Code Analysis
`wallet/walletd/src/wallet_rpc_recovery_preview.cpp:59-60`:
```cpp
  if (frozen_branches_of(w).count(path->first) || w.signer->owner_conflicted(path->first, path->second))
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_OWNER_FROZEN: resolve conflicting wallet records");
```
`wallet/core/src/recovery_sign.cpp:175`: `require_unfrozen(addr->first, addr->second);`

`wallet/core/src/binding.cpp:145-148`:
```cpp
  if (freezes_.branches.count(change))
    throw NoLeafRange();
  if (freezes_.owners.count({change, index}))
    throw std::runtime_error("VAULT_BINDING_CONFLICT: signing is frozen for this address");
```
`wallet/walletd/src/wallet_vault_store.cpp:117-118` applies the merged freezes on every import, including in recovery mode (`import_vault` continues to `merge_and_freeze` before the recovery-only branch at line 269).

## Reproduction
None. Suggested test: build two vaults that bind one path to different digests and import both into a recovery-only installation. Assert that `previewrecoverysweep` for that owner returns `RECOVERY_OWNER_FROZEN`, and that no RPC clears the freeze.

## Recommendations
- Let the recovery-only signer evacuate frozen owners and branches through the disaster band to the pinned destination. Keep ordinary and end-of-life signing frozen, and keep any ordinary leaves involved in the conflict out of use.
- Alternatively, specify and implement an operator-confirmed "evacuate frozen owner" path, and document it next to the alarm text in place of "resolve conflicting wallet records".

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
