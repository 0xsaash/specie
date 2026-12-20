# Disaster-recovery preparation scans the chain and mempool before it latches recovery-only mode, in the reverse of the paper's order

**Severity**: Info
**Impact**: There is no leaf reuse today. The full-history scan runs while the OS-account installation record is still `Unclaimed`, so for the length of the scan the seed can still be claimed by an ordinary installation on the same account. Safety currently rests on the post-scan re-check of the record under `DirectoryLock`, and on the fact that the recovery directory has no signer yet. It does not rest on the latch-first order that the paper specifies.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_disaster_restore.cpp:57-100` (`prepare_at_tip`), `wallet/walletd/src/installation_recovery.cpp:95-145` (`prepare_disaster_recovery`)
**Found by agent:** sub-property-auditor, batch = `security-properties.md` "Recovery-only mode is latched before evacuation"
**Violates security property:** `security-properties.md#disaster-recovery-evacuation-never-reuses-a-leaf/recovery-only-mode-is-latched-before-evacuation` (verification gap / ordering divergence from `#bx-evac-leaf-selection`)
**In scope of audit?** Yes

## Description
The paper's evacuation procedure (`#bx-evac-leaf-selection`) says: "The replacement **first latches rec_only mode** (disabling SignMonotonic), **then scans** the synchronized ledger, the connected node's mempool, and all imported authenticated backups to initialize U." The sub-property under audit restates this: the installation durably enters recovery-only mode "before scanning or drawing any Band-3 leaf".

`prepare_at_tip` uses the opposite order:
1. `ScanRecoveryView view(*w.chain)` scans every block from genesis and reads the mempool (`wallet_disaster_restore.cpp:66`).
2. `recover(...)` runs for every probed account, then for the target account (`:68-71`).
3. The tip is re-checked (`:74-76`).
4. Only then does `prepare_disaster_recovery` write `RecoveryOnly` to the OS-account installation record (`:78-85` → `installation_recovery.cpp:119-131`), followed by the recovery ticket and the `'R'` seed blob.
5. `apply_wallet_scan(w, true, view, discovery)` adopts the step-1 observations after the latch (`:99`).

Why no reuse follows today. Each step was checked:
- The recovery data directory has no signer before step 4. `check_directory` requires a locked wallet (`!w.km`) and a creation-state directory, or an existing `'R'` blob, which means the installation is already latched.
- `prepare_disaster_recovery` re-reads the record under `DirectoryLock`. It installs `RecoveryOnly` only from `Unclaimed` (with `fresh && !ticket`), and `destination_of` refuses any other state. If an ordinary installation claimed the seed during the scan, recovery fails closed.
- The draw does not depend on step-1 observations alone. `current_recovery_quote` requires the tracker to have scanned the current tip and re-reads the mempool under the wallet lock, both before and after operator confirmation.
- Band 3 is never reachable from an ordinary signer (`require_spend_leaf`), so a concurrent ordinary signer cannot consume Band-3 leaves.

So the latch-before-draw half of the property holds, and the scan-before-latch order has no Band-3 consequence. What the order does change: during the scan, which can be long because it covers the whole chain, another data directory of the same OS account can open the seed as an ordinary wallet (`active_network_record` sees `Unclaimed` rather than `RecoveryOnly`) and sign normal-band leaves. Those leaves may collide with the lost device's unseen normal-band signatures. With latch-first, that open would be refused with `RECOVERY_ONLY`. The window is no wider in kind than the time before the user starts recovery at all, so this is recorded as a divergence and a fragility, not an exploitable bug.

## Attack Scenario and Steps
No exploit with leaf-reuse impact was found. The scenario that the order fails to prevent is a user mistake:
1. Device A (the ordinary signer) is lost. The user starts `preparerecoverywallet` in data directory R on host H.
2. While R's genesis-to-tip scan runs, the user (or a script) restores the same mnemonic as an ordinary wallet in data directory O on the same OS account of H. The record is still `Unclaimed`, so O claims it and may sign at normal-band leaves near A's unseen cursor.
3. R's `prepare_disaster_recovery` then refuses (`RECOVERY_INSTALLATION_REQUIRED`). Recovery is blocked, and O may already have reused one of A's leaves. With latch-first, step 2 would have been refused.

**Attack Requirements and Assumptions:**
- A user mistake (concurrent ordinary restore of the same seed during recovery preparation) on the same OS account. The threat model includes this class of mistake.
- The same mistake is possible before recovery preparation starts, so the incremental risk is small.

## Impact on Users
None demonstrated beyond the narrow window above. This finding records that the shipped order differs from the paper's, and that the property holds for different reasons than the paper gives.

## Technical Details / Code Analysis
`wallet/walletd/src/wallet_disaster_restore.cpp:57-99`:
```cpp
void prepare_at_tip(WalletContext& w, const Bip39Seed& seed, const OwnerRoot& destination,
                    const std::string& phrase, const std::string& passphrase, bool sealed) {
  ...
  ScanRecoveryView view(*w.chain);                       // full block scan + mempool
  const auto accounts = recovery_probe_accounts(w.signing_installation(), seed, w.account);
  for (auto other : accounts)
    if (other != w.account)
      recover(seed, {other}, view, g_coinbase_maturity, GAP_LIMIT, &destination);
  auto discovery = recover(seed, {w.account}, view, g_coinbase_maturity, GAP_LIMIT, &destination);
  ...
  if (!w.km) {
    prepare_disaster_recovery(w.signing_installation(), w.keys_dir, seed, w.net, w.account,
                              destination, !sealed, accounts);   // latch written here
    ...
    if (!wallet_unlock(w, passphrase, error))
      throw std::runtime_error(error);
  }
  ...
  apply_wallet_scan(w, true, view, std::move(discovery));
}
```
`wallet/walletd/src/installation_recovery.cpp:119-124`:
```cpp
  if (record.data[1] == Unclaimed && fresh && !ticket) {
    record.data[1] = RecoveryOnly;
    record.data.insert(record.data.end(), destination.begin(), destination.end());
  }
  if (destination_of(record) != destination)
    throw std::runtime_error("RECOVERY_DESTINATION_MISMATCH: this seed already has a fixed recovery destination");
```

## Reproduction
None. Suggested check: instrument `prepare_at_tip` so that a second `walletd` on the same `installation_dir` unlocks the same seed in another data directory while `ScanRecoveryView` runs. Observe that the second unlock succeeds and that `prepare_disaster_recovery` afterwards throws `RECOVERY_INSTALLATION_REQUIRED`.

## Recommendations
Latch first. Call `prepare_disaster_recovery`, or a variant that writes `RecoveryOnly` to the record under `DirectoryLock`, before constructing `ScanRecoveryView`. Keep the post-scan tip check and accounts check. Alternatively, document in the wallet spec that the latch need only precede the first draw, and that the record re-check under lock is the guard.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
