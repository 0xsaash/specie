# Handoff receiver silently drops every whole-tree range claim from its predecessor, however new the imported snapshot is

**Severity**: Info
**Impact**: No current exploit on its own. After a planned handoff, the receiver strips the source writer's whole-tree claims from any imported backup without raising the range-integrity alarm. If the retired source signs again (for example after the installation-record rollback in `handoff-retirement-recorded-only-in-installation-record.md`), the overlap alarm that should catch two active writers is suppressed.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_vault_store.cpp:246-258` and `:293-294` (`import_vault`), `wallet/walletd/src/installation.cpp:282-288` (`register_wallet_device` sets `handoff_predecessor`), `wallet/walletd/src/handoff_activation.cpp:143-147` (`materialize`: the receiver records only its own writer sequence)
**Found by agent:** sub-property-auditor, batch = security-properties.md lines 73-76 (children of "Single active ordinary signer per seed"), item B
**Violates security property:** `security-properties.md#single-active-ordinary-signer-per-seed/range-overlap-and-conflict-alarms-freeze-durably` (verification gap: an overlapping foreign record from an imported backup is removed without an alarm)
**In scope of audit?** Yes

## Description

`#ws-range-overlap-alarm` says that overlapping range records "encountered in local state or an imported backup constitute a range-integrity failure", and that the wallet must "surface the alarm without silently trimming intervals". Conformance scenario 8 (`#ws-scenario-08-overlap-import`) adds that "foreign claims never grant whole-tree authority" and that the alarm must fire on import.

On an activated handoff receiver, `import_vault` deletes every range record from an incoming snapshot when two conditions hold: the snapshot's writer equals the recorded handoff predecessor, and all of its ranges are that predecessor's whole-tree claims. Nothing ties this exception to a snapshot written before retirement. The receiver never learns the source's last writer sequence or scan checkpoint: `materialize` seeds `vault_sequences` with only the receiver's own ID, and `remember_writer` is skipped for such imports. So a snapshot the source wrote after retirement is treated exactly like a pre-retirement one. Its claims, which overlap the receiver's whole-tree claims on both branches, are silently dropped and no branch is frozen.

The exception is deliberate. Without it, a legitimate import of the source's last backup would freeze the receiver. But in the one situation the alarm exists for, a revived source still signing, it takes away the range-level signal. Only the binding-digest conflict check is left, and that fires only after both installations have signed the same leaf.

## Attack Scenario and Steps

1. Source A hands off to receiver B. A's retirement is recorded only in A's OS-account installation record.
2. A's record is rolled back (home-directory backup restore), so A is again primary (see `handoff-retirement-recorded-only-in-installation-record.md`). A signs and autosaves a new snapshot with writer `A`, a higher sequence and whole-tree claims for `A`.
3. The user imports A's new snapshot on B with `vaultimport`, for example from the shared backup folder.
4. `from_retired_source` is true, so `incoming->ranges.clear()` runs. No `RangeConflict` is produced, `range_conflicts = 0`, and no branch is frozen. A's non-colliding bindings are merged. Colliding ones raise the owner-level double-sign alarm only if a reuse has already happened.

**Attack Requirements and Assumptions:**
- Requires a revived retired source, which is a separate finding. On its own this finding removes a defence-in-depth alarm. It does not create a reuse.

## Impact on Users

Detection of two active writers after a handoff depends only on binding collisions, which appear after the leaf has been signed twice. The earlier range-integrity alarm, which would freeze the branch as soon as a post-retirement snapshot from the source shows up, never fires.

## Technical Details / Code Analysis

`wallet/walletd/src/wallet_vault_store.cpp:246-258`:

```cpp
VaultImportResult import_vault(WalletContext& w, const std::vector<uint8_t>& blob) {
  auto incoming = Vault::open(w.vault_key, w.vault_scope(), blob);
  ...
  const std::string predecessor = w.installation_device ? w.installation_device->handoff_predecessor : std::string{};
  const bool from_retired_source =
      !predecessor.empty() && incoming->writer && incoming->writer->device_id == predecessor &&
      !incoming->ranges.empty() &&
      std::all_of(incoming->ranges.begin(), incoming->ranges.end(), [&](const RangeRecord& r) {
        return r.device_id == predecessor && r.range.lo == 0 && r.range.hi == LEAF_CAPACITY;
      });
  if (from_retired_source)
    incoming->ranges.clear();
```

`wallet/walletd/src/wallet_vault_store.cpp:293-294`. No sequence is learned from the predecessor:

```cpp
  if (!from_retired_source || !res.conflicts.empty())
    remember_writer(w, *incoming);
```

`wallet/walletd/src/handoff_activation.cpp:143-147`. The receiver's range state contains only its own writer:

```cpp
  if (!state.recovery_destination) {
    local.ranges = {{state.destination, 0, {0, LEAF_CAPACITY}}, {state.destination, 1, {0, LEAF_CAPACITY}}};
    local.vault_sequences.emplace(state.destination, 1);
  }
```

Compare `Vault::merge` (`wallet/core/src/vault.cpp:403-418`). For any other writer, identical whole-tree intervals from two device IDs count as a `ranges_conflict` and freeze the branch.

## Reproduction

None (no build environment). Suggested test: complete a handoff A → B. On A's fixture installation, roll back the record, sign once and `vaultexport`. Run `vaultimport` on B. The spec predicts `range_conflicts > 0` and frozen branches. The code yields `range_conflicts = 0`.

## Recommendations

Carry the source's last reserved writer sequence (and scan checkpoint) in the activation package, and record it in the receiver's `ranges.dat`. Strip predecessor claims only from snapshots whose sequence is at or below that value. Treat a newer snapshot from the predecessor as a range conflict that freezes both branches and raises the alarm.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
