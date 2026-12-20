# A seed restore that bootstraps a new installation keeps a `fence.applied` marker already in the directory, so it skips the recovery scan and the Tier-2 stride

**Severity**: Low
**Impact**: A phrase restore onto a new installation can start ordinary signing at the bare chain floor of an address. It never runs the recovery scan and never applies the Tier-2 safety stride. A WOTS+ leaf that the lost device signed but never confirmed can then be signed again for a different digest, which lets an observer forge spends from that address.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_restore.cpp:142-160, 200-285, 290-332` (`restore_from_mnemonic`); `wallet/walletd/src/installation.cpp:248-269` (`register_wallet_device` bootstrap); `wallet/walletd/src/wallet_recovery_markers.cpp:86-89, 330-371, 411-427` (`maybe_mark_recovery_pending`, `load_recovered`, `load_fence_applied`); `wallet/walletd/src/wallet_spend.cpp:30-36` (`require_sign_freshness` fence gate); `wallet/walletd/src/wallet_scan.cpp:120-123, 204-211` (`apply_wallet_scan`)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 98 (Restore cursor fence) / line 99 (Seed-only restore never silently resumes ordinary signing)
**Violates security property:** `security-properties.md#restore-rollback-and-recovery-from-lost-state/restore-cursor-fence` (also `#restore-rollback-and-recovery-from-lost-state/seed-only-restore-never-silently-resumes-ordinary-signing`)
**In scope of audit?** Yes

## Description

Wallet Rule `wr:restore` says: "Before resuming ordinary or end-of-life signing after restore, a wallet MUST fence each address's cursor to at least … $1 + \max(\text{observed on-chain leaf indices})$". For a Tier-2 reclaim it also says: "Advance every touched address's cursor by a safety stride beyond its chain floor (+1024 leaves …)".

walletd enforces this with one boolean. `require_sign_freshness` refuses with `RESTORE_FENCE_PENDING` while `recovered_height >= 0 && !restore_fence_applied`. Only a restore scan (`apply_wallet_scan` with `is_restore`) sets the flag and persists it as `keys/fence.applied`. The marker is a version-2 network marker: a seed-keyed MAC over the magic, the network byte and the payload `'1'` (`wallet_state_files.cpp:41-50`). It does not record which restore, installation, ticket or `recovered_height` it belongs to. Any authentic `fence.applied` for the same seed and network reads as "this restore has been fenced".

Two of the three restore paths in `restore_from_mnemonic` clear the flag before any signing:
- `replace_local_state` deletes `fence.applied` and sets `restore_fence_applied = false` (`wallet_restore.cpp:278-280`).
- The reclaim path sets `restore_fence_applied = false`, `provenance_unknown = true` and `vault_synced = false`, then runs `scan_wallet(w, true)`. Its comment gives the reason: "A backup may carry a valid fence and vault checkpoint from before the move" (`wallet_restore.cpp:296-302`).

The third path does neither. This is a non-resume restore whose installation is bootstrapped as primary, so `reclaim` is false. It is reached when all of the following hold:
1. At least one record in the directory verifies under the phrase, so `state.verified` is true and `replace_local_state` is false. An authentic `keys/fence.applied` is enough, because `local_restore_state` checks `w.fence_applied_path` (`wallet_restore.cpp:67-80`).
2. `keys/device.ticket`, `keys/device_id` and `keys/ranges.dat` are absent, so `installed_device` is false and `resume_device` is false. `sole_device=true` is then required and is supplied.
3. The OS account's installation record for this seed is `Unclaimed`, as on a new machine or OS user. `register_wallet_device` then bootstraps: `bootstrap = unclaimed && !ticket && no device_id && no ranges.dat`, the record becomes `Assigned` to the new ticket, `is_primary` is true, and `reclaim = mode == Reclaim && !is_primary` is **false** (`installation.cpp:251-269`).

On this path:
- `unlock_seed_wallet` → `load_durable_state` → `load_fence_applied` reads the existing marker and sets `restore_fence_applied = true` (`wallet_recovery_markers.cpp:411-427`).
- If an authentic `recovered.marker` is also present, `load_recovered` returns with `provenance_unknown = false` before it looks at the `restore.pending` sentinel written at `wallet_restore.cpp:192` (`wallet_recovery_markers.cpp:330-349`).
- `restore_from_mnemonic` then sets `recovered_height = tip` and persists it (`wallet_restore.cpp:320-325`). It does not touch `restore_fence_applied`.
- `require_sign_freshness` passes the fence gate, because `recovered_height >= 0` and `restore_fence_applied` is true. Signing becomes possible as soon as the routine body sync catches up (`WALLET_SYNCING`). The leaf is `max(tree cursor = 0, high-water from sync, confirmed observed floor)`, which is the bare confirmed chain floor.
- Running `rescan restore=true` does not help: the Tier-2 stride condition is `!vault_synced && (!restore_fence_applied || provenance_unknown) && whole_tree_owned` (`wallet_scan.cpp:122-123`), and the stale flag makes it false.
- `maybe_mark_recovery_pending` (the "lost freeze" that would otherwise detect missing high-water with on-chain spends) returns at once when `recovered_height >= 0` (`wallet_recovery_markers.cpp:86-88`).

So a restore event that never scanned is treated as fenced, because the evidence comes from an earlier, unrelated restore of the same seed.

## Attack Scenario and Steps

1. Device A has restored seed S at some point, so `keys/fence.applied` and `recovered.marker` exist in its directory. A then signs payments at address (0, 0). One transaction at leaf ℓ = chain floor is signed but never confirmed: it is withheld, orphaned or expired. A is then lost.
2. The user restores a backup archive of A's directory onto machine B, a new OS account whose installation record for S is `Unclaimed`. The archive is altered by the adversary (the threat model allows "a stale or altered backup"), or the backup is partial. It keeps `keys/fence.applied` and `recovered.marker` but lacks `keys/device.ticket`, `keys/device_id`, `keys/ranges.dat`, `keys/highwater`, the tree files, `bindings.dat` and `vault.bin`. Removing files needs no key.
3. On B the user runs `importmnemonic <phrase> <pass> sole_device=true`, as the `SECOND_DEVICE_UNCONFIRMED` message instructs for a sole device. The import succeeds through the bootstrap path above, with no scan.
4. Once the body sync reaches the tip, B signs ordinary payments from (0, 0) at the confirmed floor ℓ:
   - Coins received after the restore need no `allow_recovery_risk`.
   - Pre-restore coins need it after the settle window.
5. The adversary holds A's withheld signature at leaf ℓ. Together with B's signature on a different digest at ℓ, it can forge a spend of any coin at (0, 0).

**Attack Requirements and Assumptions:**
- Two things are needed. First, a directory that carries an authentic `fence.applied` for the seed but none of the three identity files. Second, a restore on an installation that has never registered the seed. A plain full-directory copy does not qualify: it includes `device.ticket`, so the reclaim path runs and resets the flag. The precondition is a selectively incomplete or adversary-pruned backup, which is why the severity is Low.
- Leaf reuse also needs a signature from the lost device at a leaf at or just above the chain floor that never confirmed. This is the hazard the Tier-2 stride and the restore scan exist to cover (`#ws-wr-restore-path3-tier2` (i)).

## Impact on Users

The user believes they did a seed-only Tier-2 restore. They in fact get ordinary signing with no restore scan, no pending-leaf (mempool) fence, no `RESTORE_UNFENCED` check and no +1024 stride. Pre-restore coins stay behind the `RECOVERY_RISK` arming and the settle window, but coins received afterwards at old addresses are signed at the bare chain floor. If any withheld or unconfirmed signature from the lost device sits at that leaf, the address's key is disclosed and its funds can be stolen.

## Technical Details / Code Analysis

`wallet/walletd/src/wallet_restore.cpp:142-160` decides the path:
```cpp
  const bool installed_device =
      ticket || has_state_file(range_store_path(w)) || (!keys.empty() && has_state_file((keys / "device_id").string()));
  const bool resume_device = state.verified && installed_device && !pending_import;
  const bool unmatched = !state.verified && sealed_match != true;
  const bool replace_local_state = unmatched && (sealed_match == false || !seed_fp_matches(w, master));
  ...
  const bool need_sole = !resume_device && !sole_device;
```
With `state.verified == true` and no identity files: `resume_device = false`, `replace_local_state = false`.

`wallet/walletd/src/installation.cpp:251-269`:
```cpp
    const bool bootstrap = unclaimed && !ticket &&
                           fs::symlink_status(keys / "device_id").type() == fs::file_type::not_found &&
                           fs::symlink_status(keys / "ranges.dat").type() == fs::file_type::not_found;
  ...
  const bool is_primary = (record.data[1] == Assigned || ...) && std::equal(id, ticket->end(), primary);
  const bool reclaim = mode == DeviceRegistration::Reclaim && !is_primary;
```

`wallet/walletd/src/wallet_restore.cpp:294-332`. Only `reclaim` resets the fence. The bootstrap path only records a new `recovered_height`:
```cpp
  const bool reclaim = w.installation_device && w.installation_device->reclaiming;
  try {
    if (reclaim) {
      // A backup may carry a valid fence and vault checkpoint from before the move.
      // Recompute the Tier-2 fence and cool-down for this transfer before publishing it.
      w.provenance_unknown = true;
      w.restore_fence_applied = false;
      w.vault_synced = false;
      scan_wallet(w, true);
      ...
  if (!reclaim && !resume_device) {
    const int64_t tip = current_tip(w);
    if (tip >= 0) {
      w.recovered_height = tip;
      persist_recovered(w);
    }
```

`wallet/walletd/src/wallet_recovery_markers.cpp:411-427`. The marker is seed- and network-scoped only:
```cpp
void load_fence_applied(WalletContext& w) {
  w.restore_fence_applied = false;
  ...
  auto payload = read_network_marker(w, raw, FENC_MAGIC);
  if (!payload || *payload != std::vector<uint8_t>{'1'}) { ... return; }
  w.restore_fence_applied = true;
}
```

`wallet/walletd/src/wallet_spend.cpp:30-36` is the only fence gate:
```cpp
  if (w.recovered_height >= 0 && !w.restore_fence_applied)
    throw JSONRPCError(RPC_WALLET_ERROR, "RESTORE_FENCE_PENDING: ...");
```

`wallet/walletd/src/wallet_scan.cpp:122-123`. A later explicit rescan also skips the stride:
```cpp
  if (is_restore && !(w.signer && w.signer->recovery_destination()) && !w.vault_synced &&
      (!w.restore_fence_applied || w.provenance_unknown) && whole_tree_owned) {
```

## Reproduction

None. No compiler is available in this environment. A walletd test would confirm or rule this out:
1. Create wallet S in directory D1 on regtest, run `rescan restore=true` so `keys/fence.applied` and `recovered.marker` exist, then sign one payment at (0, 0) leaf ℓ and do not mine it.
2. Make directory D2 holding only `keys/fence.applied` and `recovered.marker` copied from D1. Use a fresh `installation_dir`, so the record is `Unclaimed`.
3. Run `importmnemonic(S, pass, sole_device=true)` on D2. Expected under this report: it succeeds, `getinfo` shows `restore_tier=2` with no `RESTORE_FENCE_PENDING`, and after sync a payment from a coin newly received at (0, 0) is signed at leaf ℓ (`next_leaf_for(0,0) == ℓ`), not at ℓ + 1024.
4. Control: the same steps without the copied `fence.applied` must refuse with `RESTORE_FENCE_PENDING` until `rescan restore=true`, which then applies the stride.

## Recommendations

- On every non-resume restore, reset `restore_fence_applied` and delete `fence.applied` before unlock publishes anything. This covers the bootstrap path, not only `replace_local_state` and reclaim. Equivalently, force `provenance_unknown = true` and `restore_fence_applied = false` whenever `!resume_device`, as the reclaim path does.
- Bind `fence.applied` to the restore it completes, for example by including `recovered_height` and the installation ticket id in its MAC'd payload, so a marker from another restore or installation cannot satisfy the gate.
- Do not let an authentic `recovered.marker` suppress the `restore.pending` sentinel written by the current import.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
