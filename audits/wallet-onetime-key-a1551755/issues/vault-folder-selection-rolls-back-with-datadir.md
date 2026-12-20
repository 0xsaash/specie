# The backup-folder selection is stored only inside the data directory, so rolling back the data directory also drops the independent vault from the next-leaf union

**Severity**: Low
**Impact**: A user who followed the operator guide and chose an external backup folder is still exposed to in-place rollback. If the restored copy of the data directory predates the folder selection or a later folder change, the wallet reads the stale vault named in the rolled-back `keys/ranges.dat`. It never reads the current replica in the external folder. It then resumes at the snapshot's cursors and re-signs the leaves of any post-snapshot signature that never confirmed.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_state_files.cpp:80-143` (`range_payload`, `load_ranges`: the selection lives in `keys/ranges.dat`), `wallet/walletd/src/wallet_signer_setup.cpp:242-249,311-321` (`build_bind_signer` picks the one "own" vault from that selection), `wallet/walletd/src/wallet_vault_store.cpp:204-218` (`select_vault_directory` leaves the previous vault in place and writes the selection only to `ranges.dat`), `wallet/walletd/src/wallet_vault_store.cpp:220-244` (`autosave_vault`)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Restore, rollback and recovery from lost state" / label B ("Whole-state rollback is detected or safely bounded")
**Violates security property:** `security-properties.md#restore-rollback-and-recovery-from-lost-state/whole-state-rollback-is-detected-or-safely-bounded` (also `#restore-rollback-and-recovery-from-lost-state/rollback-resistance-of-local-signing-state`)
**In scope of audit?** Yes. Restoring an older backup or snapshot is in scope.

## Description
This is a variant of the filed `in-place-datadir-rollback-undetected-with-default-vault`. That issue's Impact section says: "With a selected external backup folder the risk is much lower, because the external vault replica is merged as a union at unlock." That holds only if the rolled-back data directory still names the external folder. The folder selection is itself one of the rolled-back files:

- `keys/ranges.dat` (the `SPCRNGE2` payload) holds the directory-selection byte and path. `load_ranges` sets `w.vault_directory` from it alone.
- `build_bind_signer` reads exactly one "own" vault: `<datadir>/vault.bin` when nothing is selected, or `writer_replica(dir)` in the selected folder. Nothing else in the data directory, the installation record or the vault records that a different folder was in use more recently.
- `select_vault_directory` writes the merged vault to the new folder and records the selection in `ranges.dat`. It leaves the previous vault (`<datadir>/vault.bin`, or the replica in the previous folder) where it was, and that file goes stale from then on.

So rolling back the whole data directory in place (filesystem snapshot, file-level backup restore into the same directory, which keeps the directory inode and therefore the installation placement) gives a consistent older set: `bindings.dat`, `keys/tree*`, `keys/highwater`, `ranges.dat` and the vault it names. This happens whenever the snapshot was taken:
- before the user chose the external folder, where the stale `<datadir>/vault.bin` is in the snapshot itself; or
- before the user switched from folder A to folder B, where the snapshot's `ranges.dat` names A and A's replica stopped being updated at the switch.

The current replica in the external folder is never opened, so the union adds nothing. No check fires: the own vault exists, its sequence matches the rolled-back `ranges.dat`, and the placement is unchanged. The next leaf at each address is the snapshot's.

The other recommendation of the in-place issue, "require a backup folder outside the data directory before the first signature", does not close the folder-switch case.

## Attack Scenario and Steps
1. A user creates a wallet, makes payments, and later (as the operator guide recommends) selects `~/CloudDrive/specie` as the backup location. Or they move from folder A to folder B.
2. A filesystem snapshot or file-level backup of the data directory exists from before step 1.
3. After step 1 the wallet signs a payment that does not confirm: it expires during a fee spike, or the broadcast is dropped. The binding is in the external replica and in the current `bindings.dat`.
4. The user rolls the data directory back in place (for example after corruption, or a ZFS/btrfs/Time Machine restore into the same directory).
5. At unlock, `load_ranges` reports no selected folder (or folder A). `build_bind_signer` opens `<datadir>/vault.bin` (or A's replica), both from before step 3. The union adds nothing, and `next_leaf_for` returns the leaf the payment in step 3 used.
6. The next payment from that address signs a different digest under the same leaf. The earlier signature is public if it was broadcast, so the key is disclosed.

**Attack Requirements and Assumptions:**
- A user action that is in scope: restoring an older copy of the data directory into the same location. An adversary who can supply "a stale or altered backup or snapshot" can also cause it.
- A post-snapshot signature that never confirmed. Confirmed spends are fenced by the chain floor.

## Impact on Users
Key disclosure and possible theft for every address with an unconfirmed post-snapshot signature. This affects the users the wallet considers protected, those with an external backup folder. The UI's backup-location display would silently show the old location, which is the only visible hint.

## Technical Details / Code Analysis
```cpp
// wallet/walletd/src/wallet_state_files.cpp:115-142 (load_ranges)
bool load_ranges(WalletContext& w) {
  w.vault_directory.reset();
  ...
  if ((*payload)[1])
    w.vault_directory.emplace(payload->begin() + 2, end);
```
```cpp
// wallet/walletd/src/wallet_signer_setup.cpp:242-249 (build_bind_signer)
  const auto local_dir = sfs::path(w.keys_dir).parent_path();
  const auto dir = w.vault_directory && !w.vault_directory->empty() ? sfs::path(*w.vault_directory) : local_dir;
  w.vault_path = (w.vault_directory ? writer_replica(w, dir) : dir / "vault.bin").string();
  ...
  const auto own = read_own_vault(w, w.vault_path);
```
```cpp
// wallet/walletd/src/wallet_vault_store.cpp:204-218 (select_vault_directory)
  const std::string new_path = writer_replica(w, dir).string();
  ...
    specie::wallet::atomic_write(new_path, seal_vault_merged(w, new_path, true));
  ...
  write_range_state(w, w.vault_sequences, selected);
  w.vault_directory = selected;
  w.vault_path = new_path;
```
The previous own vault is neither removed nor marked as superseded, and nothing outside `ranges.dat` records the selection. `remember_writer` raises the stored sequence only from the vault it actually opened, so it cannot reveal the newer replica it never opened.

## Reproduction
None (no build environment). Suggested test: create a wallet, sign and confirm one payment, then copy the data directory aside. Call `vaultsetlocation <tmpdir>`, sign a second payment, and do not mine it. Replace the data directory's contents in place with the copy (keeping the directory inode), unlock, and send again from the same address. Expect the second and third transactions to share an input leaf.

## Recommendations
- Record the selected backup location, and a monotonic counter raised on every vault write, outside the data directory as well. The installation record under `~/.specie-wallet-installation` is a natural place. At unlock, open every recorded location and take the union.
- When switching locations, write a seed-MAC'd "superseded by <new location>" marker into the old vault or replica, so a rollback that names the old location fails closed.
- In `build_bind_signer`, also scan the selected folder and any previously used folder for replicas with this writer ID, and refuse to sign if any of them has a higher sequence than the vault actually opened.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
