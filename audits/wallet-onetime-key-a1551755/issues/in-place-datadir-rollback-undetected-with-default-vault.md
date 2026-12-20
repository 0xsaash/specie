# Rolling back the data directory in place (default in-directory vault) is neither detected nor fenced, so leaves of unconfirmed post-snapshot signatures are reused

**Severity**: Low
**Impact**: A user on the default configuration restores an older copy of the wallet data directory into the same directory. Filesystem snapshot rollbacks (ZFS, btrfs) and file-level backup restores into the existing folder both do this. The wallet then resumes signing at the old cursors. Any signature made after the snapshot that never confirmed (expired, dropped, withheld, unbroadcast) has its leaf signed again for a new digest, disclosing the key.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_signer_setup.cpp:161-373` (`build_bind_signer`), `wallet/walletd/src/installation_storage.cpp:111-120` (`placement`: path, `st_dev`, `st_ino`), `wallet/core/src/binding.cpp:152-188` (`next_leaf_for`), `wallet/walletd/src/wallet_vault_store.cpp:220-244` (`autosave_vault`, default `vault.bin` in the data directory)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 97 (Restore, rollback and recovery from lost state)
**Violates security property:** `security-properties.md#restore-rollback-and-recovery-from-lost-state/whole-state-rollback-is-detected-or-safely-bounded`
**In scope of audit?** Yes

## Description
The next-leaf rule takes the maximum over the tree cursor, the bound leaves, the high-water floor and the chain-observed floor. By default all the local inputs live in one directory: `bindings.dat`, `keys/tree*`, `keys/highwater`, `keys/ranges.dat`, and the vault at `<datadir>/vault.bin` (`build_bind_signer`: `dir = local_dir` when no backup folder is selected).

Nothing outside the data directory records ordinary signing progress:
- the installation record changes only on bootstrap, handoff and reclaim;
- the recovery journal head exists only for recovery installations;
- the external vault replica exists only if the user selected a backup folder.

Copy detection compares the directory's path, `st_dev` and `st_ino` (`placement`). Restoring files into the existing directory keeps all three. Rolling back a ZFS or btrfs dataset also keeps device and inode numbers.

After such a rollback, unlock succeeds and the wallet has no signal that it went back in time:
- `chain_check_pending` compares the old `last_scanned_hash` with the node's block at the old height, which still matches.
- Sync then raises floors only for spends that confirmed after the snapshot.
- Unconfirmed or never-broadcast signatures made after the snapshot are invisible. `next_leaf_for` returns their leaves again.

The design paper excludes "full-disk state rollback of an active signer" (assumption A4, `#bx-assumption-a4-no-rollback`). This audit's property brings "restore of an older backup or snapshot (rollback)" into scope, and the sub-property accepts "detected, fenced, or documented as a hazard".

Operator-facing documents do not tell users that restoring or rolling back the data directory can reuse keys. They cover OS-account cloning (copy evidence), recovery journals, and a sentence in `file-formats.md` that "a MAC cannot distinguish a current file from an older authentic copy; the wallet specification defines the signing and restore obligations across rollback". The wallet specification itself states no rollback obligation beyond the high-water floor, which is stored in the same directory.

## Attack Scenario and Steps
1. A user runs walletd with the default vault (no backup folder selected) on a machine with automatic filesystem snapshots, or with a file-level backup tool.
2. The user makes payment P1 at `(change, index, leaf L)`. It is bound, the cursor and high-water are written to `L+1`, the vault autosaves, and it is broadcast. P1 later drops from the mempool (fee, eviction) or the node rejected it, so it never confirms. Anyone who saw the broadcast (the node, a peer, a relay) holds σ₁.
3. The user rolls the data directory back to a snapshot taken before step 2. Examples: "revert to previous state" after an OS update, or a restore from backup after a disk problem.
4. Unlock succeeds and nothing flags the rollback. The next payment P2 from the same address gets `next_leaf_for = L` and signs a different digest.
5. Whoever holds σ₁ and σ₂ forges a spend from that address.

**Attack Requirements and Assumptions:**
- A user action that the property lists as in scope (restoring an older backup or snapshot) on the default configuration.
- An observer of the earlier broadcast. Any relaying node or the connected node qualifies.

## Impact on Users
Key disclosure for every address that signed something unconfirmed between the snapshot and the rollback. With a selected external backup folder the risk is much lower, because the external vault replica is merged as a union at unlock. The default configuration has no independent source.

## Technical Details / Code Analysis
`wallet/walletd/src/wallet_signer_setup.cpp:241-244`:
```cpp
  const auto local_dir = sfs::path(w.keys_dir).parent_path();
  const auto dir = w.vault_directory && !w.vault_directory->empty() ? sfs::path(*w.vault_directory) : local_dir;
  w.vault_path = (w.vault_directory ? writer_replica(w, dir) : dir / "vault.bin").string();
```
The vault, bindings, tree cursors and high-water are all under `<datadir>`.

`installation_storage.cpp:116` builds the placement from `path + st_dev + st_ino`, which an in-place restore keeps.

`CoinTracker` takes leaf evidence only from blocks (`coin_tracker.cpp:123-128`), not from the mempool, so even a still-pending P1 does not raise the floor.

## Reproduction
None. Suggested test: copy the data directory to a scratch location, then sign and broadcast a payment. Make the node drop it (or never mine it). Stop walletd, copy the old files back into the same directory (keeping the inode), restart, unlock, and send a different payment from the same address. Check that the new binding is at the same leaf as the dropped one.

## Recommendations
- Keep a monotone per-installation signing counter or high-water outside the data directory, for example in the installation record under `~/.specie-wallet-installation`, raised before release. Refuse to sign, or force a Tier-2-style fence and stride, when the data directory is behind it.
- Alternatively, require a backup folder outside the data directory before the first signature, so the union merge always has an independent source.
- At minimum, document in the operator guide that restoring or rolling back the wallet data directory in place can reuse one-time keys, and give the safe procedure (Tier-2 reclaim in a fresh directory).

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
