# Sub-property Audit Run: write-ahead durability siblings (crash and storage edges)

**Batch**: security-properties.md "Write-ahead durability (commit before release)", children at lines ~38-42 (A-D below). Each child is argued from the code it names. Earlier runs (`2026-12-20-owner-path-and-write-ahead-children.md`, `-1400.md`, `-1422.md`) were used as research only. Every step cited below was re-read in this run.

**Items audited**:
- A (Multi-file commit consistency): the argument closes. `bindings.dat` is the single anchor file of every reservation. It carries the binding, payment ID, delegated charge, Band-3 bitmap and freezes in one atomic write, and it is committed before any other file of the reservation. Bindings are never pruned. `next_leaf_for` takes the maximum of the highest bound leaf + 1, the tree cursor and the high-water floor, so any crash between files leaves a next leaf above every leaf that can have signed. Cited: `binding_sign.cpp:56-152`, `binding.cpp:152-188`, `binding_store.cpp` `persist_records`.
- B (Backup vault updated before first broadcast): the argument closes for every ordinary release path. `PreparedSpend::sign` runs a required `autosave_vault` (fsync, rename and directory sync of the configured replica, merged with the on-disk replica) before it returns. Every broadcaster (send, bridge lock, sweepowner, consolidate, background twin sweep) goes through it. Replay saves the vault before each broadcast, and a locked replay sends only wires written after a successful save. Recovery installations write no backup by design (see Ambiguities).
- C (Recovery journal publication is crash-safe): the argument closes. The order is `.next` (durable) → head (durable) → rename → directory sync, under a per-head flock. `reconcile` syncs the directory, then accepts the store only if its hash equals the head's file hash or, failing that, `.next` equals it (and promotes it). Anything else throws `RECOVERY_JOURNAL_UNVERIFIED`. `verify` runs before every commit and before and after every recovery signature. Cited: `recovery_journal.cpp:61-148`, `binding.cpp:19-24`, `recovery_sign.cpp:77-118`.
- D (Storage semantics hold where signing state lives): **gap, filed (Low)** `datadir-exclusion-and-durability-unchecked-on-network-filesystems`. Nothing refuses network, FUSE or cloud filesystems. Ordinary-signer exclusion is a directory `flock`, which is host-local on NFS and CIFS, and copy protection is keyed on path, `st_dev` and inode. The local-disk part of the argument closes, and backups in sync-client folders are correctly not treated as off-device durable.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Single anchor file per reservation`. Every safety record of a reservation that decides a later leaf choice (binding, payment ID, delegated charge, recovery bitmap, freezes) lives in one atomically replaced file, and the other files of the reservation (tree, high-water, `used.dat`, vault, wire) are written after it. The argument closes.
- Inside A: `Max-of-sources tolerates losing any one file at its own replace point`. At the instant any one of `bindings.dat`, `keys/tree*` or `keys/highwater` is being replaced, the other two already cover every leaf that can have produced σ. So even a filesystem whose rename is not atomic (FAT/exFAT) that loses that one file falls back to a next leaf at or above the true one. The argument closes for single-file loss. Simultaneous loss is the rollback class (existing issue).
- Inside B: `Locked rebroadcast releases only wires created after a successful required save`. The argument closes: `persist_wire` is reached only from `PreparedSpend::broadcast`, after `sign` returned, or from handoff `materialize` (receiver tickets refuse locked replay).
- Inside B: `Missing configured replica blocks unlock and signing`. The argument closes (`wallet_signer_setup.cpp` "configured signing-range vault is missing" when `!own && previously_claimed && !new_writer`, and `seal_vault_merged` when `vault_replica_expected`).
- Inside D: `Cross-host exclusion of ordinary signers`. **Gap**, filed.
- Inside D: `Backup in a sync-client folder is not treated as off-device durable evidence`. The argument closes. It is documented (restore-trust-model.md:64, operator guide step 2), and vault import "does not clear the restore restrictions".
- Inside D: `Durability barrier validated for the filesystem`. **Gap**, folded into the filed issue: no check that fsync or directory fsync reach stable storage on NFS with an `async` export, FUSE or cloud-provider mounts.

**Context loaded**:
- code-locations / code: `wallet/core/src/atomic_file.cpp` (all), `recovery_journal.cpp` (all), `binding.cpp` (constructor, `next_leaf_for`, `journal_snapshot`, `find_request`), `binding_sign.cpp` (all), `binding_store.cpp` (`decode_signing_journal`, `persist_records`, `load`), `recovery_sign.cpp:60-140`. `wallet/walletd/src/wallet_spend.cpp` (all), `wallet_vault_store.cpp` (all), `wallet_replay.cpp:180-326`, `wallet_rpc_history.cpp` (`rebroadcast`), `wallet_rpc_payment.cpp:240-300`, `wallet_rpc_sweeps.cpp:60-230`, `wallet_rpc_context.cpp` (sync tick), `wallet_signer_setup.cpp:40-345`, `wallet_restore.cpp` (all), `handoff_activation.cpp:19-200`, `handoff_state.cpp:60-90`, `installation.cpp:145-260`, `installation_recovery.cpp` (all), `installation_storage.cpp:60-130`, `installation_lock.hpp`, `installation_directory.cpp`, `wallet_unlock.cpp:200-214`, `main.cpp:255-290`.
- spec-statements: `#ws-write-ahead-persistence`, `#ws-wr-writeahead`, `#ws-backup-trust-model`, `#ws-no-peer-replica-scan`, `#bx-assumption-a1-a2`, `#bx-commit-before-sign`, `#bx-durable-state-components`, `#ff-recovery-journal-publication`, `#ff-device-ticket-recovery-head`, `#ws-wr-cursor-verified-resumption`, `#og-backup-location-autosave`, `#og-vault-missing-write-failed`, restore-trust-model "Selecting a backup folder" (spec-statements.md:1139). Also wallet spec §Backup persistence (tex 532-560) read directly.
- failure-modes: lines 52-66 (leases and locks, barriers, failed writes, multi-file ordering), 182-188 (Band-3 commit and journal publication), 228-242 (backup location and backup-before-broadcast), 23 (old replica satisfies the gate), 141 (absent cursor file), 429-433 (read collapse).

**Argument summary**:

*A — Multi-file commit consistency.*
1. Claim (strongest reading): for every reservation (ordinary, change, sweep, bridge lock, consolidation, delegated payment, Band-3), killing the process or losing power between any two of its file writes, or between the writes and the release, leaves a combination of files from which no restart offers a leaf at or below one that may have signed.
2. Files a reservation touches, in program order (`PreparedSpend::sign` → `sign_tx` → `bind_inputs`):
   - (i) `keys/keychain` + `watchonly`, via `commit_change`. Before `reserve` (or in `prepare_change` for delegated payments, still before `reserve`).
   - (ii) `bindings.dat`, via `reserve` → `persist` → `atomic_write` (or `RecoveryJournal::commit`).
   - (iii) `used.dat` (and paid outputs), via `on_reserved` → `persist_used`.
   - (iv) `keys/tree<c>_<i>`, then `keys/highwater`, inside `sign_at`'s persist callback (`wallet_signer_setup.cpp:185-191`). σ exists only on the stack until this callback returns.
   - (v) Vault replica, plus `ranges.dat` writer sequence and `vault.fresh`, via the required `autosave_vault`.
   - (vi) `pending/<txid>`, via `persist_wire`, then `chain->broadcast`.
3. The anchor is (ii). It holds the full binding: digest, replay blob, input slots, `request` (payment ID) and `request->charge` (delegated charge, assigned by `check_delegated_budget(map_, …)` inside the signer lock, `binding_sign.cpp:93-106`). It also holds freezes and the recovery bitmap (`append_journal`). One `atomic_write` covers all of them. A multi-input batch is merged and persisted in one `reserve` call. No binding-removal code exists: grep for `map_.erase`, `prune` and `forget` in `binding*.cpp` finds only `sig_cache_` erase.
4. Restart rule: `next_leaf_for` = max(range lo, highest bound leaf in range + 1, max(tree cursor, `floor_for` high-water)) (`binding.cpp:169-185`). Crash cases:
   - Before (ii) is durable: no σ was computed, because `sign_reserved` runs after `reserve` returns, so any leaf is safe.
   - After (ii), before (iv): the binding gives highest + 1. The stale tree and high-water are dominated.
   - After the tree write, before the high-water write: tree and binding both dominate.
   - After (iv), before (v): local files are complete. The vault lags, but nothing was broadcast, and unlock forces a refresh (`backup_needs_refresh` → required autosave).
   - After (v), before (vi): the binding stays replayable, and the wire is reconstructed from the binding.
   - (iii) missing: inputs are still refused by `coin_bound_in_replay` / `has_input_reservation`, which read `map_`. The next leaf is unaffected.
   - Payment-ID retry: `find_request` reads `map_`, so it is consistent with the binding. Delegated window: computed from `map_` charges, so it is consistent too.
5. Band-3: bitmap, digest, slots and intent are in the same journal bytes, committed through `RecoveryJournal::commit` (see C). `used.dat` follows.
6. Restore with `replace_local_state` (`wallet_restore.cpp:200-287`) deletes the files of a seed that does **not** match the phrase being restored, with no directory sync. It is reached only after `overwrite=true` and after `restore.pending` is durably written. A crash mid-wipe leaves the old seed's state partially deleted, and that state is not used to sign for the new seed (its MACs fail). Reopening under the old seed finds the ticket, `device_id` and `ranges.dat` deleted first, and refuses ordinary signing (copy-protection bootstrap refusal at `installation.cpp:249-256`). This is not reuse. It is the availability or overwrite class the user explicitly armed. Noted, not filed.
7. Failure-mode cross-check: line 65 (inverted ordering) does not occur; the order is binding → tree → high-water → vault → wire. Line 66 (crash between files) is covered by 4. Line 141 (absent tree file treated as fresh) is dominated by the binding and high-water. The reopen-after-ambiguous-rename subtlety is the existing Info `ordinary-signer-reopen-trusts-unsynced-rename`; it is not re-filed.
8. Test to confirm: install `set_crash_hook` at `post_rename` / `pre_dirsync` for each of `bindings.dat`, `keys/tree*`, `keys/highwater` and the vault in turn during `send`. Restart and assert that `next_leaf_for(owner) > every leaf whose σ could have been computed`, and that `send` with a different digest returns `AlreadyBoundToOther` or a fresh leaf. For power loss, replay with dm-log-writes at each flush point.

*B — Backup vault updated before first broadcast.*
1. Claim: before the first `chain->broadcast` of a newly signed transaction, the configured replica (`vault.bin` or the selected folder's writer file) durably holds its binding. A failed save withholds the transaction with inputs bound.
2. Gate: `PreparedSpend::sign` (`wallet_spend.cpp:173`) calls `autosave_vault(w, true, /*required=*/true)`. It throws if the signer is missing, the vault key is not ready or the path is empty (`wallet_vault_store.cpp:222-225`). `seal_vault_merged` reads and merges the on-disk replica, and throws if a replica is expected but missing. `seal_writer_snapshot` calls `journal_snapshot()`, which throws while `storage_failed_` is set (`binding.cpp:123-128`). `remember_writer` durably reserves the sequence. `atomic_write` then does fsync + rename + directory fsync, and any exception propagates because `required` is set (`:237-239`). After the save, the freeze re-check (`wallet_spend.cpp:174-179`) withholds if the merge froze an input owner.
3. All ordinary broadcasters were enumerated by grepping `broadcast(` in `walletd/src`: `send` (`wallet_rpc_payment.cpp:281-292`), `bridgelock` (`wallet_rpc_bridge.cpp:159-167`), `sweepowner` / background `sweep_ready_twins` → `sweep_selected` (`wallet_rpc_sweeps.cpp:81-83`), `consolidate` (`:209-211`). Each releases only a `PreparedSpend` produced by `sign`. `PreparedSpend::broadcast` writes the wire before the node call. No RPC returns σ or the wire.
4. Grandchild "Every release path honors the backup gate":
   - Replay (`wallet_replay.cpp:294-299`) runs `autosave_vault(w, false, true)` before each broadcast when unlocked.
   - Locked replay sends only `pending/` wires. These are written only by `PreparedSpend::broadcast` (after a successful required save) and by handoff `materialize`. Wires installed on a receiver were saved by the source before its first broadcast, and a locked receiver refuses replay (`has_handoff_receiver_ticket`, `:235-236`).
   - A σ left in `sig_cache_` after a failed save can leave only through replay, which saves first, or through `resign`/`regenerate_` under the same digest.
   - Handoff source: retired, so there is no signer.
   - Recovery: see Ambiguities.
5. Failure-mode cross-check: line 237 (non-fatal save on a signing path) holds; the only non-required saves are `import_vault` and the lines in `wallet_signer_setup` reached before any signing, and neither releases σ. Line 239 (background path) holds: the twin sweep uses `sign`. Line 240 (stored wires) and line 241 (retained σ) hold, per 4. Line 23 (old replica satisfies the gate) holds: the save always rewrites the replica from the live journal merged with the old one, so an old replica cannot satisfy it.
6. Test to confirm: point the backup folder at a read-only or full filesystem. `send` must fail with the inputs bound and no wire in `pending/`. Then `rebroadcast` (unlocked) must fail until the folder is writable, and a locked `rebroadcast` must find no wire.

*C — Recovery journal publication is crash-safe.*
1. Claim: for a recovery installation, at every crash point of `commit`, a restart either (a) reconstructs exactly the last committed journal, or (b) has a journal that never carried a σ, or (c) refuses fresh and replay signing until reconciled. No path selects a stale journal while a later reservation's σ may exist.
2. `commit` (`recovery_journal.cpp:137-148`), under `JournalLock` (flock on `<head>.lock`): `verify` (head on disk == `state_` and hash(store) == `state_.file`) → `atomic_write(store.next)` (durable) → `write(head)` = `atomic_write(head)` (durable, MAC'd and scoped to the destination and ticket filename) → `rename(.next, store)` → `sync_directory(store dir)` → `state_ = next`. σ is computed only after `commit` returns (`reserve` → `persist_records`; `sign_bound_recovery` verifies before and after signing).
3. Crash table (head H, store S, candidate N):
   - Before the head is durable: H old, S old, so S matches. The new reservation had no σ. A stale N is ignored and overwritten next time.
   - Head durable, before rename: H new, S old, N new. `reconcile` promotes N.
   - Rename visible but not directory-synced: after power loss, either (S new) or (S old, N new), and both are accepted. Without power loss, `reconcile` syncs the directory first.
   - Commit throws after the head rename: `state_` is not advanced. The next `verify` sees head ≠ `state_` and throws, and `storage_failed_` is also set by `reserve`. Reopen → `reconcile` promotes.
   - Any other combination (S and N both ≠ H.file, or H.file absent with S present) throws `RECOVERY_JOURNAL_UNVERIFIED` from the constructor, so the signer cannot be built.
4. "Mismatch prevents fresh signing": `recovery_use` calls `verify` (throws) or returns Unverified when latched. `sign_recovery_leaf` refuses Unverified. `sign_bound_recovery` (exact replay) also verifies, so even replay stops on a mismatch, which is stricter than the spec. A missing head (`existing_recovery_head` returns empty) means no journal and Unverified, so only exact replay is allowed (`#ws-wr-cursor-verified-resumption`).
5. Handoff receiver (`install_retired_handoff` → `initialize_recovery_head` → `materialize`): the signer constructor reconciles. `adopt_bindings` / `checkpoint_journal` commit through the journal. The transferred coverage is committed last through a second `RecoveryJournal` (`handoff_activation.cpp:120-132`). A crash before the coverage commit leaves no coverage, so the receiver is classed BlindRepeat (conservative), and a retry re-runs idempotently because the state is still `InstallingRecovery`.
6. Failure-mode cross-check: line 186 (head selects a journal that omits the reservation) does not occur, because the candidate is durable before the head. Line 182 (Band-3 commit not through an fsync path) does not occur. The interaction of head and store across directories is covered by the separate directory syncs.
7. Test to confirm: crash hooks at `pre_rename` / `post_rename` / `pre_dirsync` for each of the three `atomic_write`/rename steps in `commit`. On restart assert either that `recovery_use()` is the pre-commit value with no σ, or that the store equals the new journal. A manually corrupted `.next` with H new must throw.

*D — Storage semantics hold where signing state lives.*
1. Claim: on every filesystem that holds the datadir, `keys/`, the installation directory or the backup folder, (a) fsync and directory fsync are real barriers, (b) rename is atomic, (c) the datadir and lease locks exclude other processes on any host that can open the same directory; or the location is refused or treated as non-durable.
2. Local POSIX filesystems: (a) and (b) are argued in the earlier run, and `atomic_write` is re-read here. `F_FULLFSYNC` is used on Apple. (c): the datadir flock excludes processes on the same host.
3. Backups in a sync-client or removable location: the save confirms a local write only, and this is documented. A missing replica blocks unlock and signing. Importing never clears restore holds. A FAT rename losing the replica blocks unlock (fail closed). This part closes.
4. **Gap**: no code checks the filesystem type (grep of `statfs|fstatfs|f_type|MNT_LOCAL|f_fstypename` finds nothing).
   - `lock_datadir` flocks a directory fd, and on Linux NFS and CIFS that lock is host-local, because the directory file operations have no `.flock` handler.
   - `SigningLease` is shared for ordinary signers.
   - `placement()` = path + `st_dev` + `st_ino`, and the installation directory is `$HOME`-relative. On a shared NFS home, two hosts can both open as the primary.
   - The second line of defense is the vault merge in `refresh_signing_replicas` and the required post-sign autosave. It catches the race unless the two autosaves overlap (the read-merge-write is not locked across hosts).
   - A cloud-synced datadir adds rollback by the sync client (existing rollback issue).
   Filed: `datadir-exclusion-and-durability-unchecked-on-network-filesystems` (Low; a key-disclosure impact behind configuration and timing preconditions).

**Issues filed**:
- `/workspace/audits/wallet-onetime-key/issues/plausible/datadir-exclusion-and-durability-unchecked-on-network-filesystems.md` (Low)

Existing issues referenced, not re-filed: `ordinary-signer-reopen-trusts-unsynced-rename` (A, reopen after an ambiguous rename), `in-place-datadir-rollback-undetected-with-default-vault` (D, rollback of a cloud-synced datadir by the sync client), `signed-wires-persisted-cleartext-before-broadcast` (B, `persist_wire`).

**Unanchored findings**: none.

**Out-of-scope observations**:
- `record_paid_outputs` / `persist_used` run in `on_reserved`, after the binding. A crash between the two leaves an invoice not marked paid. A retry without a payment ID could pay the invoice twice under fresh leaves. That is a double payment, not leaf reuse or stranding. I did not check whether `load_invoices` rebuilds paid invoices from bindings at startup.
- `persist_watchonly` swallows write errors (`wallet_unlock.cpp` "non-fatal"). It affects only the watch-only manifest.

**Out-of-batch findings** (bear on the main property, other labels):
- Recovery installations never write a backup vault: `require_vault_writer` throws for them, and `PreparedSpend::recovery` broadcasts after the journal commit with no backup step. `#ws-write-ahead-persistence` has no recovery exception in its wording. The operator guide documents the consequence of losing the recovery journal (REPEAT with acknowledged collision risk). I treat this as intentional design and did not file. A design-auditor pass on "Band-3 reservation is committed atomically before signing" / "Recovery coverage is continuous" could decide whether a recovery-side passive backup is expected.

**Items to add to enumeration lists**:
- **To `security-properties.md`**: under "Storage semantics hold where signing state lives":
  - `Cross-host exclusion of ordinary signers — the datadir lock and installation identity distinguish and exclude processes on different hosts that can open the same directory (shared network homes), not only processes on one host.`
  - `Replica read-merge-write is serialized — concurrent writers of one vault replica cannot both read it before either writes.`
- **To `failure-modes.md`**: under "Exclusive-authority leases, locks and tickets fail to exclude":
  - `The exclusion lock is flock on a directory fd, which network filesystems implement host-locally, so two hosts sharing a datadir both acquire it.`
  - `Copy detection keys on path, device number and inode, which can coincide for one network-mounted directory seen from two hosts.`
  Under "Backup is not updated durably before first broadcast": `Two writers of the same replica race read-merge-write, so neither sees the other's binding and both pass the backup gate.`
- **To `code-locations.md`**:
  - `wallet/walletd/src/wallet_unlock.cpp` `lock_datadir()` lines 200-214 (already listed in summary form at line 784; add the directory-fd/flock detail).
  - `wallet/walletd/src/installation_directory.cpp` `installation_directory()` lines 9-14 ($HOME-relative installation state).
  - `wallet/walletd/src/installation_storage.cpp` `placement()` lines 111-119.
  - `wallet/walletd/src/wallet_vault_store.cpp` `seal_vault_merged()` / `autosave_vault()` lines 160-244 (unlocked read-merge-write).
  - `wallet/core/src/binding_sign.cpp` `bind_inputs()` lines 91-112 (delegated charge assigned inside the reservation).
- **To `spec-statements.md`**: wallet spec §Encrypted vault opening (tex ~506-510): "The vault … storing: (i) the binding map (…, including optional caller payment IDs and delegated spending charges, safety-critical), (ii) observed or reserved disaster-recovery leaves …, (iii) persisted double-sign and range-conflict freezes …". This defines which records must be in the backup, and B's argument cites it.

**Missing from targets**: Linux kernel `fs/nfs/dir.c` / `fs/smb/client/cifsfs.c` (to cite directory `file_operations` lacking `.flock`). The NFS claim rests on my knowledge of the kernel, not on in-tree source. It is not needed in `targets/`; the reproduction in the issue settles it empirically.

**Ambiguities / uncertainties**:
- B's grandchild lists "recovery" as a release path that must honor the backup gate. The code deliberately has recovery installations write no backup and relies on the local journal plus REPEAT semantics. I treat the gate for recovery as "journal commit before release", which holds (C). A strict reader of `#ws-write-ahead-persistence` may disagree.
- D's issue depends on `st_dev` coinciding across NFS clients. That is plausible on identically provisioned hosts but not guaranteed. Where it differs, the result is a denial of service (H2 overwrites the shared `device.ticket` and refuses signing), not reuse.
- macOS: behaviour of `flock` and `F_FULLFSYNC` on SMB/AFP/NFS mounts was not verified.
