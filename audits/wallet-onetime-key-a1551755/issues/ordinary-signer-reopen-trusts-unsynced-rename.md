# Ordinary signer reopen treats a possibly unsynced bindings.dat rename as durable; only the vault refresh makes it durable (verification gap, no current attack)

**Severity**: Info
**Impact**: No current exploit. When a binding-journal write fails after its rename but before the directory sync, the reopened ordinary signer "burns" the leaf using a file that may not survive power loss. The leaf stays burned durably only because unlock (and replay) always rewrites the vault before any signature leaves. If that coupling were removed, a power loss could bring back a leaf whose replay signature had already been released.
**Validation Status**: Plausible
**Location**: `wallet/core/src/atomic_file.cpp:99-105` (`atomic_write`), `wallet/core/src/binding_sign.cpp:125-135` (`BindOnceSigner::reserve`), `wallet/core/src/binding_store.cpp:423-461` (`BindOnceSigner::load`), `wallet/walletd/src/wallet_signer_setup.cpp:140-146, 332-333` (`backup_needs_refresh`, `build_bind_signer`), `wallet/walletd/src/wallet_replay.cpp:294-296` (`replay_payments`); compare `wallet/core/src/recovery_journal.cpp:121-123`, `wallet/walletd/src/installation_recovery.cpp:137-139, 162-165`, `wallet/walletd/src/installation_lock.cpp:47-49`, `wallet/walletd/src/handoff_stage.cpp:149-150`
**Found by agent:** sub-property-auditor, batch = security-properties.md lines 32, 34, 35, 36 (label D, "Ambiguous or failed commits burn the leaf")
**Violates security property:** `security-properties.md#write-ahead-durability-commit-before-release/ambiguous-or-failed-commits-burn-the-leaf` (and `#write-ahead-durability-commit-before-release/atomic-crash-consistent-file-replacement`)
**In scope of audit?** Yes

## Description
`atomic_write` writes and fsyncs a temp file, renames it over the target and then fsyncs the parent directory. If the rename succeeds but the directory sync fails (for example `open` of the directory fails with EMFILE/ENFILE, or `fsync` on the directory returns EIO), the function throws. The new file is then visible in the page cache but may not survive power loss.

`BindOnceSigner::reserve` handles this case correctly inside the process. It sets `storage_failed_` before the write, keeps the binding in `map_`, and leaves the latch set, so the instance refuses all further signing. The comment says: "A failed write may already have renamed the file. Only reopening resolves that uncertainty."

Reopening does not resolve the uncertainty on the ordinary path. `wallet_lock` followed by `walletunlock` (or a daemon restart without a reboot) rebuilds the signer through `build_bind_signer`. `BindOnceSigner::load` reads `bindings.dat` and gets the renamed, non-durable copy. Nothing on this path syncs `<datadir>` or `<datadir>/keys` before treating that copy as durable state. The paper's rule "ambiguous writes reconciled by preferring to burn ℓ" (`#bx-commit-before-sign`) needs the burn to be durable. A burn that exists only in the page cache is not durable.

Other code that faces the same ambiguity completes the directory sync on open, and says so:
- `RecoveryJournal::reconcile`: "Complete an interrupted anchor rename before consulting or releasing its reservation." (`sync_directory` before reading.)
- `prepare_disaster_recovery` / `open_disaster_recovery`: "A previous attempt may have returned after rename but before the directory sync." (`sync_directory` of the installation and keys directories.)
- `SigningLease::admit_account`: "An earlier admission may have renamed the record without syncing its directory."
- `stage_handoff`: "A previous attempt may have renamed the file and failed to sync its directory."

The ordinary signing journal (`bindings.dat`), the tree cursor files and `keys/highwater` have no such step.

### Why there is no current attack
After reopen, the only way to release a signature for the reloaded binding is exact replay (`rebroadcast` → `replay_payments` → `reconstruct_wire` → `BindOnceSigner::resign`). Two adjacent mechanisms make the binding durable before that signature can leave:
1. `build_bind_signer` calls `backup_needs_refresh(w, own)`. That compares the vault's bindings with `journal_snapshot()`. The reloaded binding is not in the vault (the failed reservation never reached `autosave_vault`), so unlock runs `autosave_vault(w, false, true)`. That write is required: a failure aborts the unlock. It stores the binding inside the vault through a fully synced `atomic_write`. When the vault is `<datadir>/vault.bin`, its directory fsync also makes the pending `bindings.dat` rename durable. When the vault is elsewhere, the vault copy is merged back by `load_own_vault` at the next unlock, and a missing own vault refuses unlock.
2. `replay_payments` calls `autosave_vault(w, false, true)` before every `chain->broadcast` (`wallet_replay.cpp:294-296`).

So the leaf is durably burned before any signature for it is released. This holds because of the vault coupling, not because reopen establishes durability.

## Attack Scenario and Steps
Hypothetical. It needs one of the two vault writes above to be removed or made conditional:
1. A `send` reserves leaf L for digest d1. `atomic_write(bindings.dat)` renames, then `sync_directory(<datadir>)` fails (EMFILE). `reserve` throws with the signer latched. No signature exists.
2. The operator relocks and unlocks. `load()` returns the binding (L, d1) from the page cache.
3. (Only if no vault write happens first) `rebroadcast` regenerates and broadcasts the signature for d1 at L.
4. Power is lost before the filesystem commits the rename. After reboot `bindings.dat` is the old file. The tree cursor for the address was never advanced (`sign_reserved` never ran) and `keys/highwater` was never raised. `next_leaf_for` returns L.
5. A new payment signs d2 at L. Two signatures exist on one WOTS+ leaf.

Step 3 cannot happen today, because steps (1) and (2) of "Why there is no current attack" write the vault first.

**Attack Requirements and Assumptions:**
- A directory-sync failure after a successful rename (fd exhaustion or a directory I/O error). Power loss inside the filesystem's commit window.
- A code change that skips the unlock-time vault refresh or the replay-time vault save, for example a "skip refresh if vault unavailable" relaxation, a front end that rebroadcasts its own way, or a recovery-style replay path without a vault.

## Impact on Users
None today. This records a reliance on something the code does not state: the ordinary path is crash-safe after an ambiguous rename only because of vault writes that exist for a different reason (backup before broadcast).

## Technical Details / Code Analysis
`wallet/core/src/atomic_file.cpp:99-105`:
```cpp
  fire("pre_rename");
  if (::rename(tmp.c_str(), path.c_str()) != 0)
    fail("rename");
  cleanup.pending = false;
  fire("post_rename");

  sync_directory(dirname_of(path));   // throws after the rename is already visible
```
`wallet/core/src/binding_sign.cpp:125-135`:
```cpp
void BindOnceSigner::reserve(std::map<Path, Binding> batch) {
  ...
  // A failed write may already have renamed the file. Only reopening resolves that uncertainty.
  storage_failed_ = true;
  map_.merge(batch);
  persist();
  storage_failed_ = false;
}
```
`wallet/core/src/binding_store.cpp:423-428` (reopen reads whatever is visible, with no directory sync):
```cpp
void BindOnceSigner::load() {
  map_.clear();
  if (store_path_.empty())
    return;
  std::vector<uint8_t> raw;
  const ReadStatus rs = read_file_status(store_path_, raw);
```
`wallet/core/src/recovery_journal.cpp:117-123` (what the recovery path does instead):
```cpp
void RecoveryJournal::reconcile(const std::string& store) {
  ...
  state_ = read();
  // Complete an interrupted anchor rename before consulting or releasing its reservation.
  sync_directory(head_.parent_path().string());
```
`wallet/walletd/src/wallet_signer_setup.cpp:332-333` (the adjacent mechanism that closes the gap today):
```cpp
  if (backup_needs_refresh(w, own))
    autosave_vault(w, false, true);
```
`wallet/walletd/src/wallet_replay.cpp:294-296`:
```cpp
    if (w.signer && !recovering)
      autosave_vault(w, false, true);
    bool threw = false;
```

## Reproduction
Fault injection, with a test build. Use the existing crash hook in `atomic_write`: at `pre_dirsync`, throw for `bindings.dat`. Then:
1. Drive one `send` so that `reserve` fails at `pre_dirsync`.
2. Relock and unlock. Assert that `sync_directory(<datadir>)` happens before `BindOnceSigner::load` returns. Today it does not. Note that the unlock-time `autosave_vault` is the first operation that fsyncs a directory.
3. Disable the unlock refresh (`backup_needs_refresh` → false) and the replay `autosave_vault`. Then `rebroadcast` and simulate power loss by restoring the pre-rename `bindings.dat` (as `dm-flakey` or `dm-log-writes` would). Show that `next_leaf_for` returns the replayed leaf.

## Recommendations
On ordinary reopen, call `sync_directory` on the data directory and on `keys/` before `BindOnceSigner::load` and `KeyManager::open` read signing state. That matches `RecoveryJournal::reconcile` and the installation-record paths. Alternatively, persist the in-memory map again (an `fsync`ed rewrite) before clearing a latch. Document in `binding.h` that the vault refresh at unlock is part of the ambiguity-resolution argument if that coupling is kept.

## Validation Information
