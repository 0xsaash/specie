# Signing-state exclusion and durability are not checked on network or cloud-synced filesystems

**Severity**: Low
**Impact**: When the data directory and the OS-account installation directory sit on a shared network filesystem (for example an NFS-mounted home on two hosts), two walletd processes can both hold the "exclusive" datadir lock and both sign as the same primary installation. Overlapping payments can then put two different digests under one leaf and broadcast both, which discloses the WOTS+ key.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_unlock.cpp:200-214` (`lock_datadir`); `wallet/walletd/src/installation_lock.hpp:15-55` (`DirectoryLock`, `SigningLease`); `wallet/walletd/src/installation_storage.cpp:111-119` (`placement`); `wallet/walletd/src/installation_directory.cpp:9-14`; `wallet/core/src/atomic_file.cpp:37-114`; `wallet/walletd/src/main.cpp:269-290`
**Found by agent:** sub-property-auditor, batch = security-properties.md#write-ahead-durability (children: multi-file commit consistency, backup before first broadcast, recovery journal publication, storage semantics)
**Violates security property:** `security-properties.md#write-ahead-durability/storage-semantics-hold-where-signing-state-lives`
**In scope of audit?** Yes

## Description

The sub-property requires one of two things for every filesystem that holds signing state. Either fsync, directory sync, atomic rename and file locking behave as durability and exclusion require, or such locations are refused or not treated as durable. The code does neither for the data directory and the installation directory:

- No filesystem-type check exists anywhere in `wallet/core/src` or `wallet/walletd/src`: no `statfs`/`fstatfs`, no `f_type` or `f_fstypename`, no `MNT_LOCAL`. Any `--datadir` is accepted, apart from a symlink check. The installation directory is `$HOME/.specie-wallet-installation` (`installation_directory.cpp:13`), so it sits on whatever filesystem holds the home directory.
- Cross-process exclusion between two ordinary signers on one datadir rests only on `lock_datadir`. That is a non-blocking `flock(LOCK_EX)` on a **directory** fd (`wallet_unlock.cpp:200-214`). Its error text states the stakes: "Two processes on one datadir would REUSE one-time keys". The installation `SigningLease` is taken `LOCK_SH` for ordinary signers (`installation_lock.hpp:44`), so it never excludes a second ordinary signer. `DirectoryLock` is held only while records change.
- On Linux NFS and CIFS, directory file operations have no `.flock` handler (`nfs_dir_operations` / `cifs_dir_ops`). `flock(2)` on a directory fd therefore falls back to the generic VFS lock, which is **local to the host**. Two hosts mounting the same export both get `LOCK_EX` on the same datadir.
- Copy protection is the remaining backstop: `placement()` hashes `canonical(path) ‖ st_dev ‖ st_ino`. On a shared NFS home with the same working directory or `--datadir`, the path and inode (the NFS fileid) are identical on both hosts. `st_dev` for an NFS mount is an anonymous device number allocated per host (`0:N`, lowest free minor). On identically provisioned hosts, which is common for autofs-mounted homes, it can coincide. Both hosts then read the same `~/.specie-wallet-installation` record and the same `keys/device.ticket`, and both open as the registered primary signer.
- Durability barriers are not validated either. `atomic_write` trusts `fsync`/`F_FULLFSYNC` and directory fsync to mean durable. `nfs_fsync_dir` and an `async` NFS export (or FUSE and cloud-provider mounts) can acknowledge before the server has stable storage. Nothing refuses or warns. For a datadir inside a cloud-sync client folder (Dropbox, iCloud Drive, OneDrive), the sync client can replace `bindings.dat`, `keys/highwater` and `keys/tree*` together with older or conflicting versions. That is the rollback class already filed as `in-place-datadir-rollback-undetected-with-default-vault`, reached here without any attacker action.

Backups are handled differently and are not part of this finding. The backup vault in a cloud folder is explicitly documented as "a successful save confirms a local write" (`wallet/docs/restore-trust-model.md:64`, operator guide step 2). Importing it never clears restore restrictions, so it is not treated as durable off-device evidence.

## Attack Scenario and Steps

1. A user (or an operator running a payment service) keeps their home directory on NFS, as is common on managed Linux fleets. They run `specie-walletd` from the home directory, with the default datadir `./specie-walletd-data` (`main.cpp:90`) or an explicit `--datadir` under `$HOME`.
2. walletd is started on host H1, and later on host H2 too (failover, a second workstation, a mistaken duplicate service unit). On H2, `lock_datadir` succeeds because the directory flock is host-local. `register_wallet_device` / `open` compute `placement()`; with coincident `st_dev` it matches the ticket, and H2 opens as the primary. `SigningLease(LOCK_SH)` succeeds on both.
3. Both processes unlock. Each `BindOnceSigner` loads `bindings.dat` into its own `map_`. Each `KeyManager` holds its own tree cursor, and each `WalletContext` holds its own `highwater`.
4. H1 sends payment P1. `next_leaf_for` returns ℓ, `reserve` writes `bindings.dat = {…, ℓ→d1}`, and `sign_at` produces σ1.
5. Concurrently, H2 sends payment P2. `refresh_signing_replicas` reads the shared vault, which does not yet contain ℓ because H1 writes the vault only after signing (`wallet_spend.cpp:173`). H2 computes ℓ from its in-memory state, writes `bindings.dat = {…, ℓ→d2}` (overwriting H1's record), and signs σ2.
6. Both call `autosave_vault(required)`. Each reads the shared vault and then writes it (`seal_vault_merged` then `atomic_write`, `wallet_vault_store.cpp:228-229`), with no cross-host lock around the read-merge-write. If the two autosaves overlap, so that each read precedes the other's write, neither sees the conflicting binding. Both return and both broadcast. σ1 and σ2 are two signatures by leaf ℓ over different digests.

If the autosaves do not overlap, the later one merges the other's binding, raises `VaultReplayConflict`, freezes the owner and withholds its transaction. So the vault merge narrows the reuse window to overlapping autosaves, and it raises a double-sign alarm after the fact. It does not provide the exclusion the datadir lock is supposed to give.

**Attack Requirements and Assumptions:**
- Datadir and home directory on a shared network filesystem, with walletd run on two hosts. That is a deployment mistake, but it is the "concurrent processes / second device" case the property says the wallet must prevent, and the lock exists precisely for it.
- `st_dev` of the NFS mount coinciding on both hosts. This depends on the environment. If it differs, H2 instead overwrites the shared `device.ticket` and refuses ordinary signing (a denial of service, not reuse).
- Overlapping signing activity on both hosts, for example automated payment flows. A network adversary who controls node responses can help by delaying, but cannot force the overlap.
- No compromise of the wallet user's files is needed.

## Impact on Users

If it triggers, two-message reuse of a WOTS+ leaf: chain values are disclosed and forgery against coins under that owner may become feasible. The more common outcome on network or cloud filesystems is silent loss of the exclusion and durability assumptions: a rollback by the sync client, or an fsync acknowledged without stable storage. That leads into the rollback and power-loss classes, and the code does nothing to detect or refuse it.

## Technical Details / Code Analysis

`wallet/walletd/src/wallet_unlock.cpp:200-214`:
```cpp
int lock_datadir(const std::string& datadir, std::string& err) {
  const int fd = ::open(datadir.c_str(), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
  ...
  if (::flock(fd, LOCK_EX | LOCK_NB) != 0) {
    err = "datadir '" + datadir +
          "' is already in use by another specie-walletd (could not acquire the "
          "exclusive lock on the datadir directory). Two processes on one datadir would REUSE one-time keys "
          "(key disclosure). Move signing authority with planned handoff, never a shared datadir.";
```
A directory fd and `flock` are used. On NFS/CIFS this lock is host-local. There is no `fstatfs` check before or after it.

`wallet/walletd/src/installation_lock.hpp:40-48`: ordinary signers take the lease shared:
```cpp
    if (flock(fd, (exclusive ? LOCK_EX : LOCK_SH) | LOCK_NB) != 0) {
```

`wallet/walletd/src/installation_storage.cpp:111-119`: copy detection is keyed on path, `st_dev` and `st_ino` only:
```cpp
std::array<uint8_t, 32> placement(const fs::path& directory, const Bytes& network) {
  const auto path = fs::canonical(directory);
  struct stat st{};
  if (stat(path.c_str(), &st) != 0)
    throw std::runtime_error("cannot identify wallet data directory");
  const auto location = path.string() + '\0' + std::to_string(st.st_dev) + '/' + std::to_string(st.st_ino);
```

`wallet/core/src/binding_sign.cpp:125-135` and `binding_store.cpp` `persist_records`: each process writes `bindings.dat` wholesale from its own in-memory `map_`. Nothing re-reads the shared file before `reserve`, so two processes overwrite each other's bindings.

`wallet/core/src/atomic_file.cpp:37-55,108-114`: `fsync`/`F_FULLFSYNC` and directory fsync are trusted as durable. There is no check that the filesystem honours them.

Grep evidence: `grep -rn -E "statfs|fstatfs|f_type|MNT_LOCAL|f_fstypename" wallet/core/src wallet/walletd/src` returns nothing.

## Reproduction

None (no compilers or NFS in this container). To confirm:
1. Two Linux VMs mounting one NFSv4 export as `$HOME` (autofs, same boot image). On each, compare `stat -c %d` of the datadir. Start `specie-walletd --datadir=$HOME/w` on both and observe that neither reports "already in use".
2. If `st_dev` matches, unlock both and issue concurrent `send` calls in a loop. Count transactions whose input signatures share (owner, leaf) with different txids (or check the bindings each process logs). Instrument with a sleep between `seal_vault_merged` and `atomic_write` to widen the race deterministically.
3. A single-host check of the lock claim: on an NFS mount, `flock` a directory from two hosts with `flock(1)` (`flock -n dir -c 'sleep 60'`) and observe that both succeed.

## Recommendations

- On startup, `fstatfs` the datadir, `keys/`, the installation directory and any selected backup folder. Refuse signing state on remote, FUSE or cloud-provider filesystems (NFS, SMB/CIFS, AFP, FUSE, `MNT_LOCAL` unset on macOS), or require an explicit, loudly named override.
- Use an exclusive lock that is cluster-coherent and held for the process lifetime: an `fcntl`/OFD lock on a regular lock file inside the datadir (served by the NFS lock manager), not `flock` on a directory fd. Take the ordinary `SigningLease` exclusive per datadir rather than shared.
- Put a host identity (for example `/etc/machine-id` or a random per-host secret kept outside `$HOME`) into `placement()`, so two hosts never resolve to the same installation.
- Hold an exclusive lock across `seal_vault_merged` → `atomic_write`, so two writers of the same replica cannot both miss each other's binding.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
