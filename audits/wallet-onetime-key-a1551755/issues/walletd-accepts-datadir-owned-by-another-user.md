# walletd accepts a data directory that another local user owns, so that user can roll the signing state back in place

**Severity**: Low
**Impact**: Suppose `specie-walletd` is started with its data directory inside a location another local user can write to. The daemon's default `./specie-walletd-data` is relative to the working directory, so starting it from `/tmp` or a group-shared folder is enough. That user can then keep older authentic copies of `bindings.dat`, the tree cursors, `keys/highwater`, `keys/ranges.dat` and `vault.bin`, and rename them back before the next restart. The wallet then reuses the leaf of any later signature that has not confirmed.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/main.cpp:90` (default `datadir`), `wallet/walletd/src/main.cpp:269-289` (datadir setup), `wallet/walletd/src/wallet_unlock.cpp:199-214` (`lock_datadir`), `wallet/core/src/atomic_file.cpp:117-137` (`read_file_status`); sibling check for comparison at `wallet/walletd/src/installation_lock.hpp:17-27` (`DirectoryLock`)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 227 (Integrity and provenance of on-disk signing state)
**Violates security property:** `security-properties.md#integrity-and-provenance-of-on-disk-signing-state/filesystem-namespace-integrity` (and through it the parent `#integrity-and-provenance-of-on-disk-signing-state`: "is the file the wallet wrote")
**In scope of audit?** Yes. The threat model includes another unprivileged user who can create files in shared or temporary locations, and it includes crashes the adversary induces and a network that withholds transactions.

## Description
Every signing-state loader authenticates content with a seed-keyed MAC or AEAD. As `wallet/docs/file-formats.md` says, "A MAC cannot distinguish a current file from an older authentic copy." So "this is the file the wallet last wrote" holds only because nobody else can rename, replace or delete files in the data directory. The wallet never establishes that precondition:

- The data directory is used whoever owns it. `main()` only refuses a final-component symlink. It then calls `fs::permissions(datadir, owner_all, replace, ec)` and **ignores `ec`**. On a directory owned by another user, the `chmod` fails with `EPERM` and startup continues.
- No `st_uid`/mode check is made on the data directory, `keys/` or `pending/`. `lock_datadir` only `flock`s the directory.
- File reads (`read_file_status`) use `O_NOFOLLOW` on the last component only. They do not check the file's owner.
- The daemon's default `--datadir` is `./specie-walletd-data`, relative to the working directory (`main.cpp:90`). The CLI and the documentation default to `$HOME/.specie-walletd`.

The installation directory, which holds the other half of the signing authority, is protected the right way. `DirectoryLock` opens it with `O_NOFOLLOW|O_DIRECTORY`, then `fstat`s it and refuses unless `st_uid == geteuid()` and `(st_mode & 077) == 0`. The data directory, which holds every per-leaf record (bindings, cursors, floors, range sequences and the default vault), gets no equivalent check.

Because the process umask is 077, files the victim creates are `0600` and owned by the victim. The directory's owner still controls the namespace: they can `rename`, `unlink` and rename-over entries whether or not they can read them. A sticky bit does not restrict the directory owner.

## Attack Scenario and Steps
1. Mallory, another local account, creates `/srv/shared/specie-walletd-data/` with `keys/` and `pending/`, mode `0777` and owned by her. Any directory the victim's daemon will use as `--datadir` works, including the default when the daemon is started from a shared working directory.
2. The victim starts `specie-walletd --chain=main` there (or passes that path as `--datadir`). The symlink check passes. `fs::permissions` fails and the error is ignored. The lock succeeds. The wallet is created or restored and unlocked as usual, and all files are `0600` and owned by the victim.
3. While the daemon runs, Mallory keeps an older authentic snapshot of the files that change when the wallet signs. The wallet does not re-read `bindings.dat`, `keys/tree*`, `keys/highwater` or `keys/ranges.dat` during normal operation; it rewrites them from memory with `atomic_write` (write a new temp inode, then `rename`). So she can move those entries to hidden names at any time, and the next write recreates them as new inodes. The wallet does re-read `vault.bin` before sealing it (`seal_vault_merged` → `read_own_vault`). For that file she uses `inotify` on her own directory: when `vault.bin.tmp.<pid>.<n>` appears, she renames `vault.bin` aside. The daemon has already read and merged it, and its `rename(tmp, vault.bin)` then creates the new file. Where hard links to other users' files are allowed (Linux with `fs.protected_hardlinks=0`), `link()` gives the same snapshot without a race.
4. The victim sends transaction X, which signs with leaf L of some address. The network adversary withholds X, so it never confirms. This is within the threat model.
5. Before the daemon next starts (after a crash, power loss or reboot, which the adversary can cause, or any routine restart), Mallory renames her saved copies over the current `bindings.dat`, `keys/tree*`, `keys/highwater`, `keys/ranges.dat` and `vault.bin`. She owns the directory, so this succeeds.
6. On unlock, every file authenticates: correct magic, MAC, AEAD, fingerprint and account. `ranges.dat` and `vault.bin` agree on the older writer sequence. Nothing in the private installation directory records ordinary signing progress (see the existing issue `in-place-datadir-rollback-undetected-with-default-vault`). `next_leaf_for` returns L again, and the next spend signs a different digest under L, disclosing the WOTS+ key.

**Attack Requirements and Assumptions:**
- The victim runs walletd with a data directory in a location Mallory can pre-create or write. This is the main barrier. The default relative path makes it reachable by starting the daemon from a shared working directory, but the documented `$HOME/.specie-walletd` is safe.
- Mallory is a local unprivileged user with no read access to the victim's files. Mallory does not need to read anything.
- A signature made after the snapshot has not confirmed (expired, dropped, withheld by the network adversary, or never broadcast).
- A daemon restart after step 5.

## Impact on Users
Leaf reuse for unconfirmed post-snapshot signatures, which can let funds held under that address be stolen. Mallory can also delete files at will. That locks the wallet or forces a Tier-2 recovery, because the private installation record makes a missing ticket fail closed. So the realistic integrity attack is rollback, and it has the same consequences as the in-place rollback issue. The difference is that a co-resident user can trigger it without any action by the wallet owner.

## Technical Details / Code Analysis
`wallet/walletd/src/main.cpp:269-289`:
```cpp
  if (std::error_code sec; fs::is_symlink(fs::symlink_status(fs::path(datadir), sec))) {
    Log("FATAL: --datadir '" + datadir + "' is a SYMLINK; refusing ...");
    return 1;
  }
  fs::create_directories(fs::path(datadir) / "keys");
  fs::create_directories(fs::path(datadir) / "pending");
  {
    std::error_code ec;
    fs::permissions(fs::path(datadir), fs::perms::owner_all, fs::perm_options::replace, ec);
  }                       // ec is never inspected: EPERM on a foreign-owned directory is ignored
  {
    std::string lock_err;
    const int lock_fd = specie::walletd::lock_datadir(datadir, lock_err);
    ...
```
`wallet/walletd/src/wallet_unlock.cpp:199-214` (`lock_datadir`) opens the directory and `flock`s it, with no `fstat` owner or mode check.

Compare `wallet/walletd/src/installation_lock.hpp:17-27`:
```cpp
    fd = ::open(dir.c_str(), O_RDONLY | O_NOFOLLOW | O_DIRECTORY | O_CLOEXEC);
    struct stat st{};
    if (fd < 0 || fstat(fd, &st) || st.st_uid != geteuid() || (st.st_mode & 077) || flock(fd, LOCK_EX) != 0) {
      ...
      throw std::runtime_error("cannot lock private wallet installation directory");
```
`wallet/core/src/atomic_file.cpp:117-122` (`read_file_status`) opens with `O_RDONLY | O_NOFOLLOW` and makes no ownership check. Loaders (`BindOnceSigner::load`, `KeyManager::read_tree`, `highwater_load`, `load_ranges`, `read_own_vault`) accept any file that authenticates under the seed. By design, that includes older copies the wallet wrote.

Note on file reads during operation: `refresh_signing_replicas` and `seal_vault_merged` (`wallet_vault_store.cpp:149-183`) re-read `vault.bin` before each seal. That is why step 3 needs the `inotify` timing or a hard link for that file. The other per-leaf files are only written while running.

## Reproduction
None (no build toolchain in this container). To confirm on a real build:
1. As user B: `mkdir -p /tmp/sd/{keys,pending} && chmod 0777 /tmp/sd /tmp/sd/keys /tmp/sd/pending`.
2. As user A: `specie-walletd --chain=regtest --datadir=/tmp/sd --await-setup`. Confirm the daemon starts, and that `stat -c '%U %a' /tmp/sd` still shows `B 777`. This confirms the `fs::permissions` error is ignored and no owner check exists.
3. Create a wallet, fund it, and send one transaction. As B: `mv /tmp/sd/bindings.dat /tmp/sd/.b` and do the same for `keys/highwater`, `keys/ranges.dat` and the active `keys/tree0*` (and for `vault.bin`, with the `inotify` timing or after hard-linking).
4. As A: build a second transaction and do not mine it (keep it out of the regtest mempool, for example with `-blocksonly` peers, or let it expire).
5. Stop the daemon. As B, move the saved files back over the current ones. Restart and unlock as A, build another spend from the same address, and compare the leaf index in the two signatures (`leaf_index` in the decoded signature). Equal indices with different digests confirm the reuse.
A cheaper partial check is a unit test that runs `main()`'s datadir block against a directory with a different `st_uid` and asserts startup refuses.

## Recommendations
Treat the data directory like the installation directory. Open it with `O_NOFOLLOW|O_DIRECTORY`, `fstat` the descriptor, and refuse to start unless `st_uid == geteuid()` and `(st_mode & 077) == 0`. Apply the same check to `keys/` and `pending/`, and fail startup if `fs::permissions` fails instead of ignoring `ec`. Make the daemon's default `--datadir` `$HOME/.specie-walletd`, which already matches the CLI and the documentation, instead of a cwd-relative path. Optionally `fstat` each opened state file and refuse one not owned by the effective user.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
