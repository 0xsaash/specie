# Atomic-write temporaries have predictable names, and the creation scratch directory in the shared temp dir accepts a pre-existing directory, so a co-resident user can block backup writes and wallet creation

**Severity**: Info
**Impact**: Another local user who can write to the configured shared backup folder can predict the next temporary name walletd will use for the vault replica, and create it in advance. Every required backup write then fails, so walletd withholds every send, replay and unlock-time backup refresh until the operator moves the backup folder. No leaf is reused, because every path fails closed. The same class of weakness affects the creation scratch directory under the system temp directory, where a pre-existing directory is used as-is.
**Validation Status**: Plausible
**Location**: `wallet/core/src/atomic_file.cpp:67-106` (`atomic_write`), `wallet/walletd/src/wallet_recovery_markers.cpp:178-205` (`write_marker_under_seed`), `wallet/walletd/src/wallet_vault_store.cpp:204-244` (`select_vault_directory`, `autosave_vault`), `wallet/walletd/src/wallet_spend.cpp:173`
**Found by agent:** sub-property-auditor, batch = security-properties.md "Integrity and provenance of on-disk signing state" children (label C, "Filesystem namespace integrity")
**Violates security property:** `security-properties.md#integrity-and-provenance-of-on-disk-signing-state/filesystem-namespace-integrity` ("... use exclusive unpredictable temporaries ...")
**In scope of audit?** Yes. The threat model includes another unprivileged user who can create files in shared or temporary locations, and the sub-property names shared backup folders explicitly.

## Description

`atomic_write` builds its temporary name from the target path, the process ID and a per-process counter:

```cpp
// wallet/core/src/atomic_file.cpp:67-75
void atomic_write(const std::string& path, const std::vector<uint8_t>& bytes) {
  static std::atomic<uint64_t> seq{0};
  const std::string tmp = path + ".tmp." + std::to_string(uint64_t(::getpid())) + "." + std::to_string(++seq);

  // The temp file is created fresh with O_EXCL|O_NOFOLLOW so a planted symlink is never followed.
  ::unlink(tmp.c_str());
  int fd = ::open(tmp.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, 0600);
  if (fd < 0)
    fail("open temp");
```

The open is exclusive and refuses symlinks, so a write can never be redirected. That part of the sub-property holds. The name, however, can be predicted:
- The target name of the vault replica is visible in the folder.
- The PID of walletd is visible in `/proc`.
- `seq` is a process-wide counter that increases by one on every durable write.

Each temporary the wallet creates in the shared folder also reveals the current `(pid, seq)` pair to anyone who lists or watches the folder.

In a shared folder with the sticky bit set (the usual mode for a world- or group-writable shared directory), the `::unlink(tmp)` of a file that another user owns fails with `EPERM` and the error is ignored. The `O_EXCL` open then fails with `EEXIST`, and `atomic_write` throws. In a folder without the sticky bit, the attacker can re-create the name between the `unlink` and the `open`, with the same effect.

The vault replica write is mandatory before release:

```cpp
// wallet/walletd/src/wallet_spend.cpp:173
  autosave_vault(w, true, true);     // required=true: throws on failure, transaction withheld
```

`autosave_vault(..., required=true)` rethrows the `atomic_write` failure (`wallet_vault_store.cpp:227-239`). The same required write runs in `replay_payments` (`wallet_replay.cpp:295`) and at unlock (`wallet_signer_setup.cpp:83, 136, 333`).

The second instance is the creation scratch directory:

```cpp
// wallet/walletd/src/wallet_recovery_markers.cpp:184-199
    std::error_code ec;
    const std::filesystem::path scratch = std::filesystem::temp_directory_path(ec) /
                                          ("specie-walletd-creation-" + std::to_string(::getpid()) + "-" +
                                           std::to_string(std::chrono::steady_clock::now().time_since_epoch().count()));
    std::filesystem::create_directories(scratch, ec);
    ...
    auto tmp = specie::wallet::KeyManager::open(scratch.string(), seed, w.account);
```

`create_directories` succeeds silently on an existing directory, or on a symlink to one, and its `ec` is never checked. `KeyManager::open(..., create_if_missing=true)` then reads and writes `keychain` inside whatever directory is at that name. The name is guessable only to the nanosecond of the monotonic clock, so pre-creating it is impractical. The construction is still not exclusive (it is not `mkdtemp`). If an attacker does win the name, the scratch keychain is written into an attacker-owned directory. A planted `keychain` there fails its MAC, and `createwallet` / `declare_backup_pending` then fail with `CREATION_INTENT_FAILED`. The directory exists only to derive a MAC key. It needs no filesystem state at all.

## Attack Scenario and Steps

1. The victim runs walletd and selects `/srv/shared/backups` (mode 1777, or group-writable) as the backup folder with `vaultsetlocation` (passphrase-confirmed).
2. Mallory, another local user, runs `inotifywait -m /srv/shared/backups`. On the victim's next send she sees `vault-<tag>-<hash>.bin.tmp.<pid>.<seq>`.
3. Mallory creates empty files `vault-<tag>-<hash>.bin.tmp.<pid>.<seq+1>` through `.<seq+20000>`. Each send consumes only a handful of counter values (tree, bindings, high-water, markers, vault), so this covers thousands of future writes.
4. On the victim's next `send`, the inputs are bound and the signature is produced. Then `autosave_vault(required=true)` fails with "open temp: File exists", and the transaction is withheld. `rebroadcast`/replay of the bound transaction fails the same way. So does the unlock-time backup refresh after a restart whenever the replica needs rewriting (`backup_needs_refresh`), and in that case unlock fails ("locked: a safety-critical state file failed ...").
5. The victim can send again only after choosing a different backup folder.

**Attack Requirements and Assumptions:**
- Mallory is a local unprivileged user with write access to the shared backup folder. Cloud-sync folders inside the user's home are private and not affected.
- `/proc/<pid>` is visible (default `hidepid=0`), or Mallory reads the `(pid, seq)` pair from the temporaries she observes.
- Mallory gains denial of service only. She learns no secret and causes no leaf reuse.

## Impact on Users

Sends, re-broadcasts and the unlock-time backup refresh are blocked for as long as the backup folder stays configured. The error text points to a backup-write failure but not to the cause. Funds are not lost and no one-time key is disclosed: the binding and cursor are durable before the backup write, and the transaction stays withheld. This is a gap in the "exclusive unpredictable temporaries" clause of the sub-property, with availability impact only.

## Technical Details / Code Analysis

- `atomic_file.cpp:69`: the name is `path + ".tmp." + pid + "." + ++seq`. No random component.
- `atomic_file.cpp:72`: `::unlink(tmp)` return value ignored. In a sticky directory it cannot remove another user's file.
- `atomic_file.cpp:73-75`: `O_CREAT|O_EXCL|O_NOFOLLOW` → `EEXIST` → `fail("open temp")` throws `runtime_error`.
- `wallet_vault_store.cpp:207-210`: `select_vault_directory` writes `writer_replica(w, dir)` through `atomic_write`. `:229`: `autosave_vault` writes `w.vault_path` (in the shared folder) through `atomic_write`. `:237-239`: rethrows when `required`.
- `wallet_spend.cpp:173`, `wallet_replay.cpp:295`, `wallet_signer_setup.cpp:83,136,333`: required autosaves.
- `wallet_recovery_markers.cpp:186-189`: the scratch path is in `temp_directory_path()` (`$TMPDIR` or `/tmp`). `create_directories` with an ignored `ec`. `KeyManager::open` at `:197` writes `keychain` there through `atomic_write` (`key_manager_store.cpp:132`).

Sibling comparison: `read_passphrase_file` (`wallet_boot_secrets.cpp:33-40`) and `DirectoryLock` (`installation_lock.hpp:17-27`) check type, owner and mode of what they open. `atomic_write` and the scratch directory rely on the directory being private.

## Reproduction

None run (no compiler in this container). Suggested test:
1. As user A, configure walletd's backup folder to a `chmod 1777` directory. Make one payment and note the temporary names in `inotifywait` output.
2. As user B, `touch` the next 1000 temporary names for that PID.
3. As user A, `send` again. Expect a "transaction withheld" / "open temp: File exists" error, and every later send and `rebroadcast` to fail until `vaultsetlocation` points elsewhere.

For the scratch directory, a unit test can pre-create `$TMPDIR/specie-walletd-creation-<pid>-<n>` by fixing the clock through a test hook, plant a non-authentic `keychain` in it, and assert that creation currently fails with `CREATION_INTENT_FAILED` instead of using a fresh private directory.

## Recommendations

- Generate temporary names with a random suffix (for example 128 bits from `randombytes_buf`), or use `mkstemp` in the target directory and `fchmod(0600)`. On `EEXIST`, retry with a fresh name rather than failing.
- Drop the `::unlink(tmp)` before `open`. With unpredictable names it is not needed, and in shared folders it removes files the wallet does not own.
- Replace the scratch `KeyManager` in `write_marker_under_seed` with a pure function that derives the marker MAC key from the seed, so nothing touches the filesystem. Failing that, use `mkdtemp` and check its result.
- Optionally, warn at `vaultsetlocation` when the selected folder is writable by other users.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
