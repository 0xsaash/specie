# The operator cookie is written through a non-exclusive, symlink-following `.cookie.tmp`, so whoever owns the data directory can capture the operator credential

**Severity**: Low
**Impact**: If walletd's data directory is in a location another local user created (for example the default `./specie-walletd-data` when the daemon is started from a shared working directory), that user plants `.cookie.tmp` as a symlink and reads the operator cookie as walletd writes it. With operator authority the user can then sign payments to their own address while the wallet is unlocked.
**Validation Status**: Plausible
**Location**: `node/src/bitcoin_shell/rpc/request.cpp:105-151` (`GenerateAuthCookie`), `node/src/bitcoin_shell/rpc/request.cpp:91-101` (`GetAuthCookieFile`), `wallet/walletd/src/wallet_server.cpp:112-117` (forces `-rpccookiefile=<datadir>/.cookie`, `-rpccookieperms=owner`), `wallet/walletd/src/main.cpp:90` (default `datadir`), `wallet/walletd/src/main.cpp:268-280` (datadir setup with ignored `chmod` error); sibling for comparison `wallet/walletd/src/wallet_server.cpp:52-75` (`issue_role_cookie` → `atomic_write`)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 186 (walletd local API authentication and authorization / Operator cookie authentication cannot be bypassed / Credential files cannot be pre-created or substituted)
**Violates security property:** `security-properties.md#walletd-local-api-authentication-and-authorization/operator-cookie-authentication-cannot-be-bypassed/credential-files-cannot-be-pre-created-or-substituted` ("cookie files are created exclusively with restrictive permissions at paths other users cannot pre-create")
**In scope of audit?** Yes. The adversary can "run as another unprivileged user ... creating files in shared or temporary locations". The data-directory precondition is the same as in the existing issue `walletd-accepts-datadir-owned-by-another-user`. That issue reports the rollback consequence. This one reports a distinct consequence (credential capture) with a distinct root cause and fix (non-exclusive, symlink-following cookie write).

## Description
walletd's operator cookie is produced by the Bitcoin Core `GenerateAuthCookie`:

1. `std::ofstream file; file.open("<datadir>/.cookie.tmp")` opens with `O_WRONLY|O_CREAT|O_TRUNC`, without `O_EXCL` and without `O_NOFOLLOW`. An existing file or symlink at that name is opened and truncated.
2. It writes `__cookie__:<64 hex>`.
3. `RenameOver(.cookie.tmp, .cookie)` moves the **directory entry**, so if `.cookie.tmp` was a symlink, `.cookie` is now that symlink.
4. `fs::permissions(.cookie, owner_read|owner_write, replace)` **follows** the symlink and `chmod`s the target. This succeeds when the wallet user owns the target.

In upstream Bitcoin Core the cookie is safe because the datadir is private. walletd does not guarantee that. The default `--datadir` is relative to the working directory (`main.cpp:90`). The `fs::permissions(datadir, owner_all)` error is ignored (`main.cpp:277-280`). There is no owner check on the data directory (existing issue). The role cookies show the safe pattern: `issue_role_cookie` uses `atomic_write`, which creates its temp with `O_CREAT|O_EXCL|O_NOFOLLOW, 0600`. The operator cookie, which is the most powerful credential, is the one written the unsafe way.

## Attack Scenario and Steps
1. Mallory (a local unprivileged user) creates `/srv/shared/specie-walletd-data/`, owned by her with mode 0777, or any directory the victim will use as the datadir, including the default when walletd is launched from `/srv/shared`.
2. Mallory chooses a file the victim owns that Mallory can currently read (for example a 0644 file the victim created in `/tmp` or a world-readable dotfile in a traversable home directory). She opens it for reading and keeps the descriptor.
3. She creates `/srv/shared/specie-walletd-data/.cookie.tmp` as a symlink to that file. `fs.protected_symlinks` does not stop this, because the symlink's owner is the directory's owner.
4. The victim starts walletd. `GenerateAuthCookie` truncates and writes `__cookie__:<hex>` into the victim's file through the symlink, renames the symlink to `.cookie`, and `chmod`s the victim's file to 0600 (which succeeds, since the victim owns it). The RPC server starts normally, and clients still read `.cookie` through the symlink.
5. Mallory reads the operator cookie from the descriptor she opened in step 2. Permission checks happen only at `open`.
6. Mallory connects to `127.0.0.1:18645` as `__cookie__` and, once the wallet is unlocked, calls `send` to her own address. The operator `send` needs no passphrase.

A non-deterministic variant needs no victim-readable file. Mallory sets a default ACL `u:mallory:rw` on her directory. `ofstream` creates `.cookie.tmp` with mode 0666, and the ACL mask is not cleared until the later `chmod`. Mallory opens the file from an `inotify` `IN_CREATE` handler before the `chmod`.

**Attack Requirements and Assumptions:**
- The victim runs walletd with a datadir that Mallory created or can write. This is the main barrier, as in `walletd-accepts-datadir-owned-by-another-user`. The documented `$HOME/.specie-walletd` is not affected.
- For the deterministic variant: one victim-owned file that Mallory can open. This is common when users have umask 022.
- Theft also needs the wallet to be unlocked while the daemon runs.

## Impact on Users
Operator-credential compromise: the attacker can sign arbitrary payments when the wallet is unlocked, change backup locations, and drive every operator flow except those that re-ask for the passphrase or need the foreground console. The victim's chosen file is also overwritten.

## Technical Details / Code Analysis
`node/src/bitcoin_shell/rpc/request.cpp:117-142`:
```cpp
    std::ofstream file;
    fs::path filepath_tmp = GetAuthCookieFile(true);
    ...
    file.open(filepath_tmp.std_path());
    ...
    file << COOKIEAUTH_USER << ":" << rand_pwd_hex;
    file.close();

    fs::path filepath = GetAuthCookieFile(false);
    if (!RenameOver(filepath_tmp, filepath)) { ... }
    if (cookie_perms) {
        std::error_code code;
        fs::permissions(filepath, cookie_perms.value(), fs::perm_options::replace, code);
```
`wallet/walletd/src/wallet_server.cpp:115-117` forces `-rpccookiefile=<datadir>/.cookie` and `-rpccookieperms=owner`. `wallet/walletd/src/main.cpp:275-280`:
```cpp
  fs::create_directories(fs::path(datadir) / "keys");
  fs::create_directories(fs::path(datadir) / "pending");
  {
    std::error_code ec;
    fs::permissions(fs::path(datadir), fs::perms::owner_all, fs::perm_options::replace, ec);
  }
```
The ignored `ec` and the missing owner check let walletd proceed in a directory owned by someone else.

## Reproduction
None (static review only). To confirm: as user M, `mkdir -m 0777 /tmp/dd; touch /tmp/victimfile` (as victim, 0644), then as M `exec 3</tmp/victimfile; ln -s /tmp/victimfile /tmp/dd/.cookie.tmp`. As the victim, run `specie-walletd --chain=regtest --datadir=/tmp/dd`. As M, `cat <&3` prints `__cookie__:<hex>`. Run `curl --user __cookie__:<hex> --data-binary '{"method":"getinfo"}' http://127.0.0.1:18645/` to confirm operator access.

## Recommendations
- Write the operator cookie the way role cookies are written: `atomic_write` (`O_CREAT|O_EXCL|O_NOFOLLOW`, 0600), or `open(O_CREAT|O_EXCL|O_NOFOLLOW, 0600)` on an unpredictable temp name, followed by `rename`. Do not `chmod` by path afterwards.
- Refuse to start unless the datadir is owned by `geteuid()` and has no group or other write bits (as `DirectoryLock` does for the installation directory). Treat a failed `chmod` as fatal, and make the default datadir absolute under `$HOME`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]
