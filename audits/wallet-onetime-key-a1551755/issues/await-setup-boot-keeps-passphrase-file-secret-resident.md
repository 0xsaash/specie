# walletd started with `--await-setup --passphrase-file` on a fresh datadir keeps the passphrase in a live variable for the whole daemon lifetime

**Severity**: Info
**Impact**: The cleartext passphrase read from `--passphrase-file` stays readable in `main()`'s `passphrase` string for as long as walletd runs, including while the wallet is locked. It is never used on this path and never wiped, so swap, hibernation images or a pipe-mode crash handler can capture it.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/main.cpp:101, 187-192, 375-378, 379-417, 491-499`; `wallet/walletd/src/wallet_boot_secrets.cpp:32-56` (`read_passphrase_file`)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#secret-key-material-never-leaves-the-wallet-process-except-as-specified` (items "Unlocking, sealing and authentication keys get secret-grade handling" and "Secrets cleared from memory after use")
**Violates security property:** `security-properties.md#secret-key-material-never-leaves-the-wallet-process-except-as-specified/secrets-cleared-from-memory-after-use` (also `#.../unlocking-sealing-and-authentication-keys-get-secret-grade-handling`, which forbids leaving the at-rest passphrase "in memory past use")
**In scope of audit?** Yes. The property paragraph gives the at-rest passphrase the same protection as the seed, and the sub-property requires that "a locked wallet holds no usable cleartext secret". The threat model excludes direct memory reads, so the impact is limited to disclosure through swap, hibernation and crash artifacts (the same channel as `tree-secrets-in-unlocked-unwiped-memory-reach-swap-and-dumps`).

## Description
`main()` reads the passphrase into a function-scope `std::string passphrase` (`main.cpp:101`, `:188`). Three boot branches follow:

- `await_setup && !fs::exists(seed_path)` (line 375): wipes the demo `seed` but **not** `passphrase`. It then falls through to the RPC server and the 100 ms tick loop at lines 491-496, which run until SIGINT/SIGTERM.
- `!passphrase.empty()` (line 379): unlocks and wipes `passphrase` at line 412.
- The remaining branches run only when `passphrase` is empty.

So in the first branch the passphrase is never used (the operator must call `createwallet` / `importmnemonic` over RPC with a passphrase there) and never wiped. It lives in `main`'s frame, or on the heap if it is longer than the SSO capacity, for the daemon's lifetime. That covers every later lock/unlock cycle, so the wallet is "locked" while a cleartext at-rest passphrase stays resident. If the operator later creates the wallet with the same passphrase (the likely case for a headless setup script that passes the same file every boot), it is the live at-rest passphrase.

The other boot paths wipe the passphrase (`main.cpp:226, 412`), and `read_passphrase_file` wipes its scratch buffer (`wallet_boot_secrets.cpp:45`). This branch is the exception.

## Attack Scenario and Steps
1. A headless operator runs `specie-walletd --chain=main --await-setup --passphrase-file=/home/op/.walletpw` from a service unit on first install (the flag is the advertised headless alternative to `--passphrase`, `main.cpp:186`, `:228`).
2. The operator creates the wallet over RPC with the same passphrase, then the wallet idle-locks or is locked with `walletlock`.
3. Under memory pressure the page holding `passphrase` is swapped, or the host hibernates, or the daemon crashes under a pipe-mode `core_pattern` handler (systemd-coredump/apport), which `RLIMIT_CORE=0` does not suppress (see the existing tree-secrets issue).
4. Anyone who later obtains the swap device, the hibernation image or the stored core dump recovers the at-rest passphrase. Together with `seed.enc` that yields the mnemonic.

**Attack Requirements and Assumptions:**
- Needs a secret-bearing artifact (swap, hibernation, core dump), not a live memory read. The threat model excludes live reads.
- Needs the operator to combine `--await-setup` with `--passphrase-file` on a datadir without `seed.enc`. The flag combination is accepted silently, with no warning that the file is ignored.

## Impact on Users
The at-rest passphrase outlives every lock until the daemon exits, contrary to the custody-key confidentiality clause. The exposure is limited to secret-bearing system artifacts.

## Technical Details / Code Analysis
`wallet/walletd/src/main.cpp`:
```cpp
101  std::string passphrase;
...
187    } else if (a.rfind("--passphrase-file=", 0) == 0) {
188      passphrase = specie::walletd::read_passphrase_file(val("--passphrase-file="));
...
375  if (await_setup && !fs::exists(seed_path)) {
376    sodium_memzero(seed.data(), seed.size());
377    ctx.seed_path = seed_path;
378    Log("--await-setup: no wallet at " + seed_path + "; awaiting createwallet/importmnemonic over RPC");
379  } else if (!passphrase.empty()) {
...
411    const bool unlocked = specie::walletd::wallet_unlock(ctx, passphrase, err);
412    sodium_memzero(passphrase.data(), passphrase.size());
```
Lines 474-499 then start the server and loop until shutdown. `passphrase` is not referenced again and not wiped.

## Reproduction
None (no build tools in this container). To confirm: start walletd with `--chain=regtest --await-setup --passphrase-file=<file containing a 40-char marker>` on an empty datadir. Attach `gdb` (or read `/proc/<pid>/mem` as root) after `createwallet` + `walletlock`, and search the heap for the marker. With the fix the marker should be absent. A unit-level alternative: make the passphrase handling in `main` a testable function and assert the buffer is zeroed after every branch.

## Recommendations
Wipe `passphrase` (and `clear()` + `shrink_to_fit()` it) immediately after the boot branch, on every branch, for example with a `ScopeWipe` declared next to `passphrase` at line 101. Also warn or refuse when `--passphrase-file` is combined with `--await-setup` on a datadir without `seed.enc`, since the file is ignored there.

## Validation Information
