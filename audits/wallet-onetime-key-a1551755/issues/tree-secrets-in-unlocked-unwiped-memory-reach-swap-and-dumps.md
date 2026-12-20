# XMSS tree secrets and serialized tree state sit in unlocked, unwiped heap memory, so swap, hibernation and crash dumps can hold cleartext sk_seed

**Severity**: Info
**Impact**: Every address tree's `sk_seed` and `kp_tree`, and every cleartext serialization of tree state, live in ordinary heap memory that is not locked and is freed without wiping. They can be paged to swap or captured in crash dumps that the walletd `RLIMIT_CORE=0` setting does not reach. The wallet spec requires this material to be held in locked memory.
**Validation Status**: Plausible
**Location**: `wallet/core/src/key_manager.cpp:43-48, 62-75, 90-105` (`mlock_seed`, `load_tree`, `apply_leaf_fence`); `wallet/core/src/xmss_tree.cpp:142-154, 174-198` (`save`, `sign_at`); `wallet/core/src/key_manager_store.cpp:99-111` (`persist_tree_state`); `node/src/ledger/wallet_abi_shim.cpp:196-216, 280-310` (`specie_xmss_keygen`, `specie_xmss_state_save`, `specie_xmss_state_load`); `wallet/walletd/src/main.cpp:82-87`; `wallet/walletd/src/wallet_cli.cpp` (no dump suppression)
**Found by agent:** sub-property-auditor, batch = security-properties.md "No cleartext secrets in temporary, swap or crash artifacts" (C)
**Violates security property:** `security-properties.md#secret-key-material-never-exists-in-cleartext-at-rest/no-cleartext-secrets-in-temporary-swap-or-crash-artifacts`
**In scope of audit?** Yes

## Description
Wallet spec, §Address seed to key material (`#ws-secrets-encrypted-at-rest`, `docs/spec/specie-wallet-spec.tex:228`): "The 48-byte address_seed, master and bip39 are spend-key secrets. A wallet MUST store them encrypted at rest, hold them in locked memory while active, ...". §Stateful signer interface (`#ws-signer-state-sensitivity`, line 383): "The 48-byte address_seed, expanded WOTS+ keys, and any state serialized by `specie_xmss_state_save` are spend-key material of equal sensitivity; a wallet MUST protect all three at rest and in memory".

The only locked secret in walletd is the 64-byte BIP39 master seed inside `KeyManager` (`KeyManager::mlock_seed`, which also ignores the `sodium_mlock` return value). Everything derived from it is in unlocked memory:

1. **Live tree handles.** `specie_xmss_keygen` / `specie_xmss_state_load` allocate a `specie_xmss::Bds` with `new`. The object holds `sk_seed` and `kp` (`node/consensus/xmss_w24.hpp:318-337`). `KeyManager::trees_` keeps one handle per address touched, for as long as the wallet is unlocked. None of these pages are locked. `specie_xmss_free` wipes `sk_seed`/`kp` on release, which is correct, but does not stop paging while the handle is live.
2. **Serialized tree state.** `XmssTree::save()` returns a `std::vector<uint8_t>` holding the full BDS state, including `sk_seed` (`Bds::save` writes `pw(sk_seed)`). Every caller drops it without wiping:
   - `KeyManager::load_tree`: `persist_tree_state(change, index, tree->save());` (key_manager.cpp:72)
   - `KeyManager::apply_leaf_fence`: `persist_tree_state(change, index, t.save());` (key_manager.cpp:103)
   - `XmssTree::sign_at`: `persist(save());` (xmss_tree.cpp:195), on every signature
   - inside the shim, `specie_xmss_state_save` builds a second temporary copy (`const std::vector<uint8_t> b = ...->save();`), and `specie_xmss_state_load` copies the input into `const std::vector<uint8_t> b(bytes, bytes + len)`. Neither copy is wiped.

   The wallet's own decrypt paths are careful here: `KeyManager::read_tree` wipes the opened plaintext with `ScopeWipe`. The encrypt direction is not.
3. **Crash dumps.** walletd sets `RLIMIT_CORE` to 0 (`main.cpp:82-87`). On Linux, when `kernel.core_pattern` pipes to a handler (systemd-coredump, apport, ABRT), the kernel does not enforce `RLIMIT_CORE`. The handler gets the limit as `%c` and decides for itself whether to honor it. systemd-coredump honors it. Whether apport or ABRT keep a dump of a packaged walletd depends on their configuration. walletd does not set `PR_SET_DUMPABLE=0` and does not apply `MADV_DONTDUMP` to secret pages. `specie-wallet-cli` (which receives the mnemonic from `createwallet`/`exportmnemonic` and the typed passphrase) and the Tauri shell (which holds the passphrase) suppress no dumps at all.

## Attack Scenario and Steps
1. A user runs walletd on a machine with unencrypted swap, or one that hibernates (hibernation writes even mlocked pages, but the point is that the spec-mandated control is absent), and sends a few payments. Memory pressure pages out heap pages holding a `Bds` (`sk_seed`, `kp`) or a freed `save()` buffer.
2. Later the adversary gets a copy of the disk or swap partition: a discarded or stolen disk, a VM snapshot, or a full-disk backup. This is the "stale backup or snapshot" holder in the threat model.
3. The adversary scans the image for BDS state (it starts with the fixed bytes `SPXB`, version 1, height 16, k 2, then the leaf cursor and `sk_seed`) or for 48-byte `sk_seed` candidates. It checks each candidate against the published owner roots and recovers the address's WOTS+ keys. With those it can sign for every coin at that address. It does not need to break `seed.enc` at all.

**Attack Requirements and Assumptions:**
- The adversary needs a raw disk or swap image, a hibernation file, or a crash dump. The threat model does not let it read the user's files directly, so this is an offline or forensic exposure, not a live local attack.
- Swap encryption (default on macOS and on most Linux full-disk-encryption setups) removes the swap path, though not dump handlers that ignore `RLIMIT_CORE`.

## Impact on Users
On hosts with plaintext swap or permissive dump handlers, per-address spend keys can be recovered from disk without the passphrase. That defeats the at-rest encryption that `seed.enc` and the sealed tree files provide. The master seed is better protected (mlocked, wiped) than the per-address secrets that can spend the same coins.

## Technical Details / Code Analysis
`wallet/core/src/key_manager.cpp:43-48`. Only the master seed is locked:
```cpp
void KeyManager::mlock_seed() {
  if (sodium_init() < 0)
    return;
  sodium_mlock(seed_.data(), seed_.size());   // return value ignored
  mlocked_ = true;
}
```
`wallet/core/src/key_manager.cpp:62-75`. A freshly built tree is serialized into an unwiped temporary:
```cpp
    tree = std::make_unique<XmssTree>(seed_for(change, index));
    persist_tree_state(change, index, tree->save());
```
`wallet/core/src/xmss_tree.cpp:193-196`. On every signature:
```cpp
  persist(save());
  verify_signed_leaf(owner, msg, leaf, sig, n);
```
`wallet/core/src/key_manager_store.cpp:99-111`. `persist_tree_state` seals `state` but neither it nor `wallet_seal` (wallet_mac.cpp:62-84) wipes the plaintext argument.

`node/src/ledger/wallet_abi_shim.cpp:280-296`:
```cpp
int32_t specie_xmss_state_save(const void* handle, uint8_t* out, size_t* out_len) {
  ...
  const std::vector<uint8_t> b = static_cast<const specie_xmss::Bds*>(handle)->save();   // never wiped
```
`wallet/walletd/src/main.cpp:82-87` is walletd's only dump control:
```cpp
    struct rlimit rl{};
    rl.rlim_cur = 0;
    rl.rlim_max = 0;
    ::setrlimit(RLIMIT_CORE, &rl);
```
A repository-wide search finds no `mlockall`, `MADV_DONTDUMP`, `PR_SET_DUMPABLE` or `sodium_malloc` in production wallet code.

## Reproduction
None (no toolchain in this container). To confirm:
- Swap and freed buffers: build walletd with ASan off, unlock a regtest wallet, send one payment, then run `gcore` (as the same user) on the process and search the core for the BDS state magic `SPXB\x01\x00\x00\x00\x10\x00\x00\x00` and the 48-byte `sk_seed` of address (0,0). It is derivable in a test from the known regtest seed via `expand_seed_xmss`. Expect multiple hits: the live `Bds`, plus freed `save()` buffers. Then `grep VmLck /proc/<pid>/status` shows that only one page is locked.
- Dump handlers: on a host with `core_pattern=|/usr/share/apport/apport ...` (or ABRT with `ProcessUnpackaged=yes`), run `kill -SEGV` on walletd and check `/var/crash` or `/var/spool/abrt` for a dump despite `RLIMIT_CORE=0`. Run `kill -SEGV` on `specie-wallet-cli` while it waits at the passphrase prompt, and check for a core file in its working directory when `ulimit -c unlimited` is set.

## Recommendations
- Allocate `Bds` handles and every serialized-state buffer from locked, guarded memory (`sodium_malloc`/`sodium_mlock`), or call `mlockall(MCL_CURRENT|MCL_FUTURE)` in walletd and handle `ENOMEM` explicitly.
- Wipe every `save()` result after use (a `ScopeWipe` in `load_tree`, `apply_leaf_fence`, `sign_at` and inside `specie_xmss_state_save`/`_load`).
- Add `prctl(PR_SET_DUMPABLE, 0)` (Linux) and `MADV_DONTDUMP` on secret regions in walletd, and the same `RLIMIT_CORE`/`PR_SET_DUMPABLE` hardening in `specie-wallet-cli` and the Tauri shell.
- Check the `sodium_mlock` return value and surface a warning when locking fails.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
