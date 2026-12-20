# libsodium is resolved unpinned from the build and run host, and the wallet takes its KDF cost, MAC primitive and RNG from that library's presets and generic aliases, checked only against the same macros

**Severity**: Info
**Impact**: Whatever libsodium the builder's OS provides at configure time, and whatever `libsodium.so` the end user's OS provides at run time, decides the Argon2id cost that seals the seed, the MAC that authenticates bindings, cursors and high-water records, and the RNG behind mnemonic entropy, nonces and Band-3 leaf draws. No version floor, hash or runtime version check exists. The tests compare against the same library macros, so a different or weakened library passes them.
**Validation Status**: Plausible
**Location**: `wallet/core/CMakeLists.txt:27-30,74` (`pkg_check_modules(SODIUM REQUIRED IMPORTED_TARGET libsodium)`); `cmake/Dependencies.cmake:5-13`; `ci/install_deps.sh:23,28` (`libsodium-dev`, Homebrew `libsodium`); `ci/Dockerfile:8-16`; `wallet/core/src/at_rest.cpp:28-49,135-138`; `wallet/core/src/wallet_mac.cpp:47,56` and `wallet/core/include/specie/wallet/wallet_mac.h:8,30`; `wallet/core/src/vault.cpp:301`; `wallet/core/test/at_rest_test.cpp:94-100`; `wallet/core/test/wallet_mac_test.cpp`
**Found by agent:** sub-property-auditor, batch = security-properties.md "Cryptographic and platform dependencies are pinned to reviewed versions" (B)
**Violates security property:** `security-properties.md#signer-library-correctness-as-used-by-the-wallet/production-build-composition-is-exactly-the-audited-code/cryptographic-and-platform-dependencies-are-pinned-to-reviewed-versions`
**In scope of audit?** Yes, at Info. The sub-property requires pinning and explicit parameters, and neither is in place. The audit's adversary does not control the build or run host's package manager, though. No attack inside the threat model is shown. This records a verification gap and a fragility.

## Description
**Provenance.** libsodium is the only external C library on the custody path. It supplies Argon2id (`crypto_pwhash`), XChaCha20-Poly1305, HMAC-SHA512 (BIP39 PBKDF2), `crypto_auth` (the wallet-file MAC), `crypto_generichash` (vault scope tag), SHA-256 and `randombytes_buf`/`randombytes_uniform`. It is found by `pkg_check_modules(... libsodium)` with no version constraint and linked through the pkg-config imported target, which means dynamically by default. The reference environment pins the Ubuntu base image by digest, but then runs `apt-get install libsodium-dev` against whatever the archive serves that day. On macOS, Homebrew provides the current formula. No hash, version floor (`>=`), `SODIUM_LIBRARY_VERSION_*` check or runtime `sodium_library_version_major/minor()` comparison exists. The repository does pin other external inputs: the Docker base image digest, the Aeneas toolchain by sha256 in `ci/wire_deps.pin`, Rust crates by `Cargo.lock` checksums, and consensus headers through `ci/vendor_pin.manifest`. libsodium is left out of all of these. The only effective floor is a compile error on versions without `crypto_pwhash_ALG_ARGON2ID13`/`crypto_aead_xchacha20poly1305_ietf_*`.

**Parameters from library presets and generic aliases.**
- `at_rest.cpp` writes new blobs with `crypto_pwhash_OPSLIMIT_SENSITIVE`/`MEMLIMIT_SENSITIVE`. The read cap (`MAX_OPS`/`MAX_MEM`) and floor (`crypto_pwhash_*_MIN`) are also library macros. These generic `crypto_pwhash_*` presets are the presets of libsodium's default algorithm. That default was Argon2i before 1.0.15 (opslimit 8, memlimit 512 MiB) and is Argon2id from 1.0.15 (opslimit 4, memlimit 1 GiB). These values are from upstream memory and need confirmation against the libsodium ChangeLog, which is not in tree. The wallet always runs Argon2id (`crypto_pwhash_ALG_ARGON2ID13`), but it takes the *cost* from whichever default algorithm the linked headers name. Consequences: the cost is not a wallet constant. A blob written by one build can exceed another build's `MAX_OPS`/`MAX_MEM` cap, and `at_rest_open` then returns `nullopt`, the same result as a wrong passphrase. The decode floor is libsodium's absolute minimum. That floor is already filed (see below).
- `wallet_mac.cpp` uses the generic `crypto_auth`/`crypto_auth_verify`, not `crypto_auth_hmacsha512256`. The header comment says "HMAC-SHA512-256" and hard-codes `WALLET_MAC_LEN = 32`. Nothing (no `static_assert(crypto_auth_BYTES == WALLET_MAC_LEN)`, no `crypto_auth_PRIMITIVE` check) ties the generic alias to the documented primitive or length. Every safety-critical wallet file depends on this MAC: `bindings.dat`, `keys/highwater`, `keys/tree*`, `used.dat`.
- `vault.cpp` uses generic `crypto_generichash` (BLAKE2b today) for the vault scope tag.
- RNG: `randombytes_buf`/`randombytes_uniform` use whatever default implementation the linked library has. The wallet never selects or checks it (`randombytes_implementation_name()`). Whether it aborts on RNG failure, and not returns, is the linked version's behavior.

**Tests are anchored to the library, not to fixed values.** `at_rest_test.cpp:99` checks `ops == crypto_pwhash_OPSLIMIT_SENSITIVE`, which compares the library against itself and holds for any version. `wallet_mac_test.cpp` checks only round-trip and tamper rejection, with no known-answer vector. `conformance/wallet_kats.json` pins BIP39 seed, derivation, salts, `vault_key` and replay blobs, but has no MAC, at-rest KDF or AEAD vector. A libsodium whose presets, `crypto_auth` primitive or RNG differ from what was reviewed passes every wallet test.

## Attack Scenario and Steps
No in-model attack is claimed. These are the concrete ways the gap shows up:
1. **Cross-build at-rest incompatibility.** Build A links a libsodium whose generic SENSITIVE preset is memlimit 1 GiB. Build B links one whose preset is 512 MiB (pre-1.0.15 Argon2i defaults). A `seed.enc` sealed by A has `mem = 1 GiB > MAX_MEM` on B, so B's `at_rest_open` returns `nullopt` and the operator is told the passphrase is wrong. This is availability only, but it is triggered by a library swap with no wallet code change.
2. **Silent strength drift.** A packager or distro ships a libsodium patched for constrained devices with lowered SENSITIVE presets, or a fork with a different `crypto_auth` primitive or RNG backend. The wallet builds, passes its tests, and seals seeds or authenticates signing state with parameters nobody reviewed.
3. **Run-time substitution.** walletd links libsodium dynamically. The library actually loaded is the end user's installed `libsodium.so`/`.dylib`, which may be a different and possibly vulnerable version from the one built against. Nothing at startup checks it.

**Attack Requirements and Assumptions:**
- Each scenario needs control over, or an unlucky state of, the build or run host's libsodium. The audit's adversary does not have that. Hence Info.

## Impact on Users
No direct fund loss is shown. The guarantees the wallet's documentation states for at-rest secrets (Argon2id at the SENSITIVE preset) and for signing-state integrity (HMAC-SHA512-256) are not guaranteed by the wallet. They depend on an unrecorded, unverified system library version. A divergent library goes unnoticed by both the build and the tests.

## Technical Details / Code Analysis
`wallet/core/CMakeLists.txt:27-30,74`:
```cmake
if(NOT TARGET PkgConfig::SODIUM)
  find_package(PkgConfig REQUIRED)
  pkg_check_modules(SODIUM REQUIRED IMPORTED_TARGET libsodium)
endif()
...
target_link_libraries(walletcore PUBLIC PkgConfig::SODIUM utf8proc)
```
`ci/install_deps.sh:23,28`: `... libsodium-dev libboost-dev libboost-test-dev"` / `BREW_BUILD="... libsodium:pc=libsodium ..."`.

`wallet/core/src/at_rest.cpp:28-49`:
```cpp
    ops = crypto_pwhash_OPSLIMIT_SENSITIVE;
    mem = crypto_pwhash_MEMLIMIT_SENSITIVE;
...
constexpr uint64_t MAX_OPS = crypto_pwhash_OPSLIMIT_SENSITIVE;
constexpr uint64_t MAX_MEM = crypto_pwhash_MEMLIMIT_SENSITIVE;
```
`wallet/core/src/at_rest.cpp:135-138`:
```cpp
  if (ops < crypto_pwhash_OPSLIMIT_MIN || ops > MAX_OPS)
    return std::nullopt;
  if (mem < crypto_pwhash_MEMLIMIT_MIN || mem > MAX_MEM)
    return std::nullopt;
```
`wallet/core/include/specie/wallet/wallet_mac.h:8,30` and `wallet/core/src/wallet_mac.cpp:45-48`:
```cpp
//   MAC     = crypto_auth(message, mac_key)                  (32 B, HMAC-SHA512-256)
constexpr size_t WALLET_MAC_LEN = 32;
...
  uint8_t mac[WALLET_MAC_LEN];
  crypto_auth(mac, body.data(), body.size(), key.data());
```
`wallet/core/test/at_rest_test.cpp:94-100`:
```cpp
    ::unsetenv("SPECIE_AT_REST_FAST_KDF");
    const auto sblob = at_rest_seal(PW, secret);
    uint64_t ops = 0;
    for (int i = 0; i < 8; i++)
      ops |= uint64_t(sblob[9 + i]) << (8 * i);
    Check(ops == crypto_pwhash_OPSLIMIT_SENSITIVE, "production at-rest write preset is SENSITIVE");
```
Contrast the parts that are pinned. BIP39 PBKDF2 calls the explicit `crypto_auth_hmacsha512_*` with a KAT-pinned seed (`wallet_kats.json` `vector.bip39_seed_hex`). The AEAD is the explicit `crypto_aead_xchacha20poly1305_ietf_*`. The Argon2 algorithm is the explicit `crypto_pwhash_ALG_ARGON2ID13`. The Tauri crates (`tauri` 2.13.0, `keyring` 3.6.3, `security-framework-sys` 2.17.0, `reqwest` 0.12.28) are pinned with crates.io checksums in `wallet/ui/src-tauri/Cargo.lock` (469 of 470 entries carry `checksum`, and the one without is the root crate). libevent and utf8proc are vendored in tree and built static. The walletd cookie RNG (`GetStrongRandBytes`) is in-tree code. libsodium is the outlier.

Related, already filed, not duplicated here: the absent production floor on the stored KDF cost (`test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf`), the macOS keychain item not selecting the data-protection keychain, which leaves the default keychain choice to the platform (`macos-keychain-presence-gate-unverified`), and reqwest's default system-proxy behavior (`tauri-shell-walletd-client-honors-system-http-proxy`).

## Reproduction
None. There is no compiler or libsodium in this container. To confirm:
- Configure the build against two libsodium installs, for example a source build of 1.0.14 and 1.0.18 (both have `ALG_ARGON2ID13`). Seal `seed.enc` with the 1.0.18 build and try `walletunlock` with the 1.0.14 build. Expect `nullopt` (a "wrong passphrase" error) from the `MAX_MEM` cap, if the upstream preset values above are right.
- Patch a local libsodium to change `crypto_pwhash_MEMLIMIT_SENSITIVE` and rebuild. `at_rest_test` still passes.
- `ldd specie-walletd | grep sodium` shows the dynamic dependency. Swapping `LD_LIBRARY_PATH` to a different libsodium loads it without any check.

## Recommendations
- Pin libsodium. Either vendor a specific release (verify the tarball sha256 and its minisign signature, as is done for Aeneas) and link it statically, or at least require `libsodium>=1.0.18` in `pkg_check_modules` and check `sodium_library_version_major()/minor()` against the compile-time `SODIUM_LIBRARY_VERSION_*` at startup.
- Replace library presets with wallet constants: `ARGON2ID_OPS = 4`, `ARGON2ID_MEM = 1 GiB` for writing, and explicit wallet-defined read bounds, using `crypto_pwhash_argon2id_*` names where presets are referenced at all. Use `crypto_auth_hmacsha512256` / `crypto_auth_hmacsha512256_verify` explicitly and `static_assert(crypto_auth_hmacsha512256_BYTES == WALLET_MAC_LEN)`. Use `crypto_generichash_blake2b` explicitly.
- Add known-answer vectors for the wallet MAC, the at-rest KDF+AEAD and the vault scope tag to `wallet_kats.json`, and assert numeric preset values in tests, not the macros.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
