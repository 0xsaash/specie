# Sub-property Audit Run: Local API traffic stays local (A); cryptographic and platform dependencies pinned (B)

**Batch**: security-properties.md, "The local API channel connects only the genuine daemon and local callers" → "Local API traffic stays local" (A); "Production build composition is exactly the audited code" → "Cryptographic and platform dependencies are pinned to reviewed versions" (B). These are two separate mechanisms, argued separately, as the dispatch asked.

```
Items audited:
- A (Local API traffic stays local): walletd listener argument closes (bind hard-wired to 127.0.0.1, not configurable, no config file/env path, ACL 127/8+::1); client side has two gaps — new Info issue tauri-shell-endpoint-loopback-check-bypassed-by-userinfo-form, plus existing tauri-shell-walletd-client-honors-system-http-proxy.
- B (Cryptographic and platform dependencies are pinned to reviewed versions): argument fails for libsodium (unpinned system package, dynamic link, no version floor/runtime check; KDF cost, MAC primitive, generichash and RNG taken from library presets/generic aliases; tests anchored to the same macros) — new Info issue libsodium-unpinned-and-wallet-crypto-parameters-taken-from-its-presets; Rust/Tauri crates, libevent, utf8proc, in-tree RNG close.
Items deferred:
Items skipped:
```

**Items audited** (readback):
- A (Local API traffic stays local): the walletd listener side closes. The client side has a gap: `endpoint_is_loopback` in the shell checks a different parse from the URL that reqwest actually connects to. Filed as `tauri-shell-endpoint-loopback-check-bypassed-by-userinfo-form` (Info). The proxy-routing gap is already filed as `tauri-shell-walletd-client-honors-system-http-proxy` and is cited, not re-filed.
- B (Cryptographic and platform dependencies are pinned to reviewed versions): fails for libsodium. Filed as `libsodium-unpinned-and-wallet-crypto-parameters-taken-from-its-presets` (Info). Everything else on the list closes or reduces to issues already filed.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `walletd binds only a loopback address under every configuration`. Closes. See A1–A4.
- Inside A: `walletd's accept-time ACL admits only loopback peers`. Closes. See A5.
- Inside A: `Every client that carries the operator credential or secrets connects only to a validated loopback socket, with the validation applied to the same parsed value used to connect`. Fails for the Tauri shell (userinfo parser differential, new issue). Closes for the CLI (literal `127.0.0.1`).
- Inside A: `Client transport does not reroute loopback traffic (system/env proxy, redirects)`. Fails for the Tauri shell (existing proxy issue). Redirects add nothing beyond the port-squatter issue (see A8).
- Inside A: `Development proxies holding the operator cookie forward only to loopback and listen only on loopback`. Fails in test tooling only (`WALLETD_TARGET` is unchecked). Not filed, because it is out of scope as test tooling. See Out-of-scope observations.
- Inside B: `External libraries on the custody path are version-pinned with verified provenance`. Fails for libsodium. Closes for the Tauri crates (Cargo.lock checksums), the npm packages (package-lock integrity) and the vendored libevent/utf8proc.
- Inside B: `The wallet sets security parameters and primitive choices explicitly rather than inheriting library presets or generic aliases`. Partly fails. The AEAD, Argon2 algorithm id and BIP39 HMAC are explicit. The Argon2 cost presets, `crypto_auth`, `crypto_generichash` and the randombytes backend are not.
- Inside B: `Tests anchor library behavior to fixed known answers`. Fails for the MAC, at-rest KDF/AEAD and scope tag (tautological or round-trip only). Closes for BIP39 and derivation (wallet_kats.json).
- Inside B: `Library initialization failure fails closed`. Closes, with one benign exception (`KeyManager::mlock_seed` silently skips mlock).

**Context loaded**:
- Process docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE. `context/specie/TARGET.md` (libsodium unpinned under Version drift; Cargo.lock pins; Not fetched list).
- security-properties.md header and the walletd-API, build-composition and signer-library subtrees.
- failure-modes.md: §local API (lines ~380-400, especially "Operator-configurable network ACLs or bind addresses expose…", "Listener bind logic falls back…", "A proxy or shell attaches the operator credential to a target … without a loopback check"); §dependency (lines 452-454); §vendored dependency (line 379).
- spec-statements.md: `#walletd-server-loopback-owner-only-cookie-comment`, `#node-httpserver-rpcbind-allowip-loopback-default-comment`, `#rm-walletd-cookie-loopback`, operator-guide statement at line 1269 (role cookies "on loopback (127.0.0.1)"), `#tauri-endpoint-loopback-check-comment`, UI README statement at line 1411 (`VITE_WALLETD_ENDPOINT`), the at-rest design comment at line 1451, and the wallet-spec statement at line 185 ("AEAD algorithm and container framing are implementation-defined … vault_key is pinned").
- Code: `wallet/walletd/src/{main.cpp,wallet_server.cpp,wallet_server.hpp,wallet_cli.cpp}`, `node/src/bitcoin_shell/httpserver.cpp` (GetBindAddresses, InitHTTPAllowList, InitHTTPServer, AcceptConnection ACL), `node/src/bitcoin_shell/httprpc.cpp` arg reads, `wallet/ui/src-tauri/src/{main.rs,keychain.rs}`, `Cargo.toml`, `Cargo.lock`, `tauri.conf.json`, `wallet/ui/{vite.config.ts,package.json,package-lock.json,src/app/wallet.ts,src/rpc/tauriTransport.ts}`, the e2e runners `wallet/ui/test/run-ui*-e2e.mjs`, `wallet/core/CMakeLists.txt`, `cmake/{Dependencies,Libevent}.cmake`, `ci/{install_deps.sh,Dockerfile,release.sh,vendor_integrity.sh,vendor_pin.manifest,wire_deps.pin,README.md}`, `wallet/core/src/{at_rest,wallet_mac,vault,bip39,key_manager,recovery_sign}.cpp`, `wallet_mac.h`, `wallet/core/test/{at_rest_test,wallet_mac_test}.cpp`, `conformance/wallet_kats.json` (section keys).
- Prior runs consulted as research: `webview-csp-capabilities-loopback-browser-daemon-auth`, `secret-egress-rpc-exports-frontend-cli`, `kdf-floor-passphrase-policy-keychain-gating`, `seed-fingerprint-vectors-entropy-reduction`, `2026-12-20-1422`.

## Argument summary

### A — Local API traffic stays local

**Claim (strongest reading).** For every configuration an operator can express (CLI flags, config files, environment, defaults), walletd accepts TCP connections only on a loopback interface. Every wallet client that sends the operator/observer/delegate cookie or secret-bearing bodies (passphrase, mnemonic), or receives secret-bearing responses (`exportmnemonic`, `generatemnemonic`), sends them only to a loopback socket, unless an encrypted, authenticated channel is in place. No such channel exists in the code, so the claim reduces to "loopback only, always". The adversary is the network (passive or active) plus local unprivileged processes. The latter are covered by the sibling "Clients authenticate the daemon" item, not here.

**Server side.**
- A1. *Bind address is not operator-controllable.* `WalletServerOptions::bind` defaults to `"127.0.0.1"` (`wallet_server.hpp:26`). The only writer is that default. `grep` finds no assignment of `opts.bind` in `wallet/` outside the header. `main.cpp` sets only `datadir`, `chaintype` and `port` (`main.cpp:474-476`). The argv loop (`main.cpp:108-221`) has no bind or allow-IP option, and unknown options make the daemon exit (`main.cpp:218-221`). ✓
- A2. *No config-file or environment path into the framework args.* walletd never calls `ReadConfigFiles` or `ReadSettingsFile`. The only callers are `node/src/node/init.cpp:692` and `node/src/cli/specie-cli.cpp:199`, which are different binaries. `gArgs` in walletd is populated only by `ForceSetArg` (`wallet_server.cpp:111-120`). The only `getenv` calls in walletd are `HOME` and the two test switches (`main.cpp:294,298`). ✓
- A3. *Forced framework args yield a loopback-only endpoint list.* `ForceSetArg("-rpcbind", "127.0.0.1")` and `ForceSetArg("-rpcallowip", "127.0.0.1")` are both non-empty, so `GetBindAddresses` (`httpserver.cpp:208-239`) takes the explicit branch and returns `[("127.0.0.1", port)]`. The fallback branch would also be loopback only (`::1`, `127.0.0.1`), so a partial specification cannot fall back to a wildcard either. ✓
- A4. *No DNS on bind.* `InitHTTPServer` resolves with `Lookup(address_string, port, false)` (`httpserver.cpp:1368`), so the numeric literal is used as-is and no resolver input reaches the bind. The `IsBindAny()` warning path cannot trigger, because `127.0.0.1` is not "any". `bind_success` must be true or start fails (`:1384-1387`). ✓
- A5. *Accept-time ACL.* `InitHTTPAllowList` admits `127.0.0.0/8`, `::1` and the forced `-rpcallowip 127.0.0.1` (`httpserver.cpp:90-113`). `AcceptConnection` drops any peer that fails `ClientAllowed` (`:848-852`). The socket is IPv4 `127.0.0.1`, so the ACL is a redundant second layer. ✓
- A6. *No other listener in the walletd process.* The only `bind`/`listen` calls under `wallet/` are in `wallet/indexer/` (a separate binary, out of scope). The recovery console is a terminal. ✓

Server-side conclusion: walletd's listener is loopback only under every configuration the code admits. The failure modes "operator-configurable bind/ACL exposes the API" and "bind logic falls back to wildcard" do not apply, because the options do not exist and the fallback is loopback.

**Client side.**
- A7. *CLI.* `HttpPost` connects with `evhttp_connection_base_new(base, nullptr, kDefaultHost, port)`, where `kDefaultHost = "127.0.0.1"` (`wallet_cli.cpp:38,241-244`). Only the port is configurable (`--rpcport`, range-checked at `:347-351`). Plaintext stays on loopback. ✓
- A8. *Tauri shell.* The endpoint comes from `VITE_WALLETD_ENDPOINT` (`main.rs:208`), and the webview cannot change it (`TauriTransport.call` passes only `method, params`; `tauriTransport.ts:40`). The shell validates with `endpoint_is_loopback` at startup (`:210`) and per call (`:162`), then connects to `format!("http://{endpoint}/")` (`:178`).
  - **Gap 1 (new).** The validator's split on the last `:` and reqwest's WHATWG URL parse disagree on user-info. `127.0.0.1:18645@evil.example` passes as host `127.0.0.1` but connects to `evil.example:80`. The tests (`main.rs` `loopback_only`) do not cover `@`. Filed as `tauri-shell-endpoint-loopback-check-bypassed-by-userinfo-form`. It is Info because only the operator's launch environment sets the value.
  - **Gap 2 (existing).** `reqwest::blocking::Client::new()` keeps reqwest's default system/env proxy support, so even a genuine loopback endpoint can be routed in plaintext to a proxy host. Already filed: `tauri-shell-walletd-client-honors-system-http-proxy`. Not re-filed.
  - Redirects: reqwest follows redirects by default and strips `Authorization` across hosts, but a 307/308 re-sends the body. Only the process answering on the loopback port can issue a redirect, and that process already has the body. That is the port-squatter issue (`clients-send-operator-cookie-and-secrets-to-loopback-port-squatter`). Nothing additional here.
  - `localhost` acceptance: it resolves through the system resolver. An unprivileged adversary cannot change `/etc/hosts`. The `::1` squat exposure is already covered by the squatter issue.
- A9. *Development proxy (`vite.config.ts`).* It forwards `/rpc` with the operator cookie to `WALLETD_TARGET ?? "http://127.0.0.1:18645"` with no loopback check and over plaintext. It is active only when `WALLETD_COOKIE_PATH` is set, and only the e2e runners set that (`test/run-ui*-e2e.mjs`). Vite's default `server.host` is `localhost`, so the proxy listens on loopback unless `--host` is passed. This is test tooling that cannot reach a production build, so it is not filed (see Out-of-scope observations). The related `vite preview` issue is already filed.

**Failure-mode cross-check.** "Operator-configurable network ACLs or bind addresses…": does not apply (A1–A3). "Listener bind logic falls back…": the fallback is loopback (A3). "A proxy or shell attaches the operator credential to a target from configuration or environment without a loopback check, or over plaintext": the shell has a check, but it can be bypassed (Gap 1) and the system proxy (Gap 2) defeats it. The dev proxy has no check, but it is test tooling.

**Verdict for A.** The walletd listener half closes. The "requests never cross a network in cleartext" half has two client-side gaps, one new (Info) and one already filed.

### B — Cryptographic and platform dependencies pinned to reviewed versions

**Claim (strongest reading).** Each library supplying KDF, AEAD, MAC, randomness, keychain, HTTP or IPC to the custody path is (i) pinned to an exact reviewed version with verified provenance (hash or signature, or vendored in tree), not resolved from the build or run host, and (ii) used with security-relevant parameters and primitive choices fixed by the wallet (named algorithm, numeric costs, explicit sizes, explicit RNG source, explicit keychain and TLS options), not taken from library defaults or generic aliases that can change between versions. Tests should anchor these to fixed known answers.

**Per dependency.**
- B1. *libsodium (KDF, AEAD, MAC, HMAC-SHA512, SHA-256, generichash, RNG).*
  - Provenance: `pkg_check_modules(SODIUM REQUIRED IMPORTED_TARGET libsodium)` with no version (`wallet/core/CMakeLists.txt:27-30`, `cmake/Dependencies.cmake:8`). It comes from `apt libsodium-dev` or Homebrew (`ci/install_deps.sh:23,28`). The Docker base image is digest-pinned but apt content is not (`ci/Dockerfile:8-16`). Linking is dynamic through the pkg-config imported target, so the run-time library is the end user's. There is no `SODIUM_LIBRARY_VERSION_*` check and no runtime `sodium_library_version_*` check. `ci/vendor_integrity.sh` covers only consensus headers and KATs. libsodium appears in no pin file, unlike Aeneas (`ci/wire_deps.pin`, sha256). **Gap.**
  - Parameters:
    - AEAD is explicit: `crypto_aead_xchacha20poly1305_ietf_*`, with nonce from `*_NPUBBYTES` (`at_rest.cpp`, `vault.cpp`, `wallet_mac.cpp`). ✓
    - Argon2 algorithm is explicit: `crypto_pwhash_ALG_ARGON2ID13`. ✓
    - Argon2 cost is not explicit: write and cap both use generic `crypto_pwhash_{OPS,MEM}LIMIT_SENSITIVE`, and the floor uses `crypto_pwhash_*_MIN` (`at_rest.cpp:38-49,135-138`). These generic presets track libsodium's default algorithm (Argon2i before 1.0.15; from upstream memory, not verifiable in tree). **Gap.**
    - BIP39 HMAC is explicit (`crypto_auth_hmacsha512_*`, `bip39.cpp:61-69`) and pinned by `wallet_kats.json` `vector.bip39_seed_hex`. ✓
    - The wallet-file MAC uses generic `crypto_auth`/`crypto_auth_verify`, while the header documents HMAC-SHA512-256 and hard-codes `WALLET_MAC_LEN = 32` with no `static_assert` (`wallet_mac.cpp:47,56`; `wallet_mac.h:8,30`). **Gap.**
    - The vault scope tag uses generic `crypto_generichash` (`vault.cpp:301`). Minor gap.
    - RNG: `randombytes_buf`/`randombytes_uniform` with the library's default backend, never selected or checked. Whether RNG failure aborts is the linked version's behavior. **Gap** (verification only).
  - Initialization: every `sodium_init() < 0` site throws or returns failure (`at_rest.cpp:54`, `bip39.cpp:211`, `wallet_mac.cpp:65,93`, `vault.cpp:300,325,358`, `recovery_sign.cpp:42`, `wallet_recovery_console.cpp:103`, `wallet_cli.cpp:302`). The exception is `KeyManager::mlock_seed` (`key_manager.cpp:44`), which silently skips mlock, a hardening step only. `randombytes_buf` callers in walletd that run before any `sodium_init` rely on libsodium's lazy RNG init, which is upstream behavior. ✓
  - Tests: `at_rest_test.cpp:99` compares against the same macro (tautological). `wallet_mac_test.cpp` checks round-trip and tamper only. There are no MAC, KDF or AEAD KATs in `wallet_kats.json` (sections: kdf, vector, coordinate_coverage, recovery). **Gap**, per AUDIT-GUIDE §8: the check is anchored to the library, not to an authoritative value.
  - Filed: `libsodium-unpinned-and-wallet-crypto-parameters-taken-from-its-presets` (Info). There is no in-model attacker, because the adversary does not control the build or run host.
- B2. *Tauri / IPC runtime, keychain crates, reqwest/rustls.* `wallet/ui/src-tauri/Cargo.lock`: 470 packages, 469 with crates.io `checksum` (the root crate has none), and no git sources. Versions: `tauri` 2.13.0, `wry` 0.58.2, `keyring` 3.6.3, `security-framework(-sys)` 3.7.0/2.17.0, `reqwest` 0.12.28 and 0.13.5, `rustls` 0.23.48, `ring` 0.17.14. Cargo verifies checksums on fetch, so provenance is verified. Lockfile enforcement is soft: the documented commands are `cargo test`, `npm run tauri dev/build` without `--locked`. Cargo still uses the present lock unless the manifest forces a change. No release packaging script for the shell exists in `ci/`. ✓ with a note.
  - System libraries unavoidably resolved from the host: WebKitGTK/WebView2/WKWebView, `openssl-sys` via reqwest's default `native-tls`, and libdbus via `keyring` `sync-secret-service`. TLS is never used for walletd traffic (`http://`). On non-macOS, keyring is used only for `delete_credential`. These are platform components, noted and not filed.
  - Parameters: keychain attributes are explicit (`kSecAttrAccessibleWhenPasscodeSetThisDeviceOnly`, `kSecAccessControlUserPresence`, `kSecUseAuthenticationUISkip`; `keychain.rs:35-85`). The data-protection keychain is not selected, so the platform default applies. Already filed as `macos-keychain-presence-gate-unverified`. reqwest's proxy default is already filed (`tauri-shell-walletd-client-honors-system-http-proxy`). Tauri custom-command ACL defaults are already filed (`tauri-walletd-rpc-forwards-every-method-without-allowlist-or-capability-acl`).
- B3. *npm (`@tauri-apps/api`, CLI, Vite).* `package-lock.json` has `integrity` on each `@tauri-apps/*` entry. CI uses `npm ci` (`ci/README.md:22`), while the READMEs and demo use `npm install`, which still honors the lock within ranges. ✓. There is a version skew: JS `@tauri-apps/api` 2.11.0 against the Rust `tauri` 2.13.0. Noted only.
- B4. *libevent (HTTP client for the CLI and node client; walletd's server is the in-tree socket-based `httpserver.cpp`).* Vendored in tree at `node/third_party/libevent`, built static with TLS backends disabled (`cmake/Libevent.cmake:7-30`). It is pinned by the repository commit. Nothing verifies it against an upstream 2.1.13 hash, which is the existing failure mode at line 379. Not filed: the code built is the in-tree, auditable code. ✓
- B5. *Other RNG.* walletd cookie secrets use in-tree `GetStrongRandBytes` (`wallet_server.cpp:55,60`; bitcoin_shell `random.cpp`). ✓ (in tree).
- B6. *utf8proc (BIP39 NFKD).* Vendored and static (`wallet/core/CMakeLists.txt:32-38`). ✓

**Verdict for B.** It fails on libsodium, the one external C library on the custody path, both for provenance and for parameters taken from presets and aliases. Everything else is pinned, vendored, or reduces to issues already filed.

**Issues filed**:
- `audits/wallet-onetime-key/issues/plausible/tauri-shell-endpoint-loopback-check-bypassed-by-userinfo-form.md` (Info, A)
- `audits/wallet-onetime-key/issues/plausible/libsodium-unpinned-and-wallet-crypto-parameters-taken-from-its-presets.md` (Info, B)

Existing issues cited, not duplicated: `tauri-shell-walletd-client-honors-system-http-proxy` (A), `clients-send-operator-cookie-and-secrets-to-loopback-port-squatter` (A, redirect and localhost note), `vite-preview-inherits-unguarded-operator-cookie-proxy` (A9 neighbor), `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf` (KDF floor), `macos-keychain-presence-gate-unverified` (keychain default), `tauri-walletd-rpc-forwards-every-method-without-allowlist-or-capability-acl` (IPC defaults).

**Unanchored findings**: none.

**Out-of-scope observations**:
- Dev proxy `vite.config.ts:18,52-69`: `WALLETD_TARGET` is unchecked, so the operator cookie can be attached to any `http://` target. If `vite --host` is used, the `/rpc` proxy (whose session token is embedded in the served bundle) is reachable from the LAN. This is test tooling, driven only by `wallet/ui/test/run-ui*-e2e.mjs` with loopback targets, and it cannot reach a production build.
- `KeyManager::mlock_seed` (`key_manager.cpp:42-45`) silently skips `sodium_mlock` when `sodium_init` fails, and ignores the `sodium_mlock` return value. This is hardening only. The swap exposure is already covered by `tree-secrets-in-unlocked-unwiped-memory-reach-swap-and-dumps`.
- JS `@tauri-apps/api` 2.11.0 against Rust `tauri` 2.13.0 version skew.

**Items to add to enumeration lists**:
- **To `failure-modes.md`**: `A client's endpoint validator parses the configured address differently from the URL/socket layer that connects (user-info "@", path, percent-encoding, bracket forms), so a string that passes the loopback check connects to a remote host.` (§local API, under "A proxy or shell attaches the operator credential…").
- **To `failure-modes.md`**: `Tests of library-provided crypto compare against the same library macros or only round-trip, with no fixed known-answer vectors, so a different or weakened library version passes them.` (§dependencies, under line 454.)
- **To `failure-modes.md`**: `Generic library aliases (crypto_auth, crypto_generichash, crypto_pwhash_*_SENSITIVE) are used where the documentation names a specific primitive or cost, with hard-coded sizes not statically tied to the alias.`
- **To `code-locations.md`**: `wallet/core/CMakeLists.txt` (`pkg_check_modules` libsodium), `cmake/Dependencies.cmake`, `cmake/Libevent.cmake`, `ci/install_deps.sh`, `ci/Dockerfile`, `ci/vendor_integrity.sh` + `ci/consensus_pin_surface.txt` (what is and isn't pinned), `wallet/ui/src-tauri/Cargo.lock`, `wallet/ui/package-lock.json`, `wallet/core/test/at_rest_test.cpp:94-100` (preset assertion), `wallet/ui/test/run-ui*-e2e.mjs` (dev-proxy env).
- **To `spec-statements.md`**: the `wallet_mac.h` header comment "MAC = crypto_auth(message, mac_key) (32 B, HMAC-SHA512-256)" and "Every safety-critical wallet file … is protected by this single primitive" (a design statement that this run relied on).

**Missing from targets**:
- libsodium source/ChangeLog (upstream github.com/jedisct1/libsodium). Needed to confirm the generic `crypto_pwhash_*_SENSITIVE` values per version (Argon2i defaults before 1.0.15, Argon2id from 1.0.15), the `crypto_auth` primitive's stability guarantee, and `randombytes` failure behavior. Already listed in `missing.md` by earlier runs; this re-confirms the need.
- reqwest 0.12.28 / url crate source: to confirm that reqwest moves URL user-info into an `Authorization` header and appends, not replaces, the explicit `basic_auth`. It does not affect whether the cookie reaches the remote host.

**Ambiguities / uncertainties**:
- A: "unless an encrypted, authenticated channel is in place". No such channel exists in code, so I read the item as "loopback only". Client-side configuration by the operator is outside the adversary's powers. Both client gaps are rated accordingly (Info, and the existing proxy issue is Low).
- B: the preset history (Argon2i vs Argon2id generic presets) is from upstream memory, not verifiable in tree. The issue's scenario 1 depends on it, and the issue says so.
