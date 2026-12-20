# Sub-property Audit Run: KDF floor, passphrase policy, keychain gating (A–D)

**Batch**: security-properties.md, "Secret key material never exists in cleartext at rest". Grandchildren of "Passphrase-based at-rest encryption is adequate" (A, B) and of "OS-keychain passphrase storage is scoped" (C, D).

```
Items audited:
- A (At-rest KDF parameters have an enforced floor): argument FAILS. at_rest_open accepts any stored Argon2id cost down to libsodium's absolute minimum (ops=1, mem=8 KiB), and no path re-seals a weak blob. Same root cause as the existing issue test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf, which already names this sub-property. No new file.
- B (Passphrase policy is enforced uniformly): argument FAILS. Every walletd sealing path refuses only the empty string and at most warns below 8 bytes. The CLI checks nothing. Only the React UI enforces 8 characters. Same root cause as the existing issue daemon-passphrase-policy-weaker-than-ui. No new file. Extra details for that issue are below.
- C (Keychain item is device-bound and presence-gated): argument does not close on macOS. The code requests WhenPasscodeSetThisDeviceOnly + UserPresence but never selects the data-protection keychain. On other platforms it closes trivially, because nothing is stored. Same root cause as the existing issue macos-keychain-presence-gate-unverified. No new file.
- D (Passphrase remember is refused where the OS cannot gate it): argument closes at the code level. Non-macOS store is a hard Err with no keyring fallback. On macOS every failure returns Err and nothing falls back. The one residual gap is that a macOS add which succeeds while the OS ignores the gate is not detected. That is C's root cause.
Items deferred: none
Items skipped (with reason): none
```

**Items audited** (coordinator form):
- A (At-rest KDF parameters have an enforced floor): gap. The root cause is already filed in `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf`.
- B (Passphrase policy is enforced uniformly): gap. The root cause is already filed in `daemon-passphrase-policy-weaker-than-ui`.
- C (Keychain item is device-bound and presence-gated): verification gap on macOS. The root cause is already filed in `macos-keychain-presence-gate-unverified`.
- D (Passphrase remember is refused where the OS cannot gate it): argument closes. Its macOS residual depends on C.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Stored KDF parameters are bounded below by a production floor on decode`. Fails: the floor is crypto_pwhash_*_MIN.
- Inside A: `Stored KDF parameters are bounded above (DoS cap)`. Closes: capped at SENSITIVE before any work.
- Inside A: `A weak blob cannot be produced by a party without the passphrase`. Closes: the header, including ops/mem, is AEAD AAD under a key derived from the passphrase. A "substituted" weak blob therefore only opens if the substituter knew the passphrase. The live risk is blobs the wallet itself sealed weakly (FAST_KDF on testnet/regtest, or any older or alternative writer), which stay accepted forever.
- Inside A: `Weak blobs are upgraded on next unlock`. Fails: no re-seal on unlock, and no passphrase-change RPC.
- Inside B: `Every sealing RPC applies the daemon minimum`. Fails: the minimum is a warning only.
- Inside B: `Every front end applies the same policy as the daemon`. Fails: the UI uses 8 UTF-16 units, the daemon uses 8 bytes (warning), the CLI uses none.
- Inside B: `The weak-passphrase warning reaches the operator on every sealing path`. Fails: the prepare_handoff branch drops it (detail below).
- Inside C: `Item is non-synchronizable`. Holds if the item reaches the data-protection keychain (ThisDeviceOnly, no kSecAttrSynchronizable). Unverified otherwise.
- Inside C: `Item release requires presence`. Holds if the data-protection keychain honours kSecAccessControlUserPresence. Unverified (C's issue).
- Inside C: `Existence probe and delete do not release the secret`. Closes: exists() requests no data, and delete returns none.
- Inside D: `Non-macOS store is refused`. Closes.
- Inside D: `macOS store failure is not retried into a weaker store`. Closes.
- Inside D: `Legacy ungated entries are purged`. Closes on non-macOS only, and only best-effort: a purge failure is just logged. See Ambiguities for macOS.

**Context loaded**:
- Code: `wallet/core/src/at_rest.cpp` (whole file), `wallet/core/include/specie/wallet/at_rest.h`, `wallet/core/test/at_rest_test.cpp` (preset test); `wallet/walletd/src/main.cpp` (arg parsing 95-235, env strip 294-302, boot seal 375-417); `wallet/walletd/src/wallet_rpc_setup.cpp` (`vet_new_passphrase`, `createwallet`, `prepare_receiver`, `importmnemonic`, `exportmnemonic`); `wallet/walletd/src/wallet_restore.cpp` (`restore_from_mnemonic` 92-140, 270-315); `wallet/walletd/src/wallet_disaster_restore.cpp` (20-100); `wallet/walletd/src/wallet_cli.cpp` (prompts 110-150, dispatch 340-420); `wallet/ui/src-tauri/src/{keychain.rs,main.rs}`, `Cargo.toml`, `Cargo.lock` (keyring 3.6.3), `tauri.conf.json`; `wallet/ui/src/app/{passphrase.ts,biometric.ts}`, `src/screens/{Onboarding,Restore,Unlock}.tsx`.
- Grep sweep: every `crypto_pwhash` / `at_rest_*` call site in the repo outside tests. The only passphrase-KDF decoder is `at_rest_open`, and the only passphrase-sealed file is `seed.enc`. No Rust or TS code derives a key from a passphrase.
- Spec: wallet spec l.227-229 ("MUST store them encrypted at rest"); `#at-rest-header-kdf-params-in-blob-comment`, `#tauri-keychain-presence-acl-comment`, `#tauri-biometric-macos-only-comment`, file-formats `seed.enc` roles. Neither the spec nor the docs define a numeric production KDF minimum or a passphrase minimum.
- Failure modes: l.25, 32, 35, 37, 38, 369, 370, 414, 453, 454.
- Prior material: run logs `2026-12-20-at-rest-sealing-children.md` and `2026-12-20-keychain-nonce-reseal-emission.md`, and the four related plausible issues. Every claim below was re-read from code.

## Argument summary

### A. At-rest KDF parameters have an enforced floor

Claim, strongest reading: every decoder of a passphrase-sealed blob refuses a blob whose stored Argon2id cost (ops, mem) is below the production write preset, or below some pinned production floor. A blob sealed weakly, whether substituted, downgraded or produced by a test preset, is therefore never accepted as the wallet's seed. Adversaries: whoever can supply or alter a datadir copy or backup, and the wallet itself sealing weakly under a test switch.

1. *Decoder set.* `at_rest_open` (`at_rest.cpp:117-162`) is the only decoder. It is reached through `at_rest_read` from `wallet_unlock.cpp:69`, `wallet_rpc_setup.cpp:180,315`, `wallet_restore.cpp:126`, `wallet_disaster_restore.cpp:32`, `wallet_rpc_transfer.cpp:19` and `wallet_rpc_vault.cpp:290`. No other `crypto_pwhash` call exists in the wallet. Holds.
2. *Header authenticity.* The header (magic, version, ops, mem, salt, nonce) is the AAD of XChaCha20-Poly1305 (`:102-110`, `:155-156`), under a key derived with those same ops/mem from the passphrase. Someone without the passphrase cannot rewrite ops/mem on an existing blob (the AEAD fails), and cannot mint a fresh blob that the user's passphrase opens. Holds. This narrows "substituted or downgraded": a third party cannot downgrade the user's blob.
3. *Floor check.* `:135-138` accepts `ops ∈ [crypto_pwhash_OPSLIMIT_MIN, OPSLIMIT_SENSITIVE]` and `mem ∈ [crypto_pwhash_MEMLIMIT_MIN, MEMLIMIT_SENSITIVE]`. In libsodium, OPSLIMIT_MIN is 1 and MEMLIMIT_MIN is 8192 bytes. The upper bound is a DoS cap, as the comment at `:46-47` says. The lower bound is libsodium's absolute floor, not a production floor. **Gap.** A blob sealed under INTERACTIVE (FAST_KDF, `:28-44`, honoured on testnet and regtest per `main.cpp:294-302`), or under any lower cost by an older or alternative writer, is accepted indefinitely. The header comment in `at_rest.h:7-8` ("tampering (including a KDF downgrade) is detected") is true only for tampering by someone without the passphrase. It does not describe a floor. `at_rest.cpp:6` ("older blobs stay readable when the write preset changes") states the opposite design intent.
4. *Upgrade path.* No call site re-seals on unlock, and walletd registers no `walletpassphrasechange`. The method appears only in the UI/shell redaction lists (`tauri/main.rs:152`, `tauriTransport.ts:18`). A same-seed `importmnemonic` re-seals at the current write preset (`wallet_restore.cpp:287/308`), but nothing prompts the user to do it. **Gap**, part of the same root cause.
5. *The test suite depends on the missing floor.* CTest runs every wallet test with `SPECIE_AT_REST_FAST_KDF=1` and opens those INTERACTIVE blobs. A floor at INTERACTIVE would keep the tests green while ruling out anything weaker. A floor at SENSITIVE would need a test-only override, which leads back to the switch problem.

Verdict: argument fails at step 3. Root cause = `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf`, part 2 and its recommendation 3. That issue already cites this sub-property, so no new file. Static confirmation: build a blob with libsodium using `ops=1, mem=8192` and the known passphrase, then call `at_rest_open`. It returns the plaintext. Equivalently, seal with `SPECIE_AT_REST_FAST_KDF=1`, then unset it and `at_rest_read`. The second form is exercised implicitly by every walletd test.

### B. Passphrase policy is enforced uniformly

Claim: walletd refuses to seal any secret under a passphrase weaker than one minimum, and every front end (UI, CLI, shell, raw RPC) is bound by the same minimum. The UI must not be the enforcing check. Adversaries: a user mistake the wallet is meant to prevent, plus a later holder of a `seed.enc` copy.

1. *Sealing sites* (`at_rest_write` call sites):
   - Boot seal, `main.cpp:403`. This is **regtest-only in practice**. `--passphrase=` is refused off regtest (`:224-229`). With `--passphrase-file` off regtest, the seed can only be the demo seed (`:102-103`, and `--seed-hex` is refused at `:224`), and `:381-384` refuses to seal it off regtest. So the existing B issue's claim that the boot path seals unvetted on a fresh non-regtest datadir does not reach a real network. This is a correction to that issue, not a new finding.
   - `createwallet`, `wallet_rpc_setup.cpp:157`, after `vet_new_passphrase` at `:140`.
   - `prepare_receiver` (handoff), `:200`, vetted at `:264`.
   - `restore_from_mnemonic`, `wallet_restore.cpp:287` and `:308`, vetted at `:264`.
   - Disaster `prepare_at_tip`, `wallet_disaster_restore.cpp:91`, vetted at `:264`.
2. *Daemon rule.* `vet_new_passphrase` (`wallet_rpc_setup.cpp:29-38`) throws only on empty. Below 8 **bytes** (`p.size()`) it returns a warning string, and sealing proceeds. **Gap**: the daemon is not the enforcer.
3. *Warning delivery.* `createwallet`, ordinary import and disaster import push `warning` into the result. In the `prepare_handoff` branch, `importmnemonic` returns `prepare_receiver(...)` directly (`:282`) and drops `pass_warning`. A handoff receiver is sealed under a 1-character passphrase without even the warning. This is a new detail with the same root cause.
4. *Front ends.*
   - UI: `passphrase.ts:6-11` sets an 8-character minimum, counted in UTF-16 units. `Onboarding.tsx:66,125` and `Restore.tsx:30-31` gate the button on it. That covers createwallet, ordinary restore and handoff prepare. The UI has no disaster-restore screen; `client.ts` supports it, but no screen calls it.
   - CLI: `PromptNewPassphrase` (`wallet_cli.cpp:132-144`) rejects only empty input. With non-TTY stdin it skips confirmation.
   - Raw RPC and webview script: whatever walletd accepts (`walletd_rpc` forwards every method; see `tauri-walletd-rpc-forwards-every-method-without-allowlist-or-capability-acl`).

   The front ends diverge. The UI is the only enforcer, and its check is a disabled button, not a gate at the transport.
5. *Unit mismatch.* The UI counts UTF-16 units and the daemon counts bytes. Three CJK characters are 9 bytes, so the daemon accepts them silently while the UI refuses them. The UI is the stricter of the two, so this matters only for the policy-divergence finding.

Verdict: fails at step 2. Root cause = `daemon-passphrase-policy-weaker-than-ui`. No new file. Details for the validator: the boot-path claim is regtest-only, the prepare_handoff path drops the warning, and the units differ. Confirm with `specie-wallet-cli importmnemonic` on testnet using passphrase `a`: the CLI accepts it, walletd seals it, and the result has `warning`. Repeat with `prepare_handoff=true`: the result has no `warning`.

### C. Keychain item is device-bound and presence-gated

Claim: the remembered at-rest passphrase lives only in an item that cannot sync or migrate off the device, and the OS releases it to the shell only after user presence (biometry or device passcode). Holds on every platform the shell builds for.

1. *Non-macOS.* `kc_store` is a constant Err (`main.rs:40-45`), `biometric_release` is Err (`:59-62`) and `kc_exists` is false (`:46-49`). Nothing is stored, so the claim holds vacuously. Test `non_macos_refuses_to_store` (`main.rs`, tests) pins this.
2. *macOS store attributes.* `keychain.rs:42-68`: `SecAccessControlCreateWithFlags(kSecAttrAccessibleWhenPasscodeSetThisDeviceOnly, kSecAccessControlUserPresence)` is attached as `kSecAttrAccessControl`. There is no `kSecAttrSynchronizable` (default false) and **no `kSecUseDataProtectionKeychain`**. If the item lands in the data-protection keychain, ThisDeviceOnly prevents sync and backup migration, and UserPresence gates `read` (`:83-97`). Those steps close.
3. *Routing.* Whether macOS routes a SecItemAdd that carries `kSecAttrAccessControl`, but not `kSecUseDataProtectionKeychain`, to the data-protection keychain, to the file-based login keychain (ignoring the ACL), or fails (errSecMissingEntitlement or -50) cannot be settled statically. `tauri.conf.json` declares no keychain-access-group entitlement. **Gap.** The `exists()` probe uses `kSecUseAuthenticationUISkip` (`:71-80`), which by Apple's documentation skips items that need authentication. If the gate works, the Touch ID button never appears. If the button appears, that suggests the item is ungated.
4. *No release without presence elsewhere.* `exists()` returns no data. `delete` returns none. `biometric_unlock` (`main.rs:89-101`) sends the released value straight to walletd and never returns it to the webview. These close.

Verdict: verification gap at step 3. Root cause = `macos-keychain-presence-gate-unverified`. No new file. Settle it on a macOS 13+ host by remembering a passphrase and then running `security find-generic-password -s cash.specie.wallet -a seed-passphrase -w`. If that prints the passphrase, or Keychain Access shows the item under "login" with an app ACL, the item is ungated (violation). Also check the SecItemAdd OSStatus, and whether the Touch ID button appears after remembering.

### D. Passphrase remember is refused where the OS cannot gate it

Claim: on any platform without a device-bound, presence-gated store, and whenever creating the gated item fails, remember is refused, with no fallback to keyring, Secret Service, Credential Manager, a file, webview storage or a weaker keychain class.

1. *Platform gate.* `biometric_storage_supported()` is `cfg!(target_os="macos")` (`main.rs:19-21`). On non-macOS, `kc_store` returns Err unconditionally. The `keyring` crate (features `windows-native`, `sync-secret-service`) is linked there, but its only use is `kc_delete` (`:51-58`), which deletes. Closes.
2. *Legacy purge.* At startup on non-macOS, `kc_delete()` removes any legacy item under the same identity (`main.rs:219-223`). If that fails, the shell only logs it. The item is never read back, though, because `biometric_release` is Err. Closes for the "no fallback" claim. The cleanup itself is best-effort.
3. *macOS failure paths.* `store` deletes any existing item first, then returns Err on a null access control (`keychain.rs:52-54`) or a non-success `SecItemAdd` (`:62-67`). That covers the passcode-not-set case, because WhenPasscodeSet makes the add fail. There is no retry without the ACL and no alternate class. Closes.
4. *UI.* `Unlock.tsx:214-215` calls `biometric.remember(pw)` only after a successful `walletunlock`, and only if `bioAvailable`. It swallows errors. A grep of `wallet/ui/src` and `wallet/` finds no other store: no `localStorage` or `sessionStorage` of the passphrase (localStorage holds only the onboarding flag at `App.tsx:75,112`) and no keytar or secret-tool. Closes. The swallowed error is UX only: the user is not told that remember failed.
5. *Silent ungated success.* If macOS accepts the add but ignores the gate (C, step 3), the code cannot tell, because it never verifies after storing. This is C's gap restated, not a separate failure.

Verdict: argument closes at code level. The macOS residual is C's root cause.

**Issues filed**: none. Every gap is the root cause of an existing plausible issue:
- A → `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf.md`
- B → `daemon-passphrase-policy-weaker-than-ui.md` (corrections and additions above)
- C, D-residual → `macos-keychain-presence-gate-unverified.md`

**Unanchored findings**: none.

**Out-of-scope observations**:
- The at-rest passphrase bytes are fed to Argon2id without Unicode normalization (`at_rest.cpp:83-84`). A passphrase typed with composed and decomposed forms on different platforms or input methods yields different keys, so unlock can fail on another machine. This is availability only.
- The UI swallows `biometric.remember` errors (`Unlock.tsx:215`). The user believes Touch ID is on when it is not.

**Items to add to enumeration lists** (proposals only; not applied):
- **To `failure-modes.md`**: `A sealing path drops the policy warning or check that its sibling paths return (e.g. a handoff or recovery branch returns early before the warning is attached), so one flow seals under a weak passphrase silently.`
- **To `failure-modes.md`**: `Daemon and front-end passphrase minimums count different units (bytes vs UTF-16 code units vs code points), so "N characters" differs per layer.`
- **To `failure-modes.md`**: `The decoder's accepted KDF range is defined by library presets (crypto_pwhash_*_MIN / *_SENSITIVE) rather than pinned wallet constants, so the floor and cap move with the unpinned libsodium version.`
- **To `failure-modes.md`**: `A keychain lookup (read/exists) does not pin the same backend and attributes as the store, so it can match an older ungated item with the same service/account (e.g. a legacy file-based keychain or keyring entry) and release it without presence.`
- **To `security-properties.md`** (under A): `Weak at-rest blobs are upgraded — a blob found below the write preset is re-sealed at the production preset on the next successful unlock, or the operator is told it is weak.`
- **To `code-locations.md`**: `wallet/ui/src-tauri/src/main.rs main() lines 219-223 — non-macOS startup purge of legacy keyring item (best-effort, failure only logged).` and `wallet/walletd/src/wallet_rpc_setup.cpp importmnemonic line 282 — prepare_handoff branch returns without the WEAK_PASSPHRASE warning.`
- **To `spec-statements.md`**: none. The spec defines no numeric KDF or passphrase minimum. That absence is itself worth noting (see Ambiguities).

**Missing from targets**:
- Apple Security-framework documentation (TN3137, `kSecUseDataProtectionKeychain`, `kSecAttrAccessControl` on macOS) or a macOS host, needed to settle C. Not fetchable here.
- libsodium source or headers for the exact `crypto_pwhash_*_MIN/INTERACTIVE/SENSITIVE` values of the linked version. Values were taken from known libsodium constants. The package is unpinned (TARGET.md).

**Ambiguities / uncertainties**:
- A's "production minimum" is not defined by the spec or the docs. I read it as "at least the write preset that production would use" (SENSITIVE), or at minimum MODERATE. Under any reasonable reading, libsodium's absolute MIN (1 pass, 8 KiB) fails it.
- macOS legacy item: if an earlier release on macOS stored the passphrase with the `keyring` crate (file-based login keychain, same service and account, no ACL), the macOS shell never purges it at startup (the purge is non-macOS only). `keychain::read`, which does not pin the data-protection keychain, could then return it without presence. I found no evidence in-tree (no git history) that such a release existed, so this is not filed. Worth a question to the maintainers.
- The existing B issue says the boot path seals unvetted on a fresh datadir. Off regtest this is unreachable (see B, step 1). The validator should narrow that claim.
