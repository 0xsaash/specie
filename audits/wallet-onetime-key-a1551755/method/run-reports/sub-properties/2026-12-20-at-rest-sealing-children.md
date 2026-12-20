# Sub-property Audit Run: at-rest sealing children (A–D)

**Batch**: security-properties.md, the children of "Secret key material never exists in cleartext at rest": "Passphrase-based at-rest encryption is adequate" (A, with its two grandchildren argued inside it), "All secret-bearing files are sealed" (B), "No cleartext secrets in temporary, swap or crash artifacts" (C), "Test and demo switches are unreachable in production" (D).

```
Items audited:
- A (Passphrase-based at-rest encryption is adequate): argument closes for the seal itself (Argon2id SENSITIVE, random 16-byte salt and 24-byte nonce per seal, XChaCha20-Poly1305 with the whole header as AAD and the role byte inside the ciphertext). It fails at both grandchildren: there is no decode floor (already filed in test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf) and the daemon passphrase policy only warns (already filed in daemon-passphrase-policy-weaker-than-ui). No new issue.
- B (All secret-bearing files are sealed): argument closes for walletd. The only files holding secret key material are seed.enc (at_rest) and keys/tree* (wallet_seal plus MAC). Every other write site holds public or authenticated data, and no plaintext or legacy secret format has a load path. The one exception is the testnet tree cache (D, already filed).
- C (No cleartext secrets in temporary, swap or crash artifacts): temporaries and partial writes close (atomic_write only ever sees sealed bytes; the /tmp scratch KeyManager holds no secret). Swap, freed buffers and crash dumps do not close. Filed tree-secrets-in-unlocked-unwiped-memory-reach-swap-and-dumps (Info).
- D (Test and demo switches are unreachable in production): does not close. FAST_KDF and TREE_CACHE are stripped only on mainnet (already filed). The demo seed is reachable on mainnet through --i-know-this-is-insecure. Filed demo-seed-escape-hatch-reachable-on-mainnet (Info).
Items deferred:
Items skipped:
```

**Items audited** (coordinator form):
- A (Passphrase-based at-rest encryption is adequate): see above. Grandchildren "At-rest KDF parameters have an enforced floor" and "Passphrase policy is enforced uniformly" were argued inside A and both fail (existing issues). They are not separately ticked.
- B (All secret-bearing files are sealed): argument closes, with the D-exception noted.
- C (No cleartext secrets in temporary, swap or crash artifacts): gap filed `tree-secrets-in-unlocked-unwiped-memory-reach-swap-and-dumps`.
- D (Test and demo switches are unreachable in production): gaps: existing `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf`, new `demo-seed-escape-hatch-reachable-on-mainnet`.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `At-rest header and role are authenticated`: magic, version, KDF cost, salt and nonce are AAD, and the role tag (S/M/H/R) is inside the ciphertext. Closes.
- Inside A: `Salt and nonce are fresh per seal`: randombytes_buf for both on every at_rest_seal. Every re-seal (createwallet, restore, receiver, disaster) goes through at_rest_seal, never a stored salt. Closes.
- Inside A: `Re-seal never inherits stored KDF cost`: write cost comes only from write_kdf_cost(), never from the blob being replaced. Closes. The flip side is that no path re-seals an existing weak blob, because there is no passphrase-change RPC.
- Inside C: `Atomic-write temporaries and partial writes hold only sealed bytes`: closes.
- Inside C: `Secret memory is locked and excluded from dumps`: fails (filed).
- Inside D: `Demo seed refused on every value-bearing network without override`: fails on mainnet with the flag (filed).
- Inside D: `Env switches stripped before first use`: unsetenv at main.cpp:294-302 runs before any XmssTree or at_rest_seal call and before any thread starts. No production setenv exists. Closes for mainnet only.

**Context loaded**:
- Code: `wallet/core/src/{at_rest,atomic_file,xmss_tree,wallet_mac,key_manager,key_manager_store,binding_store,recovery_journal,highwater,vault}.cpp`, `wallet/core/include/specie/wallet/{at_rest,secure_wipe}.h`, `wallet/walletd/src/{main,wallet_unlock,wallet_rpc_setup,wallet_recovery_markers,handoff_stage,wallet_signer_setup,seed_boot_policy.hpp}`, grep-level reading of `wallet_restore`, `wallet_disaster_restore`, `wallet_rpc_transfer`, `wallet_rpc_vault`, `installation_record`; `node/src/ledger/wallet_abi_shim.cpp` (XMSS state save/load/free), `node/consensus/xmss_w24.hpp` (`Bds::save`); `wallet/walletd/CMakeLists.txt`, `wallet/core/CMakeLists.txt` (test env), `wallet/scripts/payment_status_verify.sh`; tests `walletd_behavioral_harness.cpp`, `walletd_seed_boot_test.cpp`.
- Spec: `#ws-secrets-encrypted-at-rest`, `#ws-signer-state-sensitivity`, `#ff-journal-tree-seal`, `#ff-vault-plaintext-sealed`, `#at-rest-header-kdf-params-in-blob-comment`, `#rm-walletd-seed-encrypted-demo-seed`, `#walletd-help-passphrase-seed-args`, `#seed-boot-policy-demo-seed-loopback-comment`.
- Failure modes and code-locations: the at-rest, KDF, tree-cache, demo-seed and atomic-write entries (code-locations lines ~180-198, 285-288, 356-385, 466-493, 685-706, 1066).
- Prior work consulted: run log `2026-12-20-1359.md` (parent B) and the three related plausible issues. All claims below were re-read from code.

## Argument summary

### A: Passphrase-based at-rest encryption is adequate
Claim (strongest reading): every seal of seed.enc derives its key with a memory-hard KDF at production cost, from a fresh salt. It encrypts with a fresh nonce under an AEAD whose tag covers the header (including the cost parameters) and the role. Decoders refuse blobs below the production cost. The daemon refuses passphrases below policy on every sealing path. Adversary: a holder of a copy or backup of seed.enc, or someone who can substitute it.

1. **KDF and cost.** `at_rest_seal` (at_rest.cpp:71-114) calls `crypto_pwhash(..., ALG_ARGON2ID13)` with `write_kdf_cost`, which gives SENSITIVE (ops 4, 1 GiB) unless `SPECIE_AT_REST_FAST_KDF` is set (D). Holds.
2. **Salt and nonce.** A fresh `randombytes_buf` 16-byte salt and 24-byte nonce for every call. All five production sealing sites (`main.cpp:403`, which is regtest-only in practice (see below), `wallet_rpc_setup.cpp:157, 200`, `wallet_restore.cpp:287, 308`, `wallet_disaster_restore.cpp:91`) go through `at_rest_write` → `at_rest_seal`. No caller supplies a salt or nonce. Since each seal also has a unique key (fresh salt), nonce reuse under one key cannot happen. Holds.
3. **Header and role authentication.** The AAD is `blob[0..HDR)` = magic, VER, ops, mem, salt, nonce. Encrypt uses `blob.data(), blob.size()` before the ciphertext is appended; decrypt uses `blob.data(), HDR`. The role tag `S`/`M`/`H`/`R` is the first plaintext byte, so it is AEAD-protected. A cost downgrade by substitution needs re-encryption under the user's passphrase. An attacker-sealed blob under another passphrase just fails to open. Holds.
4. **Decode floor (grandchild).** at_rest.cpp:135-138 accepts `ops ∈ [OPSLIMIT_MIN=1, SENSITIVE]` and `mem ∈ [MEMLIMIT_MIN=8 KiB, 1 GiB]`. There is no production floor. Substitution is not exploitable without the passphrase (step 3), but a legitimately weak blob (FAST_KDF on testnet or regtest, or an older preset) stays accepted forever. No re-seal or passphrase-change RPC exists (`walletpassphrasechange` is named in redaction sets but not registered). **Gap. Already filed** in `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf`.
5. **Passphrase policy (grandchild).** `vet_new_passphrase` (wallet_rpc_setup.cpp:29-38) refuses empty and warns under 8. It runs in `createwallet` (line 140) and in `importmnemonic` before dispatch (line 264), so it covers restore, receiver and recovery preparation. **New detail:** the boot seal at `main.cpp:379-405` (no vetting) is unreachable off regtest. `--passphrase` is refused off regtest (main.cpp:224), `--seed-hex` likewise, so the only seed that path could seal off regtest is the demo seed, and line 381 refuses that. A `--passphrase-file` with no seed.enc on testnet or mainnet therefore exits. The existing issue `daemon-passphrase-policy-weaker-than-ui` stands on its first two paths. Its third (boot seal) is regtest-only. **Gap. Already filed.**
6. **Other passphrase-derived values.** No `crypto_pwhash_str`, cached passphrase hash or alternative verifier exists. Every re-authentication (`exportmnemonic`, `vaultsetlocation`, `retirehandoff`/`activatehandoff` via `wallet_rpc_transfer.cpp:19`, disaster `check_directory`) runs a full `at_rest_read`. Holds.

Composition: A's seal is sound. A as stated fails on its two grandchildren, both already filed.

### B: All secret-bearing files are sealed
Claim: every file that contains or derives secret key material (seed, mnemonic, address seeds, sk_seed/kp, WOTS keys) is AEAD-sealed under an adequate key, and no loader accepts a plaintext or legacy form of such a file.

1. **Inventory.** I enumerated every `atomic_write`, `at_rest_write`, `std::ofstream`/`open` site in `wallet/core/src` and `wallet/walletd/src` (about 30 sites).
   - Secret-bearing: `seed.enc` (at_rest) and `keys/tree*` (BDS state including sk_seed, sealed by `persist_tree_state` with `wallet_seal` under the SPCTREEK key, AAD = magic‖tree_fp‖change‖index, plus an outer seed-keyed MAC).
   - Sealed although not secret-bearing: `bindings.dat` (signing journal, `wallet_seal` with MAGIC‖fp as AAD), the handoff stage and recovery stage (`SPCHNDST`/`SPCHNDRS`, `wallet_seal` with the scope header as AAD), the vault (`SPCVAUL2`, XChaCha under sha256(vault_key)).
   - Public data under MAC: keychain (key_fp, indices, roots), highwater, markers, installation records, recovery-journal head, range and location records.
   - Public data without MAC: watchonly.dat (public roots), `keys/seed.fp` (one-way fingerprint), `device.id`, cookies, history/used/invoices, pending `.wire` files. Signatures are not secret key material; they are filed elsewhere as `signed-wires-persisted-cleartext-before-broadcast`.
   - Key material in transit: the handoff package exported over RPC is the sealed stage. The receiver re-derives trees from its own sealed `H` phrase, and no tree state crosses the wire (`encode_snapshot` holds roots, floors, journal and wires only).
2. **Seal key adequacy.** The `wallet_seal` key is sha256("SPCTREEK"‖address_seed(0,0,0)), a 256-bit key derived from a secret. It is adequate as long as seed.enc is (the seed is only obtainable from seed.enc).
3. **Plaintext or legacy refusal.** `read_tree` requires MAC, then magic and fingerprint, then AEAD open, with explicit text for "pre-encryption cleartext cursor". Only ENOENT is treated as first use. `BindOnceSigner::load` requires MAC, magic, fp and AEAD. `seed_from_blob` only consumes AEAD-opened bytes. No unsealed seed or mnemonic file is ever read (no `seed.hex`/mnemonic file loader exists; `--seed-hex` is argv-only and regtest-only). Legacy `SPCINST1` installation records and the `SPCVAULF` unscoped vault are legacy formats, but neither carries secrets, and the unscoped vault is not opened by `Vault::open`. Holds.
4. **Exception.** `XmssTree::XmssTree` with `SPECIE_TEST_TREE_CACHE` writes `save()` (sk_seed) in cleartext and loads cleartext state by file name. This is reachable on testnet and regtest. Counted under D (already filed).
5. **/tmp scratch KeyManager** (`write_marker_under_seed`, wallet_recovery_markers.cpp:178-205): `KeyManager::open(..., create_if_missing=true)` writes only `keychain` (fingerprint, indices, empty roots, MAC). It does not build or persist trees. No secret is written. Holds.

Composition: B closes for the production configuration on mainnet. On testnet and regtest it fails only via the D switch.

### C: No cleartext secrets in temporary, swap or crash artifacts
1. **Atomic-write temporaries.** `atomic_write` (atomic_file.cpp:67-106) writes `<target>.tmp.<pid>.<seq>` in the target's own directory (the datadir, 0700 via umask 077 and explicit chmod), with `O_CREAT|O_EXCL|O_NOFOLLOW` and mode 0600. It unlinks the temp on any exception. All secret-bearing callers pass already-sealed bytes (step B1), so a crash between write and rename leaves only ciphertext. Holds.
2. **Partial writes.** Same argument: partial temp contents are a prefix of ciphertext. `RecoveryJournal::commit` writes `.next` with sealed bindings. Holds.
3. **Freed buffers and swap.** The decrypt direction wipes carefully: `wallet_open` (ScopeWipe), `read_tree`, `wallet_unlock`, `prepare_receiver`, restore, disaster, transfer and vaultsetlocation all wipe the opened plaintext. The encrypt direction does not. `XmssTree::save()` results (sk_seed) are dropped unwiped in `load_tree`, `apply_leaf_fence` and `sign_at` (every signature), and in the shim's `specie_xmss_state_save`/`_load` copies. Live `Bds` handles (sk_seed, kp) for every touched address sit in unlocked heap for the whole unlocked session. Only the 64-byte master seed is `sodium_mlock`ed. The spec requires locked memory for address_seed and serialized state (`#ws-secrets-encrypted-at-rest`, `#ws-signer-state-sensitivity`). **Gap. Filed** (`tree-secrets-in-unlocked-unwiped-memory-reach-swap-and-dumps`, Info).
4. **Crash dumps.** walletd sets `RLIMIT_CORE` to 0 at the top of main (main.cpp:82-87), before any secret enters the process. That covers file-mode `core_pattern` and systemd-coredump, which honors `%c`. It does not cover pipe-mode handlers that ignore the limit: the kernel does not enforce RLIMIT_CORE for pipes. walletd does not set `PR_SET_DUMPABLE` or `MADV_DONTDUMP`. `specie-wallet-cli` and the Tauri shell apply no dump control. **Gap. Folded into the same issue.** Confirm on an apport or ABRT host as described in the issue.

### D: Test and demo switches are unreachable in production
1. **Compile-time status.** `SPECIE_AT_REST_FAST_KDF` (at_rest.cpp:29) and `SPECIE_TEST_TREE_CACHE` (xmss_tree.cpp:60, 83, 95) are runtime `getenv` reads compiled into release `walletcore`. CMake sets them only as CTest ENVIRONMENT properties (core/CMakeLists.txt, walletd/CMakeLists.txt). There are no other getenv-driven switches in production wallet code (only `HOME`). `set_crash_hook` is compiled in but has no production caller.
2. **Network gate.** main.cpp:294-302 unsets both only when `net == Mainnet`. This happens before the first `at_rest_seal`, `XmssTree` or thread, and nothing re-sets them. Testnet and regtest honor both. **Gap. Already filed** (`test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf`). The wallet's own demo-seed policy treats testnet as real.
3. **Other binaries.** `specie-wallet-cli` links `specie_walletd`, but it never calls `at_rest_*` or `XmssTree`. The Tauri shell does not spawn walletd. `binding_tree_test` (node/test) is test-only. Holds.
4. **Demo seed.** `fill_demo_seed` runs before option parsing. `demo_seed_boot_forbidden` and `unlock_seed_wallet` refuse it on non-regtest unless `--i-know-this-is-insecure`, and that override applies on mainnet too. Since `--seed-hex` is regtest-only, the mainnet legacy branch (main.cpp:424-472) can only run on the demo seed. The tests assert the mainnet override on purpose. **Gap. Filed** (`demo-seed-escape-hatch-reachable-on-mainnet`, Info). It is an intentional escape hatch, but it contradicts this sub-property and is inconsistent with the env switches having no override.
5. Other demo-seed entry routes are closed: `importmnemonic` cannot yield `0x42‖0^63` (PBKDF2 output), and `S`-tagged blobs go through `unlock_seed_wallet`'s check.

## Issues filed
- `issues/plausible/tree-secrets-in-unlocked-unwiped-memory-reach-swap-and-dumps.md` (Info)
- `issues/plausible/demo-seed-escape-hatch-reachable-on-mainnet.md` (Info)

Existing issues referenced, not duplicated: `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf` (A floor, D testnet), `daemon-passphrase-policy-weaker-than-ui` (A policy; new fact that its boot-seal path is regtest-only), `signed-wires-persisted-cleartext-before-broadcast` (cleartext `.wire` files, not secret key material).

## Unanchored findings
None.

## Out-of-scope observations
- `at_rest_open` returns nullopt when `crypto_pwhash` fails from lack of memory (1 GiB SENSITIVE), and callers count that as a passphrase miss and trigger the cooldown. This affects availability on low-memory hosts, not confidentiality.
- The at-rest passphrase is used as raw bytes with no Unicode normalization. A UI and a CLI that encode one visible passphrase differently would lock the user out. This affects availability.
- `write_marker_under_seed` creates its scratch directory under the system temp directory with a semi-predictable name and ignores the `create_directories` error. If another user pre-creates the directory, walletd writes a MAC'd, secret-free keychain into an attacker-owned directory. That has no confidentiality impact, and the integrity side (marker written elsewhere) is unaffected.
- `wallet_mac_key()` returns the MAC key as a plain `std::array` (not Zeroizing). It has no production caller (`highwater_mac_key` is unused).

## Items to add to enumeration lists
- **To `security-properties.md`**: under C, split "Secret memory is locked and excluded from dumps in every process that holds secrets (walletd, CLI, desktop shell)" from "Atomic-write temporaries and partial writes hold only sealed bytes". They rest on different mechanisms. Under D, add "The demo-seed escape hatch is unavailable on mainnet".
- **To `failure-modes.md`**: "Encrypt-direction plaintext (serialized signer state passed to a seal function) is not wiped, though the decrypt direction is"; "Core-dump suppression relies on RLIMIT_CORE, which the kernel ignores for pipe-mode core handlers"; "An insecure-override flag defeats a network gate that other test switches enforce unconditionally".
- **To `code-locations.md`**: `node/consensus/xmss_w24.hpp` `Bds::save()` (lines ~396-430; serializes sk_seed and kp first); `node/src/ledger/wallet_abi_shim.cpp` `specie_xmss_state_save`/`specie_xmss_state_load` (unwiped intermediate copies); `wallet/walletd/src/wallet_rpc_transfer.cpp:19-25` (passphrase re-auth for handoff); `wallet/walletd/test/walletd_behavioral_harness.cpp:327-336` (asserts the mainnet demo-seed override).
- **To `spec-statements.md`**: none new. `#ws-secrets-encrypted-at-rest` and `#ws-signer-state-sensitivity` are already present and carry this run's C argument.

## Missing from targets
- libsodium source (system package, unpinned). It would be needed to confirm `crypto_pwhash_*_SENSITIVE`/`_MIN` values for the linked version and `sodium_munlock`'s zeroing.
- Linux kernel `fs/coredump.c` and the apport, ABRT and systemd-coredump sources. They would settle the pipe-mode RLIMIT_CORE behavior relied on in C; my statement rests on memory of those sources.

## Ambiguities / uncertainties
- Whether testnet "holds real value" decides the severity of the existing D/A issue. The code's demo-seed policy says yes.
- The demo-seed mainnet override is deliberate and tested. I filed it at Info because the sub-property's wording is absolute. The validator may reasonably mark it a design decision.
- The C issue's exposure assumes a disk, swap or dump image reaches the adversary. That is outside the live threat model but inside "stale backup or snapshot". It is rated Info for that reason.
