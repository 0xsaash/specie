# Sub-property Audit Run: proof coverage, design assumptions, code contracts, file authentication binding

**Batch**: `security-properties.md` lines 224-226 (children of "Formal and bounded models match the shipped code") and line 228 (child of "Integrity and provenance of on-disk signing state")

**Items audited**:
- A (Machine-checked proofs cover the code the wallet runs): the argument closes for Verus, because the gap is explicit: the suites cover Rust only (`specie-security.tex:615-636`), and C++ is tied to the Rust by shared KATs. It does not close for CBMC: the harness `#include`s the shipped header, but its SHA-256 pin is stale, so the recorded result is for a superseded `signing_domain.hpp`. Filed `cbmc-signing-domain-proof-pinned-to-superseded-header` (Info).
- B (Design assumptions hold or degrade safely in scope): A2, A3 and the human attestation are enforced (F_FULLFSYNC/fsync plus directory sync; compile-time band constants matching the paper; `/dev/tty` foreground console). A1 and A4 are not enforced and degrade only partly. Every gap maps to an existing issue; no new issue.
- C (Code-level contracts agree with the specification): checked six contracts. Four agree with spec and code: persist-before-release in `specie_xmss_sign`/`sign_at`, `skip_to` forward-only, highwater tamper-not-absent, at-rest header-as-AD. Three diverge: `specie_sig_sign` "safe for one spend", `highwater.h` "chain floor and freshness gate cover rollback", and the `bip39.h` NFKD-identity claim. The first two are covered by existing issues and the third is benign (no BIP39 passphrase caller). No new issue.
- D (File authentication binds type, scope and role): 13 of 14 MAC/AEAD readers bind kind (magic), seed fingerprint, account (key), network (where the record is network-specific) and address (tree AAD). The exception is `local_restore_state::check_record`, which accepts any MAC-valid blob. Cached signed wires are self-authenticating (txid = filename, signatures verify). Filed `restore-local-state-check-accepts-any-mac-valid-record-regardless-of-type` (Info).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Formal results cited for shipped C++ are current (pins match the shipped source) and gated`: gap (CBMC pin stale, no CI lane). Filed.
- Inside A: `Where only a non-shipped implementation is verified, the shipped implementation is tied to it by vectors covering the verified property's whole domain`: partial. The wallet KATs pin derivation and addresses at small indices only (existing issue `wallet-kats-never-exercise-seed-limb-reduction`). The bech32m strict-decoding properties proved for Rust are not vector-tested on the C++ `address.cpp`; they hold by reading (below).
- Inside B: `A1 conformance is enforced within the shipped library (no non-conforming signer entry point)`: not enforced (`specie_sig_sign`, in-memory BindOnceSigner). Existing issue.
- Inside B: `A4 violation (rollback) is detected or bounded within scope`: partial. The keyed high-water plus `max(cursor, hw, bound+1)` covers tree-file rollback only. Whole-datadir rollback with the default vault is undetected. Existing issues.
- Inside D: `Single-key MAC kinds are separated by an enforced type binding, not by reader convention`: does not hold structurally. Existing handoff issue plus the new restore issue.
- Inside D: `MAC tags under record keys are never published`: does not hold (`replica_prefix`, `installation_record_path`). Included in the new issue.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; `security-properties.md` (property, scope, adversary and the subtree at lines 222-233).
- spec-statements: `#vv-wallet-kdf-*`, `#vv-xmss-wots-checksum-codec`, `#cbmc-signing-domain`, `#bx-assumption-a1-a2`, `#bx-assumption-a3-fixed-params`, `#bx-assumption-a4-no-rollback`, `#ws-sig-sign-stateless-forbidden`, `#ws-signer-abi-contract-table`, `#abi-*`, `#bip39-*`, `#at-rest-*`, `#wc-never-sign-leaf-twice`, `#wc-startup-next-leaf`, `#signing-domain-header-comment`.
- Code: `formal/cbmc/{README.md,verify.sh,cbmc_signing_domain.cpp}`, `formal/verus/{README.md,wallet_kdf/README.md,xmss_wots/README.md}` and their `verify.sh` pins, `docs/papers/specie-security.tex:600-636`, `docs/papers/specie-banded-xmss.tex:205-232, 755-775`, `node/consensus/signing_domain.hpp`, `node/consensus/wots_wallet.hpp:80-130`, `prover/validity/src/wallet_kdf.rs:144-165`, `wallet/core/src/address.cpp`, `wallet/walletd/src/node_tx.cpp`, `node/src/ledger/wallet_abi_shim.cpp:222-320`, `wallet/core/src/xmss_tree.cpp:174-198`, `wallet/core/include/specie/wallet/{bip39.h,highwater.h,wallet_mac.h,leaf_cursor.h,consts.h}`, `wallet/core/src/{bip39.cpp:160-200,highwater.cpp,wallet_mac.cpp,key_manager_store.cpp,binding_store.cpp (load/persist/seed_matches),recovery_journal.cpp:1-140,vault.cpp:255-400,atomic_file.cpp (sync)}`, `wallet/walletd/src/{wallet_state_files.cpp,wallet_commitment_store.cpp,wallet_payments.cpp:30-75,wallet_recovery_markers.cpp:100-230,installation_storage.cpp:20-150,installation_record.cpp,installation.cpp:201-241,handoff_retirement.cpp,handoff_stage.cpp,wallet_vault_store.cpp:60-105,wallet_replay.cpp,wallet_restore.cpp:35-200,wallet_recovery_console.cpp:20-60,main.cpp:285-356}`.
- failure-modes: formal-model fidelity and file-authentication sections, as reflected in the existing issue set.

**Argument summary**:

*A. Machine-checked proofs cover the code the wallet runs.*
1. Wallet C++ derivation, encoding and signing domain run through `node/consensus/wots_wallet.hpp` (`derive_address_seed`, `expand_seed_xmss`), `xmss_w24.hpp`/`wots.hpp` (digest digits, wire codec), `wallet/core/src/address.cpp` (bech32m), and `signing_domain.hpp` via `node_tx.cpp` (`fork_id_at`, `Txid` → `domain_limbs`).
2. Verus `wallet_kdf` and `xmss_wots` are "verified model (NOT byte-exact bound)" of the Rust files in `prover/validity/src`. Their pins match a1551755 (recomputed: wallet_kdf.rs `60f7dae9…`, digest_w24 `242c05d3…`, etc.). They prove nothing about the C++. The project says so: `specie-security.tex:634-636` ("This suite covers Rust code and models only"). The C++↔Rust link is vectors: `conformance/wallet_kats.json` (consumed by `node/test/util/wallet_kat_conformance_test.cpp`, a ctest that also compiles `wallet/core/src/address.cpp`) and `xmss_signature_kats.json`. The gap is explicit, so the claim holds in its "or the gap is explicit" form. One README line (`xmss_wots/README.md:11`, "Rust signature codec used by wallet") is inaccurate; it is noted in the filed issue.
3. C++ structure matches the Rust model's guarded properties by reading. The `derive_address_seed` guards (`account < p`, `index < p`, `change ≤ 1`, always-on `SPECIE_ENSURE`) and path word `{DOM_DRV, account, change, index, 0…}` are identical to `wallet_kdf.rs:144-165`. So the Verus HD-path injectivity lemma describes the C++ map too, by inspection. `address.cpp` decode is strict: lowercase-only, exact 77 quintets, zero trailing pad (`convertbits` pad=false rejects `bits >= from` or non-zero leftover), and canonical limbs. That matches the Verus-proved properties 4-5. No vector for corrupted or non-canonical addresses runs against the C++ (sub-leaf above). Not filed: by reading it is correct.
4. CBMC `cbmc_signing_domain.cpp` includes the real header, so it targets shipped C++. Its `verify.sh` pins `signing_domain.hpp` at `7496782a…`, but the shipped file hashes to `8eba4b65…` (and `ledger.hpp` has also drifted). The script would stop at the pin step, the README's 9/9 refers to old source, and nothing in `ci/` runs it. Filed (Info). The properties it asserts still hold for the current header by inspection: the limbs are a plain 16-bit split, and `fork_id_at_in` is a forward scan over a static_assert-well-formed schedule.

*B. Design assumptions hold or degrade safely in scope.* (Paper §2.2 A1-A4, plus human attestation.)
- A1 Conformance. The shipped library still exports `specie_sig_sign` (stateless leaf 0), and an empty-path BindOnceSigner silently runs in memory. Production has no caller, but the assumption is only partly enforced within the wallet's own artefact. Existing: `signer-library-exposes-stateless-leaf0-and-in-memory-modes`, `signer-abi-weak-verify-and-incompatible-rust-duplicates`. Other software holding the seed cannot be controlled; the second-device and sole-device gates are the in-scope mitigation, ticked elsewhere.
- A2 Honest durability. `atomic_file.cpp:37-44` uses `F_FULLFSYNC` on macOS and `fsync` elsewhere, with an `O_EXCL|O_NOFOLLOW` temp file, rename and directory sync. It holds on local filesystems. Network and FUSE filesystems are unchecked (existing `datadir-exclusion-and-durability-unchecked-on-network-filesystems`), and so is the reopen after an unsynced rename (existing `ordinary-signer-reopen-trusts-unsynced-rename`).
- A3 Fixed parameters. `leaf_cursor.h:27-38` makes H=16, `DISASTER_LEAF_BEGIN = 2^16-16384` and `SWEEP_LEAF_BEGIN = DISASTER-1024` compile-time constants, equal to the paper's `B_eol=[48128,49151]`, `B_rec=[49152,65535]` (`specie-banded-xmss.tex:760-765`) and the wallet spec's "[0, 48 128)". No option or file overrides them. Holds. Unguarded: the paper's rule that a band-size change needs a new derivation domain tag has no static_assert tying the constants to the tag. Fragility only; noted for the lists.
- A4 No cloning or rollback. The paper excludes it, but the audit property puts rollback in scope, so "degrades safely" is the bar. What exists: tree-file rollback is covered by the keyed high-water and `max(cursor, hw, bound+1)` (`#wc-startup-next-leaf`), and an external vault replica gives a floor on restore. Whole-datadir rollback with the default in-datadir vault is undetected, and the vault folder selection rolls back with the datadir. Existing: `in-place-datadir-rollback-undetected-with-default-vault`, `vault-folder-selection-rolls-back-with-datadir`, `tla-model-overstates-monotonicity-and-band3-crash-coverage`. Not re-filed.
- Human attestation. `RecoveryConsole` opens `/dev/tty`, requires foreground process group and ICANON (`wallet_recovery_console.cpp:26-53`), and the decision `FIRST`/`REPEAT` is read only there, never over RPC. Holds as an enforced human step. Its truth is unverifiable by design, which the paper states.

*C. Code-level contracts agree with the specification.*
- `specie_xmss_sign` "persist state_save BEFORE releasing": matches the spec ABI table and the code. `XmssTree::sign_at` signs, calls `persist(save())`, then verifies and returns (`xmss_tree.cpp:188-197`); the bind-once record is committed earlier by BindOnceSigner (ticked sibling). Agrees.
- `specie_xmss_skip_to` "forward only": the shim refuses `leaf <= cursor` and `leaf >= 2^H` (`wallet_abi_shim.cpp:257-268`), as the spec says. Agrees.
- `specie_sig_sign` "safe for one spend per address" vs spec "MUST NOT call ... to authorize any spend": diverges. Existing issue `signer-library-exposes-stateless-leaf0-and-in-memory-modes` quotes the comment. Not re-filed.
- `bip39.h` "Only ASCII ... so NFKD is the identity" vs `bip39.cpp` "NFKD-normalizes the phrase and passphrase" (utf8proc, `bip39.cpp:164-188`): the header is wrong about the passphrase. No production caller passes a BIP39 passphrase (all five `bip39_to_seed` calls use the default ""), so there is no effect. Not filed; listed below. Whitespace canonicalization is covered by `sealed-phrase-not-canonicalized-on-unlock-and-export`.
- `highwater.h` "the chain floor and the freshness gate cover [whole-file rollback]": overstates. The chain floor sees only leaves whose signatures reached the chain or mempool, so withheld or unbroadcast signatures after the snapshot are invisible. Same root cause as the A4 rollback issues. Not re-filed.
- `at_rest.h` "header authenticated as AD, so KDF downgrade is detected": true for an attacker without the passphrase. `#at-rest-open-nullopt-comment` folds "tampered" into the same `nullopt` as "missing". That is the sibling "authentication failure treated as absence" property, not this item (see Notes).
- `wallet/core/README` "a corrupt high-water file is treated as tampering": `highwater_load` throws on any present file that fails MAC or parse (`highwater.cpp:115-135`). Agrees.

*D. File authentication binds type, scope and role.*
Key structure: one MAC key `sha256("SPCHWMAC" || seed(account,0,0))` and one AEAD key `sha256("SPCTREEK" || ...)` for all per-account records. Installation records use the account-0 key. The vault uses a separate key from the BIP39 seed's second half and a BLAKE2b scope tag over (magic, nonce, fingerprint, network, account) as AD. Per-reader check of what is bound:
- highwater: magic `SPCHWTR1` + MAC; no network byte, which is correct because owners are network-independent and leaf state must span networks.
- tree files: MAC, `SPCTREEF`, tree fingerprint, and AEAD AAD = magic‖fp‖change‖index, so a tree from another address fails to open. The account is bound by the key.
- keychain: magic before MAC, key fingerprint, account field.
- bindings.dat: magic, store fingerprint, and AEAD AD = header.
- recovery journal head: `SPCRECHD`, destination owner and filename id, inside the MAC.
- markers: magic, plus the network byte for the restore/vsync/vfresh/fence/fresh markers. BKUP and CRTD have no network byte; the CRTD case is the existing `unscoped-creation-sentinel-…`.
- ranges.dat: magic, network byte and `LOCAL_MAGIC` inner.
- used/invoice sets: magic, count and no duplicates.
- installation record and ticket: magic, size, and the network byte for the ticket.
- handoff stage: MAGIC or RECOVERY_MAGIC is part of the AD, so the role is authenticated and the receiver opens it in the role the source sealed.
- handoff authority and request: exact expected body.
- vault: scope tag plus AEAD AD; the writer is checked by callers (gap in existing `own-vault-replica-writer-identity-not-checked-on-load`).
- cached signed wires (`pending/*.wire`): no MAC. `replay_payments` accepts a wire only if `check_replay_wire` recomputes a txid equal to the filename, and otherwise reports "domain-not-applicable" or "signature-verification-failed". Wires in a handoff package travel inside the sealed stage. A wire cannot be substituted for another txid, and replaying a wire signs nothing. The cleartext storage of wires is the existing `signed-wires-persisted-cleartext-before-broadcast`, and retired-source replay is the existing `retired-source-still-rebroadcasts-cached-signed-wires`.
- **Gap**: `wallet_restore.cpp:local_restore_state::check_record` sets `verified` on MAC success alone, with no magic or network check. That flag drives `resume_device` (skips `SECOND_DEVICE_UNCONFIRMED` and the restore-pending marker). MAC tags under the same key are published as filenames in the backup folder (`replica_prefix`: `MAC("SPCVFILE"||net)`). Filed Info; it shares its root cause with `handoff-activation-authority-shares-generic-wallet-mac-key`.

**Issues filed**:
- `audits/wallet-onetime-key/issues/plausible/cbmc-signing-domain-proof-pinned-to-superseded-header.md` (Info)
- `audits/wallet-onetime-key/issues/plausible/restore-local-state-check-accepts-any-mac-valid-record-regardless-of-type.md` (Info)

**Unanchored findings**: none.

**Out-of-scope observations**:
- `formal/cbmc/verify.sh` also pins a superseded `node/consensus/ledger.hpp` (fee and emission maths). That is consensus, so out of scope here; the target repo's own a41fdb65 audit already records it.
- `at_rest` reads `opslimit`/`memlimit` from the blob and runs Argon2id before authenticating. A planted `seed.enc` with a huge memlimit could exhaust memory at unlock. That is availability, not leaf or custody, and planting requires write access to the private datadir.
- The default `--datadir` is `./specie-walletd-data` for every network. The authenticated ticket network byte (`read_ticket`) catches cross-network reuse, so there is no leaf effect.

**Items to add to enumeration lists**:
- **To `security-properties.md`** (under "Formal and bounded models match the shipped code"): `Formal results cited for shipped code are current and gated: source pins match the shipped files and some CI lane fails when they drift`.
- **To `security-properties.md`** (under "Integrity and provenance of on-disk signing state"): `Record MAC keys are per kind (or the kind is in the MAC input by construction), and tags under record keys are never published as identifiers`.
- **To `failure-modes.md`**: `A reader authenticates a record with the shared wallet MAC but does not check the record's kind or scope (magic/network), so any authentic record, including a published tag over a short constant, satisfies it`.
- **To `failure-modes.md`**: `A MAC tag under a record-authentication key is used as a filename or public selector, giving an oracle of valid (message, tag) pairs`.
- **To `failure-modes.md`**: `A design-parameter change (band sizes) is not mechanically tied to the derivation-version tag the design requires it to change`.
- **To `code-locations.md`**: `wallet/walletd/src/wallet_restore.cpp: local_restore_state / check_record` (MAC-only verification that drives `resume_device`); `wallet/walletd/src/wallet_vault_store.cpp: replica_prefix` (MAC tag published as a filename); `formal/cbmc/verify.sh` (SHA-256 pins); `wallet/core/src/address.cpp` (C++ bech32m strict decoder, not covered by Verus).
- **To `spec-statements.md`**: `docs/papers/specie-security.tex:634-636` ("This suite covers Rust code and models only; C++ consensus enforcement ... remain governed by the boundary obligations above"); `formal/verus/xmss_wots/README.md:11` ("Rust signature codec used by wallet"); `wallet/core/include/specie/wallet/highwater.h:7-9` ("does not stop rollback, which the chain floor and freshness gate handle").

**Missing from targets**: none. CBMC and Verus could not be run (no toolchains, per TARGET.md). The pin drift was recomputed with Python exactly as `verify.sh` computes it.

**Ambiguities / uncertainties**:
- For A, I read "or the gap is explicit" as satisfied by the project-level statement in `specie-security.tex`, despite the one misleading README line. A stricter reading would make the README line its own finding; I folded it into the CBMC issue.
- For B, I did not re-argue A4 in depth because the existing rollback issues cover it. If the coordinator wants an independent rollback argument, it should be a focused dispatch on "whole-datadir rollback with external vault configured".
- To confirm or rule out:
  - A: run `formal/cbmc/verify.sh` and confirm it stops at the pin.
  - D: the unit test described in the D issue's Reproduction section.
  - C (NFKD): `rg 'bip39_to_seed\([^)]*,'` over production code should stay empty.

**Notes** (related items not in this batch):
- Sibling "Authentication failure is treated as tampering, not absence": `at_rest_read` returns `nullopt` for missing, wrong passphrase and tamper alike (`#at-rest-open-nullopt-comment`). `load_outbound`, `load_vault_fresh` and `backup_pending` treat a MAC failure as absent. The restore-pending marker (`restore_pending_path`) is written unauthenticated (`'1'`). A future dispatch should check whether any of these makes the permissive choice.
- Sibling "Authority decisions use authenticated records only": `installed_device` in `restore_from_mnemonic` is pure presence (`has_state_file` of the ticket, `ranges.dat` or `keys/device_id`).
