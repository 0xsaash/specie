# Sub-property Audit Run: Key derivation children (seed fingerprints, KATs, mnemonic entropy, field reduction)

**Batch**: `security-properties.md#key-derivation-and-domain-separation`, children A–D (the parent is ticked and was not re-argued; each child was argued directly from code)

**Items audited**:
- A (Seed fingerprints are consistent and non-revealing): **the argument closes for the code.** The code has four fingerprint constructions, each compared only against itself. They agree on identity: each is a function of the 64-byte BIP39 seed, with walletd fixing account 0. All are preimage-resistant hashes over at least 128 bits of entropy. One documentation gap is filed as Info: `seed-fp-security-argument-describes-construction-code-does-not-compute`. The truncated vault-key "fingerprint" is already filed (`vaultstatus-fingerprint-discloses-vault-aead-key-prefix`) and was not refiled.
- B (Implementation matches pinned known-answer vectors): **the argument closes for "the shipped C++ reproduces the vectors"**, by reading. Address seed, owner, address, salts, nonce, vault key, leaf-0 and leaf-5 signatures, and the replay codec are each checked by a test that drives the shipped library (`specie_signer` / `walletd` real ABI / `walletcore` codec). **The argument does not close for "the vectors establish agreement"**: the only pinned BIP39 seed is `0x11`×64, so the lossy `fld` reduction is never exercised. Filed as Info: `wallet-kats-never-exercise-seed-limb-reduction`.
- C (Mnemonic entropy is sound): **the argument closes.** The only mnemonic generator reachable in production is `createwallet`, which calls `bip39_generate(128|256)`. That function runs `sodium_init` with a checked result, then `randombytes_buf` for exactly `bits/8` bytes, then BIP39 encoding verified by the Trezor vectors. Fail-closed on RNG failure rests on libsodium aborting inside `randombytes_buf`. libsodium is not in the tree (see Missing).
- D (Secret-to-field reduction is specified and uniform): **the argument closes for uniformity today.** All implementations compute `LE32 mod p`: two C++ helpers in `wots_wallet.hpp`, `vault.cpp`, `kdf_derive.cpp`, and Rust `F::new` = `to_monty`. The loss is 16.2 bits, matching the spec's "≈16 of 512". The same verification gap as B (no vector or model pins it) is covered by the one issue filed under B.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `A1 One code definition per fingerprint role, compared only within that role` — holds. The four roles are `SPCSEEDFP`, `SPCBINDFP`, `SPCTREEFP` and `SPCKEYFP`.
- Inside A: `A2 Fingerprints identify the same thing as the checks that rely on them (seed versus (seed, account))` — holds only because walletd fixes `account = 0` (`main.cpp:100`). `seed.fp` is account-independent, while the bindings fingerprint and the record MACs use `(seed, account)`. A walletd with a configurable account would make `seed.fp` "match" state that MAC verification calls foreign. That direction is fail-safe (state is preserved). Not filed.
- Inside A: `A3 Fingerprints are one-way and not prefixes of keys` — holds, except the already-filed vaultstatus prefix.
- Inside A: `A4 Documented fingerprint definitions match the code` — gap (filed, Info).
- Inside B: `B1 Each pinned field is checked against the shipped code path, not only a reference model` — holds (see the table in B).
- Inside B: `B2 The vectors exercise every implementation-variant branch of the derivation (non-canonical seed limbs, non-zero account)` — gap for seed limbs (filed). Account is always 0 in the vectors, which is acceptable while walletd fixes account 0, but recovery probes other accounts (noted).
- Inside B: `B3 Replay-blob vector pins field semantics, not just codec symmetry` — partial. The KAT is a deserialize→serialize round-trip, and the v1 offsets are pinned separately by `replay_codec_test.cpp:52-58`. Not filed.
- Inside C: `C1 CSPRNG source`, `C2 exact requested strength, no truncation`, `C3 fails closed`, `C4 no other generation path reachable in production` — all hold. C3 relies on dependency behaviour.
- Inside D: `D1 Specified loss is correct and bounded`, `D2 All implementations compute the same reduction`, `D3 The reduction is pinned by vectors or a model` — D1 and D2 hold; D3 is a gap (same issue as B).

**Context loaded**:
- Process docs.
- Property paragraph and the key-derivation subtree of `security-properties.md`.
- `context/specie/TARGET.md`.
- Spec statements `#ws-def-fieldser`, `#ws-path-axis-domains`, `#ws-def-addrseed`, `#ws-def-keyexpand`, `#ws-domain-tag-usage-rule`, `#ws-kat-must-reproduce`, `#ws-kdf-chapter-byte-exact`, `#ff-seed-fp`, `#sp-vault-key-seed-fp-pairings`, `#sp-sk-seed-independence`, `#wots-wallet-frozen-derivation-comment`, `#bip39-header-nfkd-comment`, and the spec text for Table `tab:kat` and Def. `vaultkey` (`specie-wallet-spec.tex:278-316,512-522`).
- Failure modes `failure-modes.md:250,354,355,453,454` (plus 179 and 403 as RNG analogues).
- Code-locations entries for `wots_wallet.hpp`, `vault.cpp`, `kdf_derive.cpp`, `binding_store.cpp`, `key_manager_store.cpp`, `bip39.cpp`, `salt_source.cpp`, `wallet_state_files.cpp`, `wallet_unlock.cpp`, `wallet_restore.cpp`.
- Prior runs `2026-12-20-1359`, `-key-derivation-bip39-path-expansion-storage-keys` and `-restore-seed-detect-and-chain-floor-freshness-reorg`, used as research. I re-read the code myself.

Code read directly:
- `node/consensus/wots_wallet.hpp:1-200`; `node/src/ledger/wallet_abi_shim.cpp:100-126`.
- `wallet/core/src/vault.cpp:215-255`; `wallet/core/src/kdf_derive.cpp` (whole file); `wallet/core/src/binding_store.cpp:10-110`; `wallet/core/src/key_manager_store.cpp:15-50,150-175`; `wallet/core/src/bip39.cpp:37-110,200-218`; `wallet/core/src/xmss_tree.cpp:15-35`; `wallet/core/src/recovery.cpp:40-55`.
- `wallet/walletd/src/wallet_restore.cpp:1-200`; `wallet_state_files.cpp:135-155`; `wallet_unlock.cpp:115-145`; `wallet_rpc.hpp:80-95`; `wallet_rpc_setup.cpp:125-165`; `installation_storage.cpp:40-125`; `installation_recovery.cpp:20-75`; `main.cpp` account and demo-seed lines.
- `prover/validity/src/wallet_kdf.rs:1-175`; `prover/validity/vendor/plonky3/monty-31/src/{monty_31.rs:34-40,utils.rs:7-9}`; `gen_conformance.rs:926-938`; `formal/verus/wallet_kdf/wallet_kdf_verus.rs` (lemma list); `formal/verus/diff_tests/tests/diff_all.rs:955-1045`.
- All KAT consumers: `check_wallet_kats.cpp`, `wallet_kat_conformance_test.cpp`, `walletd_kdf_derive_test.cpp`, `walletd_vault_test.cpp`, `walletd_sig_leaf_kat_test.cpp`, `replay_codec_test.cpp`, plus their CMake registration and `node/consensus/Makefile:151`.
- `conformance/wallet_kats.json` (structure and seeds); `docs/security/SECURITY-PROPERTIES.md:195-210`; `wallet/docs/file-formats.md` fingerprint lines.

## Argument summary

### A: Seed fingerprints are consistent and non-revealing
**Claim (strongest reading):**
1. Every value used to decide "this state belongs to this seed" is computed by one definition per role.
2. Every comparison compares two values of the same definition.
3. Every definition identifies the same entity as the decision that relies on it, so the same seed is never classified as foreign (which would allow deletion) or a foreign seed as same (which would allow adoption).
4. No fingerprint written to disk or returned through RPC lets an adversary who lacks the seed learn seed or key material.

The adversary can supply stale or altered backups or snapshots and can read published values. It cannot read the wallet user's private files.

1. **Inventory.** I grepped every `sha256(`, `seed_fingerprint`, `SPC*FP` label and `fingerprint` in `wallet/` and `node/src/ledger`.
   - (a) `seed_fingerprint = SHA256("SPCSEEDFP" ‖ bip39[0:64])` (`vault.cpp:225-230`). Used for `keys/seed.fp` (`wallet_unlock.cpp:124-138`, `wallet_state_files.cpp:149-155`), `VaultScope` (`wallet_rpc.hpp:88-93`, `wallet_restore.cpp:120`), and handoff scope/authority (`handoff_retirement.cpp:20,47,69`, `handoff_activation.cpp:179`).
   - (b) `store_fingerprint = SHA256("SPCBINDFP" ‖ A(acct,0,0))` (`binding_store.cpp:21-28`), used only in the `bindings.dat` header.
   - (c) `tree_fp = SHA256("SPCTREEFP" ‖ A(acct,0,0))` and (d) `key_fp = SHA256("SPCKEYFP" ‖ A(acct,0,0))` (`key_manager_store.cpp:19-30`), used only in tree and keychain headers.
   - Not identity fingerprints: the test-cache filename `SHA256(address_seed)` (`xmss_tree.cpp:22`, test switch) and the in-memory owner-cache key `SHA256(bip39)` (`recovery.cpp:49`).
2. **Each comparison stays within one definition.**
   - `binding_store_seed_matches` and `BindOnceSigner::load` compare the header against `store_fingerprint` (`binding_store.cpp:65,443`).
   - `KeyManager::open` compares against `key_fp` (`key_manager_store.cpp:164`). `read_tree` compares against `tree_fp`.
   - `seed_fp_matches` compares the file against `seed_fingerprint` (`wallet_state_files.cpp:153`).
   - `handoff_retirement.cpp:69` compares the stage scope fingerprint against `seed_fingerprint`.
   - The vault scope tag is keyed BLAKE2b over the `seed_fingerprint` value, and both sides compute it the same way.
   - I found no cross-definition comparison. Holds.
3. **What each definition identifies.** (a) is a function of the 64-byte seed. (b)–(d) and every record MAC (`wallet_mac_key = SHA256("SPCHWMAC" ‖ A(acct,0,0))`) are functions of `(seed, account)`. Installation records use account 0 explicitly (`installation_storage.cpp:51-60`). walletd fixes `account = 0` (`main.cpp:100,362`) and has no flag that changes it, so every role identifies the same thing. Distinct BIP39 seeds collide under (b)–(d) only through a `master` collision. That takes either an h2 collision, or two PBKDF2 outputs equal modulo p limb by limb, which has probability about 2^-496 per pair. Holds.
4. **Restore decisions are anchored correctly** (`wallet_restore.cpp:120-160`).
   - "Verified" requires a MAC under the supplied seed (an authoritative anchor: the MAC key derives from the seed).
   - Sealed-seed equality compares raw seed bytes.
   - `seed.fp` is unauthenticated and used only to *prevent* deletion (`replace_local_state = unmatched && (sealed_match == false || !seed_fp_matches)`). A forged or stale `seed.fp` can at most cause state to be preserved, or, when absent or mismatched, allow a wipe that still needs `unmatched` plus `overwrite=true`.
   - So the unauthenticated fingerprint never grants adoption of foreign state. Holds. The prior run `-restore-seed-detect-...` reached the same conclusion; I re-derived it from the code.
5. **Non-revealing.**
   - (a)–(d) are SHA-256 over a label plus a secret. That secret has at least 128 bits of entropy: a PBKDF2 output of a mnemonic of 128 or more bits, or an h2 output of 372 bits.
   - Guessing a mnemonic against `seed.fp` costs 2048 HMAC-SHA512 per guess, and public owner roots on chain already allow the same offline test. So `seed.fp` adds no new oracle.
   - The labels differ from every key-derivation label (`SPCHWMAC`, `SPCTREEK`), so no fingerprint equals or prefixes a key. The one exception is `vaultstatus` (already filed).
   - No fingerprint is returned through RPC except `vault_key_fp` (`wallet_rpc_vault.cpp:88`).
   - Holds, except the existing issue.
6. **Documentation.** `docs/security/SECURITY-PROPERTIES.md:204-210` (`#sp-vault-key-seed-fp-pairings`) defines `seed.fp` as `h2(field(bip39[0:48]), field(bip39[48:64]‖0^31‖0x5D))` and builds its pairing argument on that. No code computes it; I searched for `0x5D`, `seed_fp` and `seedfp` across wallet, node and prover. `file-formats.md` matches the code. **Gap → filed (Info).** To confirm, compute both values for `0x11^64` with the shipped `specie_hash_h2` and `seed_fingerprint`.

**Verdict:** the argument closes for code. The documentation divergence is filed.

### B: Implementation matches pinned known-answer vectors
**Claim:** every field in `wallet_kats.json` (Table `tab:kat` plus signature, replay blobs and recovery vectors) is reproduced byte for byte by the code that ships in `specie_signer`, `walletcore` and `walletd`, and the tests that establish this run that shipped code rather than a model. The strongest reading adds that the vectors constrain every branch where implementations could disagree.

1. **Spec anchor.** `#ws-kat-must-reproduce` and `#ws-kdf-chapter-byte-exact`. Table encodings (limb = big-endian per limb, ser = LE) are at `specie-wallet-spec.tex:281-311`.
2. **Field → shipped code → checker** (verified by reading; nothing could be executed):
   - `address_seed_hex`, `owner`, `owner_wire_hex`, `address*`: `specie_derive_seed` → `wots_wallet.hpp:derive_address_seed`, then `specie_sig_keygen` and `address.cpp:encode_address`. Checker: `wallet_kat_conformance_test.cpp` (links `specie_signer` and `wallet/core/src/address.cpp`; label "slow"). Also `walletd_kdf_derive_test.cpp` for the address seed, plus three coordinate-coverage seeds.
   - `kp_tree`, `kp_seed_leaf`, `leaf_pk`, the auth fold, and the SLOW full root: `wots_wallet.hpp:expand_seed_xmss` and `xmss_w24.hpp`. These are the headers the shim compiles. Checker: `check_wallet_kats.cpp` via `make -C node/consensus check` (`Makefile:151`).
   - `output_salt`, `nonce_word`, `recipient_salt{,_1}`: shipped `wallet/core/src/kdf_derive.cpp` over the real `specie_hash_h2`. Checker: `walletd_kdf_derive_test.cpp`, which byte-swaps to the limb encoding. The reference header versions are also checked in `check_wallet_kats.cpp`.
   - `vault_key`: shipped `vault.cpp:derive_vault_key`, whose big-endian-per-limb output matches the "limb" encoding. Checker: `walletd_vault_test.cpp:62-71`.
   - `sig_wire_hex` (leaf 0) and `coordinate_coverage.leaf.sig_wire_hex` (leaf 5): shipped `XmssTree::sign_at`. Checker: `walletd_sig_leaf_kat_test.cpp` (label "slow"). The production signing path goes through the same `XmssTree` and ABI; I did not trace `sign_at` versus the bind-once path in depth, see Ambiguities.
   - `replay_blob_hex` and `replay_blob_bridge_lock_hex`: shipped `ReplayBlob::{serialize,deserialize}` (`binding_store.cpp:70-110`). Checker: `replay_codec_test.cpp:110-139`, a round-trip plus a few field assertions. The field order matches Rust `encode_replay_blob` (`wallet_kdf.rs`) by reading.
   - `recovery.*`: `wallet_recovery_conformance_test.cpp` and `check_recover_kats.cpp`. I did not read these in depth; they belong to the recovery-scan sub-properties.
3. **Do the formulas match?** I compared `kdf_derive.cpp` and `vault.cpp` against `wots_wallet.hpp` and the spec definitions. The tags are identical, the index layouts are `[ℓ,0^11]` and `[j,ℓ0,0^10]`, and the output encodings are LE for kdf_derive and BE for vault_key, matching the KAT encodings. Holds.
4. **Gap — vectors do not exercise the variant branch.** `wallet_kats.json` contains a single BIP39 seed, `0x11`×64 (`gen_conformance.rs:926`, and `recovery.bip39_seed_hex` is the same). All 16 limbs are `0x11111111 < p`. Every other test seed is also canonical (`0x33`×64 in `diff_all.rs:1037`; bytes `1..64` in `wallet_signer_kat_test.cpp:102`). An implementation whose `fld` is wrong, for example a 31-bit mask or one conditional subtraction, passes every vector. Only about 1.3e-5 of real seeds are fully canonical. **Filed (Info):** `wallet-kats-never-exercise-seed-limb-reduction`, with a static PoC under `poc/wallet-kats-never-exercise-seed-limb-reduction/`. Fault injection to confirm: mask in `bip39_half_to_field_word`, then run `make -C node/consensus check` and `ctest -R 'wallet_kat|kdf_derive|walletd_vault'`. Expect everything to still pass.
5. **Weaker points, not filed:**
   - The replay KAT is a codec round-trip, so a symmetric field-order bug in both directions would pass. The v1 offsets are pinned separately by `replay_codec_test.cpp:52-58`, but the v2 lock-field offsets are pinned only through `a_lock` and `mint_selector` values.
   - `replay_codec_test` defines `SPECIE_WALLET_KATS` only `if(EXISTS ...)` (`wallet/core/CMakeLists.txt:146-149`) and prints `[SKIP]` if the file is unreadable. The walletd KAT tests instead fail hard on a missing file.
   - The owner/address and leaf-signature checkers carry the "slow" label, so `check-fast` does not run them.

**Verdict:** shipped C++ reproduces the vectors (by reading), and the checkers drive the shipped paths. The vectors are too narrow to pin the reduction. Filed.

### C: Mnemonic entropy is sound
**Claim:** every new mnemonic is generated in production from a CSPRNG at the requested BIP39 strength (12 words = 128 bits, 24 words = 256 bits), with no truncation or bias. Generation aborts if the RNG is unavailable and never falls back.

1. **The only production generator** is `createwallet` (`wallet_rpc_setup.cpp:141-144`). It accepts only `words ∈ {12, 24}` (default 24) and calls `bip39_generate(words == 12 ? 128 : 256)`. Other paths:
   - `grep bip39_generate` finds no other caller.
   - The `generatemnemonic` RPC is a stub that returns an empty phrase.
   - The UI fixture `DEV_MNEMONIC` is folded to `""` in production bundles.
   - The compiled-in demo seed is refused off regtest (`main.cpp:364-371,381,425`); that belongs to the "Test and demo switches" sub-property.
   - Non-crypto RNG uses: `grep` for `random_device|mt19937|rand(|Math.random|getRandomValues` in wallet code finds only `Onboarding.tsx:43` (`Math.random` choosing backup-quiz positions, not key material).
2. **Source.** `bip39_generate` (`bip39.cpp:208-218`) checks `sodium_init() < 0` (fails closed with an exception), allocates exactly `entropy_bits/8` bytes, fills them with `randombytes_buf`, encodes, and wipes the entropy. No custom `randombytes_set_implementation` exists anywhere in the wallet. The mocks (`wallet/core/mock/`) link only into test executables (`wallet/core/CMakeLists.txt:76-121`) and do not replace randombytes.
3. **Strength and encoding.** `bip39_from_entropy` checks the length (16/20/24/28/32), sets `CS = ENT/32`, appends `sha256(entropy)[0]` (at most 8 checksum bits, enough), and reads 11-bit groups MSB-first (`get_bit`, `bip39.cpp:37-39`). `bip39_test.cpp:77` checks `bip39_from_entropy` against the Trezor vectors, so no entropy is truncated or mis-mapped. Holds, though the tests were not executed here.
4. **Fail-closed.** `randombytes_buf` has no return value. libsodium's sysrandom backend calls `sodium_misuse()` (abort) when `getrandom` or `/dev/urandom` fails. That is the documented upstream behaviour, but libsodium is a system package that is unpinned and not in the tree (TARGET.md "Version drift"), so this step cannot be verified here. It is already covered by failure modes `failure-modes.md:453-454`. No in-tree fallback exists.
5. **Strength floor (ambiguity).** The wallet spec specifies no minimum mnemonic strength (`grep` for entropy/word counts in `specie-wallet-spec.tex` finds none). The wallet offers 128 bits. For a post-quantum-motivated chain, a generic Grover bound on 128-bit mnemonic search is about 2^64 oracle calls, where each call is PBKDF2 plus a 2^16-leaf tree build. That is practically infeasible, but the spec does not state the intended level. I read "full specified strength" as "the strength the caller requested, with no truncation". Flagged under Ambiguities; not filed.

**Verdict:** the argument closes, with the RNG fail-closed step resting on an out-of-tree dependency.

### D: Secret-to-field reduction is specified and uniform
**Claim:**
- (i) Every place secret bytes become field elements uses the specified `fld`, `LE32 mod p` (`#ws-def-fieldser`).
- (ii) The entropy lost is no more than the spec states.
- (iii) Every implementation the wallet uses computes the identical map, so all installations derive the same tree from one seed.

1. **Sites where secret bytes are ingested** (I grepped `% *KB`, `KB_P`, `F::new`, `field_word`):
   - BIP39 halves into `master`: `wots_wallet.hpp:53-62,106` and Rust `wallet_kdf.rs:bip39_half_to_field_word` / `derive_address_seed`.
   - BIP39 second half into the vault key: `vault.cpp:232-240` (shipped), `wots_wallet.hpp:138-143` (reference) and Rust `derive_vault_key`.
   - Address seed into `base`: `wots_wallet.hpp:42-51`, `kdf_derive.cpp:21-31` and Rust `bytes_to_field_word`. The address seed is a canonical `ser` output, so the reduction is the identity and the round-trip is exact (`#ws-def-fieldser`: `fld(ser(w)) = w`).
   - Not secret key material: random salts (`salt_source.cpp`, reduced but published on chain), Band-3 draws (`randombytes_uniform`, no modular bias), and the message digest (`word_from_bytes`).
2. **Uniformity.**
   - C++: all four helpers compute `v % 0x7F000001` on the LE32 value. `KB::P = 0x7F000001` (`koalabear.hpp:9`), and the local `KB_P` constants in `vault.cpp:36` and `kdf_derive.cpp:20` are equal.
   - Rust: `F::new(u32)` → `to_monty(x) = ((x as u64) << 32) % P` (`monty-31/src/utils.rs:7-9`, `monty_31.rs:34-39`). That is a correct reduction for every `u32`, so it represents `x mod p`.
   - Domain tags: C++ `dom_word` reduces `tag % p`, `kdf_derive` does not, and Rust `F::new` does. All tags are below p, so this changes nothing.
   - Holds.
3. **Loss.** For uniform 32-bit limbs, `mod p` has 33,554,430 residues with 3 preimages and the rest with 2. That gives 30.986 bits per limb, a loss of 1.014 bits, or 16.2 bits over 16 limbs. This matches `#ws-path-axis-domains` ("≈16 of 512") and `#sp-sk-seed-independence`. The seed's real entropy is the mnemonic's 128–256 bits, far below the roughly 496-bit post-reduction space, so the reduction costs no mnemonic entropy beyond negligible collisions. The vault key uses one half: about 248 bits of space, still at least 128 bits of entropy. Holds.
4. **Pinning and model coverage.** The vectors never exercise it (see B.4). The Verus `wallet_kdf` model has lemmas only for tags, path injectivity and bech32, with no ingestion model. CBMC has no KDF harness. Uniformity today rests on code review alone. Covered by the issue filed under B; not filed twice.

**Verdict:** the argument closes for specification and current uniformity. The pinning gap is filed once, under B.

**Issues filed**:
- `issues/plausible/wallet-kats-never-exercise-seed-limb-reduction.md` (Info; B and D)
- `issues/plausible/seed-fp-security-argument-describes-construction-code-does-not-compute.md` (Info; A)

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- The `recovery.cpp:49` owner cache is a process-lifetime static keyed by `SHA256(bip39)`. It is not cleared by `wallet_lock`, so a seed-identifying hash stays in memory after lock. Process memory is outside the adversary model.
- `bip39_from_entropy` leaves an unwiped `data` copy of the entropy and the SHA-256 schedule on the stack (already in `code-locations.md:445,451`). This is a memory concern, not at rest.
- The backup-folder replica filename `vault-<scope>-<writer>.bin` gives a stable per-seed identifier in a cloud folder. That is linkability and privacy, not this property.

**Items to add to enumeration lists**:
- **To `security-properties.md`** (under "Implementation matches pinned known-answer vectors"): `Known-answer vectors exercise every implementation-variant branch — pinned seeds include non-canonical limbs (in [p, 2p) and [2p, 2^32)) in both halves, so a wrong field-ingestion map cannot pass conformance.`
- **To `security-properties.md`** (under "Seed fingerprints are consistent and non-revealing"): `Documented fingerprint and key definitions match the shipped code — security arguments and file-format documents describe the construction the code computes.`
- **To `failure-modes.md`** (key-derivation block): `Conformance vectors use only canonical (all limbs < p) seeds, so a non-reducing, masking or single-subtract field ingestion passes every KAT yet derives different trees for nearly all real seeds.`
- **To `failure-modes.md`**: `A security argument is written for a construction other than the one the code implements (h2-based seed.fp versus SHA-256), so review relies on an argument about a nonexistent function.`
- **To `failure-modes.md`**: `A KAT checker re-serializes what it deserialized (round-trip) instead of building the encoding from independent field values, so a symmetric field-order error passes.`
- **To `code-locations.md`**: `node/test/util/wallet_kat_conformance_test.cpp` — shipped `specie_signer` + `address.cpp` KAT check (address seed, owner, addresses, coordinate coverage); label slow.
- **To `code-locations.md`**: `wallet/walletd/test/walletd_kdf_derive_test.cpp`, `walletd_vault_test.cpp`, `walletd_sig_leaf_kat_test.cpp`, `wallet/core/test/replay_codec_test.cpp:110-139` — the only checks binding shipped kdf_derive, vault key, signature wire and replay codec to the vectors (test code, listed as evidence of B).
- **To `code-locations.md`**: `prover/validity/src/bin/gen_conformance.rs:926` — sole source of the pinned wallet BIP39 seed (`0x11`×64).
- **To `code-locations.md`**: `prover/validity/vendor/plonky3/monty-31/src/utils.rs: to_monty()` — the Rust reference's seed-limb reduction (`(x<<32) % P`).
- **To `spec-statements.md`**: `docs/spec/specie-wallet-spec.tex:281-311` Table `tab:kat` caption, "Normative derivation vector pinned by wallet_kats.json (bip39 = 0x11^64, path (0,0,0))", plus the limb/ser encoding note. It fixes the single pinned seed and the encodings the checkers rely on.

**Missing from targets**:
- libsodium source, or at least its pinned version. Needed to verify that `randombytes_buf` aborts rather than returning on RNG failure (C3), and that `sodium_init` behaves as checked. It is a system package (`libsodium-dev` / Homebrew); upstream is github.com/jedisct1/libsodium (`src/libsodium/randombytes/sysrandom/randombytes_sysrandom.c`). Already listed in `missing.md` per earlier runs; re-confirming the need.

**Ambiguities / uncertainties**:
- **Mnemonic strength floor:** the wallet spec names no minimum, and walletd and the UI accept 12 words (128 bits) alongside 24 (default). Is 128-bit mnemonic entropy the intended level for a post-quantum wallet? The user should confirm.
- **Signature KAT path:** `walletd_sig_leaf_kat_test` signs via `XmssTree::sign_at`, a fixed-leaf entry point. I did not trace whether the bind-once production path (`specie_xmss_sign` with the cursor) produces the same bytes through shared code. It almost certainly does (same ABI), but this was not verified line by line.
- **Unexecuted:** no test or checker was run, because the container has no toolchain. Every "reproduces" conclusion comes from reading the formulas against the spec and the vectors' encodings.
