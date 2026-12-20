# Sub-property Audit Run: Integrity and provenance of on-disk signing state

**Batch**: security-properties.md line 227, "Integrity and provenance of on-disk signing state" (internal node, argued at the parent level; its five children were read as the parts of the composition and are not labeled).

**Items audited**:
- A (Integrity and provenance of on-disk signing state): the argument closes for authenticity, type, scope and role, and for fail-closed loading, across every file read before reserving, replaying or releasing. The clause "is the file the wallet wrote" does not close. It depends on the data directory being private, and walletd never establishes that. Filed `walletd-accepts-datadir-owned-by-another-user` (Low) and one Info fragility, `recovered-marker-auth-failure-treated-as-absent`. Recency (an older authentic copy) is outside what the five children cover and rests on the rollback subtree.

**Items deferred**: none.

**Items skipped**: none.

**Sub-leaves identified** (found inside A; candidates for the tree):
- Inside A: `Data-directory privacy is enforced at startup — walletd refuses a data directory (and keys/, pending/) not owned by the effective user or accessible to group/other, as it already does for the installation directory`. Gap: issue filed.
- Inside A: `Records that carry no installation identity are bound to this installation by their location only`. `bindings.dat`, `keys/tree*`, `keys/highwater`, `keys/ranges.dat`, `used.dat` and the markers are keyed by seed and account, not by installation. A same-seed, same-account file from another installation or an older copy authenticates. Holds only together with the rollback subtree and data-directory privacy; not filed separately (same root cause as `in-place-datadir-rollback-undetected-with-default-vault`).
- Inside A: `Self-authenticating unkeyed inputs (cached wires, watch-only manifest) can only re-emit or display, never create a signature or grant authority`. Argument closes (see below).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (first part), SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`, `security-properties.md` (header and lines 200-232), `wallet/docs/file-formats.md` in full.
- failure-modes.md: lines 14, 23, 28, 36-46, 139-141, 160-162, 210-234, 250-260, 296-299, 353, 376, 422-437 (the "On-disk signing state is read from a file that is not authentic…" section in full).
- spec-statements.md: `#ff-*` entries (lines 1013-1110), the agent-operations privacy statement (line 1199).
- code-locations.md: walletd entries at 628, 674-675, 691, 735, 782-784, 845, 1042, 1068.
- Code read in full or in the relevant part: `core/src/{atomic_file,wallet_mac,binding_store,recovery_leaves,highwater,key_manager_store,key_manager(seed_for/load_tree),vault(parse/open/scope),recovery_journal,at_rest(open/read),xmss_tree(from_state)}.cpp`, `walletd/src/{wallet_state_files,installation_storage,installation_record,installation(register/retire/prepare/install/peek helpers),installation_lock.cpp/.hpp,installation_recovery(head path),wallet_vault_store,wallet_recovery_markers,wallet_restore,wallet_signer_setup(build_bind_signer, topology),wallet_unlock(unlock/lock_datadir/watchonly),wallet_replay(wires/replay_payments),wallet_commitment_store,wallet_payments(history load),handoff_stage,handoff_retirement,handoff_request,handoff_activation,wallet_disaster_restore(check_directory),wallet_rpc_vault(detect dirs),wallet_coins(quarantine gates)}.cpp`, `main.cpp` 78-100 and 260-460.
- Prior run logs (research only): 1336, 1359 (namespace note at line 87), 1400, 1410, 1422 (marker semantics), 1445.

## Argument summary (A)

**Claim, strongest reading.** Every file that signer, walletd, restore or recovery reads before reserving a leaf, replaying, releasing, or granting authority must meet all of these:
- (i) it was produced by a holder of this wallet's keys (authentic);
- (ii) it is of the kind the reader expects, for this seed, account, network and address (type and scope);
- (iii) it is for the role the reader assumes (primary, receiver, recovery; package vs authority; journal vs cache);
- (iv) it is the copy this installation wrote, not one planted, swapped or substituted by another principal;
- (v) any failure of (i)-(iii) blocks the dependent operation.

Adversaries:
- a co-resident unprivileged user (shared folders and temp directories);
- a supplier of stale or altered backups and packages;
- a second installation holding the seed;
- crashes.

Ambiguity flagged: read literally, (iv) also requires freshness (the *latest* file written). The children do not cover freshness. It belongs to "Restore, rollback and recovery from lost state". I argue (iv) as "written by this wallet and not substituted by another principal", and treat recency as an external dependency.

### Step 1. Inventory of files read before a signing, replay, release or authority decision (from code, not the doc)

| File | Reader | Authentication | Type bound by | Scope bound by | Role bound by | On failure |
|---|---|---|---|---|---|---|
| `bindings.dat` | `BindOnceSigner::load` (binding_store.cpp:423-458) | MAC(SPCHWMAC key of account (0,0)) + AEAD(SPCTREEK key, AAD=magic‖fp) | magic `SPCBINDE` checked after MAC | key = account seed; `store_fingerprint` | n/a | throw (Unreadable, MAC, magic, fp, AEAD, decode) |
| `keys/tree<c>[_<i>]` | `KeyManager::read_tree` (key_manager_store.cpp:50-97) | MAC + AEAD, AAD = magic‖tree_fp‖change‖index | `SPCTREEF` | account key + address in AAD | n/a | throw; only ENOENT → fresh tree, bounded by bindings/high-water/chain floors (run 1400) |
| `keys/keychain` | `open_keychain` (:147-212) | MAC | `SPCKEYCH` | fp + explicit `account` field | n/a | throw; trailing/duplicate/non-canonical refused |
| `keys/highwater` | `highwater_load` (highwater.cpp:116-137) | MAC | `SPCHWTR1` | account key | n/a | throw; `trusted_highwater_present` maps a throw to "not present", which arms the lost-freeze (restrictive) |
| `keys/ranges.dat` | `load_ranges` (wallet_state_files.cpp:115-143) | MAC | `SPCRNGE2` | network byte + account key | n/a | throw |
| `used.dat`, `invoices.dat` | `read_set` (wallet_commitment_store.cpp:29-58) | MAC | `SPCUSED1` / `SPCINVP1` | account key | n/a | throw; count/duplicate strict |
| markers `recovered.marker`, `fence.applied`, `origin.fresh`, `vault.synced`, `vault.fresh`, `backup.pending`, `origin.fresh.pending` | wallet_recovery_markers.cpp, wallet_unlock.cpp | MAC | per-type magic (version byte forced to '2' for network markers) | network byte + account key | n/a | see Step 4 |
| `keys/device.ticket` | `read_ticket` (installation_storage.cpp:122-129) | MAC (account 0) | `SPCDEVC1` + exact size | network byte, placement hash | role byte (≤ recovery_ticket) inside MAC | throw |
| installation record `<HMAC("SPCINDX1")>` | `read_installation_record` (installation_record.cpp:196-232) + `network_record` shape checks | MAC (account 0) | `SPCINST2` / legacy `SPCINST1` | network byte, filename derived by MAC | state byte + per-state exact length | throw; private dir checked by `DirectoryLock` (uid, 077, O_NOFOLLOW) |
| recovery head `recovery-<id>.head` | `RecoveryJournal::read` (recovery_journal.cpp:83-104) | MAC | `SPCRECHD` ‖ destination ‖ filename id | ticket-scoped filename in MAC'd prefix | destination | `unverified()` throw; missing head → no recovery signing (`recovery_sign.cpp:79`) |
| `vault.bin` / `vault-<scope>-<writer>.bin` | `read_own_vault`, `import_vault`, predecessor reads | keyed BLAKE2b scope tag + AEAD over the full header | `SPCVAUL2`, inner `SPCVLTW3` | tag over fp‖network‖account; AEAD key = H(vault_key) | writer id inside plaintext | throw / RPC error; `SPCVAULF` → Indeterminate → refused |
| `handoff.stage` | `open_staged_handoff` (handoff_stage.cpp:64-93) | AEAD, AAD = magic‖fp‖net‖account‖source‖destination | `SPCHNDST` vs `SPCHNDRS` (the peeked magic is re-verified by AEAD) | in AAD | recovery flag in magic; "no activation authority" | throw |
| retirement authority | `verify_handoff_authority` (handoff_retirement.cpp:188-202) | MAC, exact equality with recomputed body | domain `SPCHNDAU` | fp‖net‖account‖source‖dest‖sha256(package) | distinct domain | false → `HANDOFF_AUTHORITY_INVALID` |
| receiver request | `verify_handoff_request` | MAC | `SPCHNDRQ` | net‖account‖destination | distinct magic | false |
| `seed.enc` | `at_rest_read/open` | Argon2id + AEAD, header as AAD, parameter bounds | `ucaead01`, version | n/a | role byte M/H/R/S inside plaintext | nullopt (see Step 4) |
| `pending/*.wire` | `load_pending_wires` (wallet_replay.cpp:43-60) | **none** | none | txid = filename | none | n/a; see Step 3 |
| `keys/device_id`, `keys/seed.fp`, `restore.pending`, file existence | peeks | none | none | none | none | see Step 3 |
| `watchonly.dat` | `load_watchonly` | unkeyed SHA-256 checksum | `ucmanif1` | network/account fields | none | display only; reconciled to the seed at unlock (wallet_unlock.cpp:140-153) |
| `history.dat` | `load_outbound` | MAC | `SPCHIST1` | account key | none | ignored (payment display and idempotency only; out of property) |

### Step 2. Type, scope and role binding (child 1): closes

- One MAC key (`sha256("SPCHWMAC"‖seed(account,0,0))`) and one seal key (`"SPCTREEK"`) serve every datadir record (`wallet_mac.cpp:171-181`). Type separation therefore rests on each reader checking its own magic *inside* the authenticated bytes.
- I enumerated every `wallet_mac_append` / `wallet_seal` writer:
  - each starts its MAC'd body (or its AAD) with a distinct 8-byte magic or domain;
  - every reader checks that magic after verification: `binding_store.cpp:439`, `highwater.cpp:83`, `key_manager_store.cpp:70,158`, `wallet_state_files.cpp:36`, `installation_storage.cpp:38-39`, `installation_record.cpp:207-213`, `recovery_journal.cpp:86-87`, `handoff_retirement.cpp:197-201`, `handoff_request.cpp:307`.
- No magic is shared: the network-marker version rewrite produces `SPC*2` values that collide with no other magic (checked against the full list).
- The installation filename is `HMAC(key,"SPCINDX1")`. It is never parsed as data.
- Scope:
  - The account is bound through the key (`specie_derive_seed(master, account, …)`; `KeyManager::seed_for`). Installation records and tickets deliberately use account 0 and carry the account in the inventory (`installation_storage.cpp:51-60`).
  - The network is an explicit byte in markers, ranges, ticket, installation record, vault tag, stage, authority and request. Bindings, trees, keychain and high-water are network-agnostic by design: binding identity spans networks, run 1410. The ticket rejects a datadir registered on another network.
  - The address is in the tree AAD.
- Role:
  - ticket role byte inside the MAC;
  - seed.enc role inside the AEAD plaintext;
  - stage recovery vs ordinary is chosen by a peek, but the peek selects the AAD, so a flipped magic fails AEAD;
  - activation authority has its own domain, so a package or vault cannot authenticate as authority;
  - the recovery head binds destination and ticket-scoped filename.
- Cached signed wires are not authenticated, but they cannot be accepted "as another type". See Step 3.
- Failure-mode cross-check:
  - line 39 (same key, different file types without distinct AD) is closed by distinct magics in AAD;
  - line 161 (high-water accepted as another type) is closed by the magic check after MAC;
  - line 228 (vault scope over attacker fields or Indeterminate=match) is closed: the tag is recomputed from the expected scope, `Indeterminate` ≠ `Matching`.

### Step 3. Authority from authenticated records only (child 3): closes

I listed every unauthenticated input and the direction it can push:
- `has_ticket_tag` (`installation.cpp:94-107`). Used only to refuse: ordinary restore over a receiver or recovery ticket (`wallet_restore.cpp:98-107`), and a locked replay on those roles (`wallet_replay.cpp:235`). Authority is always re-derived from `read_ticket` + placement + installation record (`register_wallet_device`).
- `has_state_file` / existence checks (creation state, `installed_device`, bootstrap check on `device_id`/`ranges.dat`). Presence only denies bootstrap or forces confirmation. `resume_device` (`wallet_restore.cpp:153-155`) skips the `sole_device` prompt, but primary status still requires an authentic ticket whose placement matches the private installation record. A copied ticket produces a Closed, non-primary ticket, so signing gives `DEVICE_TRANSFER_REQUIRED`.
- `keys/seed.fp` (`seed_fp_matches`). Only prevents wiping ("A fingerprint alone can protect files from deletion, but grants no signing authority", `wallet_restore.cpp:156-158`; `#ff-seed-fp`).
- `keys/device_id`. With an installation present (always in production: `signing_installation()` falls back to `installation_directory()`), `device_id` comes from the authenticated identity. The file is compared only for refusal (`wallet_signer_setup.cpp:295-301`). On reclaim it only adds candidate predecessor replica paths, and those must still authenticate under the vault key and scope.
- `pending/*.wire`. `check_replay_wire` requires the txid to equal the filename, valid signatures and an applicable domain (`wallet_replay.cpp:271-288`). A planted wire with that txid is the same transaction. A foreign valid transaction is a public re-broadcast. No input release, binding or cursor change is derived from wires; node strings only prune wires (run 1445). Loose wires are excluded for recovery wallets.
- `watchonly.dat`. Used only while locked for watching. Receive addresses come from the authenticated keychain (`wallet_rpc_receive.cpp`). At unlock the watch set is reconciled to seed-derivable owners.

### Step 4. Failure is tampering, not absence (child 2): closes except one marker

`read_file_status` distinguishes ENOENT from every other open failure and throws on read errors (`atomic_file.cpp:117-137`). Every per-leaf loader throws on Unreadable, MAC, magic, fingerprint, AEAD or decode failure (table above). Marker semantics:

- `fence.applied`: invalid → fence pending. Restrictive.
- `vault.synced`: misshapen → throw. Unauthenticated → Tier-2. Restrictive.
- `vault.fresh`: invalid → ignored → freshness clock restarts at tip. Moot: `usable_ranges` is empty unless the wallet holds the sole whole tree, and then freshness returns true anyway (`wallet_signer_setup.cpp:48-58, 346-360`).
- `origin.fresh.pending`: invalid → "planted" → `provenance_unknown`. `origin.fresh`: invalid or unbound → `provenance_unknown`. Restrictive.
- `backup.pending`: invalid → treated as not pending → `sweep_ready_twins` may run (`wallet_rpc_sweeps.cpp:98-100`). A sweep is a fresh bind-once signature, so there is no leaf reuse. Noted, not filed.
- **`recovered.marker`: invalid → ignored → falls through to `resolve_no_restore_marker`. A valid, bound `origin.fresh` then gives Tier 0.** This holds today only because every marker write removes `origin.fresh`. Filed Info `recovered-marker-auth-failure-treated-as-absent`.
- `seed.enc`: `at_rest_read` collapses missing, tampered and wrong-passphrase into nullopt (failure mode 433). In restore, nullopt leaves `sealed_match` unknown, so wiping still needs `overwrite=true`. In unlock it just fails. Acceptable.
- `history.dat`: ignored on failure. Affects payment history and double-payment only, not the property.

### Step 5. Strict decoders (child 5): closes for signing state

Each decoder checked for exact length, no trailing data, duplicates and ranges:
- `ReplayBlob::deserialize`;
- `read_binding_record`;
- `read_signing_freezes`;
- `read_recovery_leaves` (modulus, duplicates, non-empty bitmaps);
- `decode_signing_journal` (duplicate paths);
- `highwater_deserialize`;
- the keychain;
- `parse_content` (pending leaf must be 0; `p == end` for non-writer; writer tail strict through the recovery leaves);
- `decode_ranges`;
- installation record (ordered inventory, per-state exact sizes);
- ticket (exact size);
- recovery head (exact size);
- `read_set`.

Lenient spots, all inside authenticated content:
- marker heights parsed with `stoll`/`strtoll`, which accept trailing text;
- duplicate range records in vault/ranges (conservative: they produce conflict detection);
- Bitcoin-style map deserialization in the stage body (duplicates collapse silently, but only a seed holder can author that body).

Not filed.

### Step 6. Filesystem namespace (child 4) and the "file the wallet wrote" clause: GAP

- Writes: `atomic_write` uses an `O_EXCL|O_NOFOLLOW` 0600 temp, rename, file and directory fsync, under umask 077 (`main.cpp:80`). Reads: `O_NOFOLLOW` on the last component. Several readers also `symlink_status`-check for a regular file. Shared backup folder: replicas are authenticated and scoped. Deletion of the own replica fails closed ("configured signing-range vault is missing"). Rollback of the own replica only merges older content (monotone union), so local state is unaffected. The installation directory is uid- and mode-checked (`installation_lock.hpp:17-27`).
- **Gap:** the data directory is not. `main.cpp:269-289` refuses only a final-component symlink. It ignores the `fs::permissions` error, and neither it nor `lock_datadir` checks `st_uid` or mode. The default `--datadir` is cwd-relative. Every MAC/AEAD argument in Steps 2-5 proves origin, not recency (`#ff-mac-no-rollback-detection`). So in an attacker-owned directory, a co-resident user can keep older authentic copies and rename them back. That breaks "is the file the wallet wrote" and, with a withheld transaction, yields leaf reuse. Filed `walletd-accepts-datadir-owned-by-another-user` (Low). Sibling comparison (guide §10): the installation directory performs exactly the check the data directory lacks.

### Composition

Children 1, 2, 3 and 5 together imply (i)-(iii) and (v) for every file in the inventory. Child 4 is the only child carrying (iv). It currently fails for the data directory, so the parent does not close.

Even with child 4 fixed, the parent as worded also needs recency, and no child covers it. Recency is supplied, partially and per the existing issues, by the rollback subtree:
- `in-place-datadir-rollback-undetected-with-default-vault`;
- `handoff-retirement-recorded-only-in-installation-record`;
- `datadir-has-no-format-epoch-so-downgrade-is-undetected`.

It is also supplied by the private installation record and the recovery head (hash-pinned journal, which closes recency fully for recovery installations).

I recommend the tree either narrow the parent's last clause to "and was not substituted by another principal", or add a child pointing at the rollback node. See the list additions below.

Fault-injection or test checks that would settle the remaining risks:
- (a) Start walletd on a directory owned by another uid and assert startup fails. Today it should succeed.
- (b) Unit-test `load_recovered` with a corrupt marker and a valid bound `origin.fresh`; expect Tier 0 today.
- (c) Corrupt one byte of each MAC'd file in turn and assert unlock fails or the state goes restrictive. Expected for all but `recovered.marker` (with `origin.fresh`), `backup.pending`, `vault.fresh` and `history.dat`.
- (d) Swap two tree files between addresses and assert the AEAD refuses.
- (e) Place a `SPCVAULF` vault and assert it is refused.

## Issues filed

- `audits/wallet-onetime-key/issues/plausible/walletd-accepts-datadir-owned-by-another-user.md` (Low)
- `audits/wallet-onetime-key/issues/plausible/recovered-marker-auth-failure-treated-as-absent.md` (Info)

Cited, not duplicated:
- `in-place-datadir-rollback-undetected-with-default-vault`: same downstream effect as the namespace issue, different trigger and root cause.
- `signed-wires-persisted-cleartext-before-broadcast`
- `sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation`
- `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf`: the tree-cache directory read in `xmss_tree.cpp:63-68`.

## Unanchored findings

None.

## Out-of-batch findings (in scope of the main property, other nodes; not filed)

- Cookie file creation in an attacker-owned data directory. The inherited `GenerateAuthCookie` path (per run 1359: no `O_NOFOLLOW`/`O_EXCL` on `.cookie.tmp`) would follow a symlink the directory owner plants. This belongs to the local-API credential node, and its likelihood shares the precondition of the filed namespace issue. Suggest checking it when that issue is validated.
- `read_file_status` opens without `O_NONBLOCK`, and `load_pending_wires` uses `std::ifstream`. A FIFO planted at a state path (`pending/*.wire` especially, which has no regular-file check) blocks the daemon while it holds the RPC mutex. DoS only (failure mode line 437).
- In a locked replay, the decision to refuse on receiver or recovery roles uses the unauthenticated tag peek. A damaged tag lets loose wires be re-broadcast while locked. Re-emission of existing signatures only.

## Out-of-scope observations (do not violate the main property; not filed)

- `backup.pending` failing its MAC is read as "no backup pending", which enables unattended twin sweeps before the mnemonic backup is confirmed.
- `history.dat` failing its MAC is ignored, which drops outbound history and the paid-invoice set derived from it (a double-payment concern, not leaf reuse).
- The daemon's default `--datadir` (`./specie-walletd-data`) differs from the CLI and docs default (`~/.specie-walletd`).

## Missing from targets

None needed. libsodium semantics (`crypto_auth`, `crypto_aead_xchacha20poly1305_ietf`, `crypto_generichash`) are relied on as documented; it is already listed in `missing.md`.

## Items to add to enumeration lists

- **To `security-properties.md`**:
  - under line 227, a child `Data-directory privacy is established before any state is read — walletd refuses a data directory, keys/ or pending/ not owned by the effective user or accessible to group/other, as for the installation directory`. Alternatively, make this explicit inside "Filesystem namespace integrity".
  - Clarify that the parent's "is the file the wallet wrote" excludes recency, or add a child `Recency of authenticated records rests on the rollback subtree — records that carry no installation or sequence binding are trusted for freshness only through restore/rollback detection` with a cross-reference.
- **To `failure-modes.md`**:
  - `The wallet data directory is accepted when owned by or writable to another user (chmod error ignored, no st_uid/mode check, cwd-relative default path), so a co-resident user who cannot read the files can still rename older authentic copies back over current ones.`
  - `A shared MAC/seal key across file types makes type separation depend on every reader checking the magic after verification; a reader that verifies the MAC but skips the magic (e.g. a "does any record verify" preservation check) accepts any record kind.` The current instance is benign: `local_restore_state` uses it only to preserve files.
  - `A present authenticated marker that fails verification falls through to a secondary record whose validity restores the permissive state.`
- **To `code-locations.md`**:
  - `wallet/walletd/src/installation_lock.hpp: DirectoryLock` (uid/mode-checked private directory; the sibling for data-directory checks);
  - `wallet/walletd/src/wallet_unlock.cpp: lock_datadir (no owner check), load_watchonly`;
  - `wallet/walletd/src/wallet_recovery_markers.cpp: load_recovered / resolve_no_restore_marker / backup_pending`;
  - `wallet/walletd/src/wallet_restore.cpp: local_restore_state (MAC-only, magic-agnostic check_record)`;
  - `wallet/walletd/src/installation.cpp: has_ticket_tag (unauthenticated role peek)`;
  - `wallet/core/src/wallet_mac.cpp: derive_record_key (single MAC and seal key for all record types)`.
- **To `spec-statements.md`**: `wallet/docs/file-formats.md` "The loaders reject a wrong magic, bad authentication or malformed records" is already in `#ff-mac-no-rollback-detection`. No addition is needed. The operator-facing "Keep the wallet directory … outside the agent's filesystem access" (line 1199) is the only documented statement of data-directory privacy; it is not normative for other OS users.

## Ambiguities / uncertainties

- The parent's "is the file the wallet wrote" could include recency. I read it as non-substitution and deferred recency to the rollback subtree (see Composition).
- Exploitability of the namespace issue on Linux depends on `fs.protected_hardlinks` (the hard-link variant) or on winning an `inotify` rename race for `vault.bin`. The rename-aside of the other per-leaf files needs no race. On macOS I did not confirm whether `link()` to another user's file is allowed; the race variant applies regardless.
