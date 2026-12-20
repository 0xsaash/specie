# Sub-property Audit Run: Integrity and provenance of on-disk signing state — children A–D (auth failure, authenticated authority, namespace, decoders)

**Batch**: security-properties.md lines 229–232, the four unticked children of "Integrity and provenance of on-disk signing state". Each child is argued on its own terms. The parent's composition verdict (run `2026-12-20-integrity-and-provenance.md`) was used as research only.

**Items audited**:
- A (Authentication failure is treated as tampering, not absence): the argument closes for every authenticated reader except `recovered.marker`. That failure is already filed as `recovered-marker-auth-failure-treated-as-absent` (Info). I add one variant: an *Unreadable* marker, such as a symlink or EACCES, is also treated as absent. It has the same root cause and is cited, not re-filed. Every other failure either throws or resolves to a more restrictive state, or concerns a record outside the property (`backup.pending`, `history.dat`).
- B (Authority decisions use authenticated records only): the argument closes. Each unauthenticated peek has one of three effects:
  - it can only refuse or add restriction;
  - it selects which authenticated check runs (the AAD choice from the stage magic);
  - its permissive branch is backed by an authenticated or provenance check downstream.
  The two peeks whose permissive branch matters, bootstrap on the absence of ticket/`device_id`/`ranges.dat` and `resume_device` from the presence of ticket/`ranges.dat`/`device_id`, are covered by existing issues. Boot-time "cosmetic" marker parses feed display only and are recomputed with keys at unlock.
- C (Filesystem namespace integrity): GAP. Two root causes:
  - The data directory's owner and mode are never checked. Already filed as `walletd-accepts-datadir-owned-by-another-user` (Low); cited.
  - New: temporaries are exclusive but predictable (`atomic_write`'s pid+counter suffix), and the creation scratch directory under the shared temp dir is not exclusive. Filed `predictable-atomic-write-temporaries-and-nonexclusive-scratch-dir` (Info; a DoS of the backup gate in a shared folder, fail-closed).
  Symlink refusal on reads and writes, `O_EXCL` 0600 temporaries, and umask independence all hold.
- D (Persisted-record decoders are strict and canonical): mostly closes. Fourteen decoders were checked. Two resolve ambiguity permissively inside authenticated content: the `recovered.marker` height (`std::stoll` accepts negative values, which skip every provenance fallback) and the handoff stage body's Bitcoin map/set decoding (duplicate keys silently keep the first entry). Filed `lenient-decoders-recovered-marker-height-and-stage-maps` (Info, verification gap; no writer produces such input).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified** (candidates for the tree):
- Inside A: `Unreadable is distinguished from Absent at every reader of a record whose absence is permissive`. Closes, with one exception: `load_recovered` uses the boolean `read_file`, which merges Unreadable into Absent. That is the same root cause as the existing issue.
- Inside A: `A present-but-unauthenticated record never falls through to a secondary record whose validity restores the permissive state`. One instance: `recovered.marker` → `origin.fresh`. It is filed already.
- Inside B: `Presence peeks may only restrict; absence peeks that grant (bootstrap, fresh provenance, resume) are each backed by an authenticated or provenance check before any signature`. This holds today only through the downstream checks listed in Step B2.
- Inside C: `Temporaries in shared locations are unpredictable as well as exclusive`. Gap; issue filed.
- Inside C: `Every directory that holds signing state is verified private (owner = euid, no group/other access) before use`. Holds for the installation directory, fails for the data directory (existing issue), and is not attempted for the shared backup folder. That is acceptable because replicas are authenticated and the local state is authoritative.
- Inside D: `Decoders of authenticated content still reject out-of-range values rather than trusting the writer`. Two exceptions; issue filed.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (first part), SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`, `security-properties.md` header and lines 180–232.
- failure-modes.md lines 28–29, 37, 51, 139–141, 160, 216–217, 224, 231, 296, 299, 404, 419, 423, 428–437 (the whole "On-disk signing state is read from a file that is not authentic…" section).
- spec-statements.md: replay-blob decoder strictness (l.167, 479), tx deserialization (l.557), the `wr:cursor` "MUST fail closed" statement (l.349), the file-formats statements on tamper and high-water (l.1389), the at-rest API comment (l.1451–1455), the marker-loader header comment (l.1567).
- Code read in full:
  - core: `atomic_file`, `wallet_mac`, `binding_store`, `recovery_leaves`, `highwater`, `key_manager_store`, `key_manager` (1–120), `xmss_tree`, `recovery_journal`, `vault`, `at_rest` (open/read).
  - walletd: `wallet_recovery_markers`, `wallet_state_files`, `wallet_commitment_store`, `wallet_unlock`, `wallet_restore`, `wallet_signer_setup`, `wallet_vault_store`, `wallet_rpc_vault`, `installation`, `installation_storage`, `installation_record`, `installation_lock.{hpp,cpp}`, `installation_directory`, `handoff_stage`, `handoff_retirement`, `wallet_boot_secrets`.
  - Read in part: `handoff_activation` (1–203), `wallet_replay` (25–70, 220–300), `main.cpp` (78–110, 255–500), `wallet_rpc_setup` (120–175), `handoff_state` (160–180), `wallet_payment_plan` (100–175), `recovery_sign` (60–110), `binding.cpp` (1–40), `keychain_manifest` (deserialize), `wallet_disaster_restore` (presence checks), `installation_recovery` (1–80), `wallet_server` (55–80), `wallet_cli` (ReadCookie), `node/src/ledger/wallet_abi_shim.cpp` (keygen/sign/state load), `node/consensus/xmss_w24.hpp` (`Bds` save/load/advance), `node/src/bitcoin_shell/serialize.h` (map/set Unserialize).
- Prior run logs (research): `2026-12-20-integrity-and-provenance.md` in full; grep of all runs for temp-name, scratch-dir and `stoll` mentions (1422, at-rest-sealing-children, process-exclusion…, vault-union…, owner-path-and-write-ahead…).

## Argument summary

### A — Authentication failure is treated as tampering, not absence

**Claim (strongest reading).** Adversaries are a co-resident user, crash or corruption, and a supplier of altered files. For every record or marker that is authenticated (MAC, AEAD, or hash-pinned), the case where the file is present but cannot be read, verified or decoded must not produce the state the wallet would be in if the file were absent, whenever that absent state is more permissive. "More permissive" means one of: fewer bindings, a lower cursor or floor, fresh provenance, no fence, more authority, or a weaker tier. The dependent operation must be blocked, or the wallet must move to an equally or more restrictive state.

**Primitive layer.** `read_file_status` (`atomic_file.cpp:117-137`) returns Absent only on `ENOENT`, Unreadable on any other `open` failure (including `ELOOP` from `O_NOFOLLOW`), and throws on a `read` error such as `EISDIR`. `read_file` (`:140-142`) collapses Absent and Unreadable into `false`. Every reader that uses the boolean form therefore has to be checked for what `false` means.

**Every authenticated reader, its failure handling, and the verdict:**

| Record | Reader | Absent → | Unreadable / MAC / magic / decode → | Verdict |
|---|---|---|---|---|
| `bindings.dat` | `BindOnceSigner::load` binding_store.cpp:423-458 | empty map | throw (each case) | holds |
| `bindings.dat` (restore classification) | `binding_store_seed_matches` :54-69 | Absent | Unreadable → `read_error` refuses import; Foreign (MAC bad and plaintext fp ≠) → `failed`, wipe possible only with operator `overwrite=true` and `seed.fp` mismatch (wallet_restore.cpp:142-179) | holds (operator-armed; ends in Tier-2 restore path) |
| `keys/tree*` | `KeyManager::read_tree` key_manager_store.cpp:50-97 | fresh leaf-0 tree (see existing `absent-tree-cursor-and-highwater-read-as-first-use`) | throw | holds (absence handled elsewhere) |
| `keys/keychain` | `open_keychain` :147-212 | create | throw | holds; regenerated keychain → `fresh_keygen` → `provenance_unknown` unless a valid creation sentinel and creation state (wallet_unlock.cpp:156-186) |
| `keys/highwater` | `highwater_load` highwater.cpp:116-137 | nullopt | throw | holds; `trusted_highwater_present` maps throw → false, which *arms* the lost-freeze (wallet_recovery_markers.cpp:76-105): restrictive |
| `keys/ranges.dat` | `load_ranges` wallet_state_files.cpp:115-143 | false (then `previously_claimed` / cursor checks throw if history exists, wallet_signer_setup.cpp:127-132) | throw | holds |
| `keys/ranges.dat` (handoff) | `durable_ranges_match` :101-107 | false → `HANDOFF_SOURCE_INCOMPLETE` (handoff_state.cpp:171) | false → same | holds |
| `used.dat`, `invoices.dat` | `read_set` wallet_commitment_store.cpp:29-58 | {} | throw | holds |
| `device.ticket` | `read_record` installation_storage.cpp:30-42 | nullopt | throw (also non-regular) | holds |
| installation record | `read_installation_record` installation_record.cpp:196-232 + `network_record` shape | create (Unclaimed) | throw | holds |
| recovery head | `RecoveryJournal::read` recovery_journal.cpp:83-104 | `unverified()` throw (only `initialize` creates) | throw | holds |
| journal store `.next` | `file_hash` :52-60 | nullopt (compared to head) | throw | holds |
| missing head path | `existing_recovery_head` installation_recovery.cpp | no journal → `recovery_use()` = Unverified → new recovery signing refused (recovery_sign.cpp:77-85) | n/a | holds |
| own vault replica | `read_own_vault` wallet_vault_store.cpp:91-102 | nullopt → `configured signing-range vault is missing` throw if `previously_claimed && !new_writer` (wallet_signer_setup.cpp:311-313); `refresh_signing_replicas` throws (:149-158) | throw | holds |
| predecessor replicas (reclaim) | `read_own_vault` | skipped (see existing `sole-device-reclaim-ignores-foreign-writer-replicas…`) | throw → reclaim fails | holds for failure; absence is the existing issue |
| imported vault blob | `import_vault` :246-249 | n/a | RPC error | holds |
| `handoff.stage` | `read_stage` + `open_staged_handoff` handoff_stage.cpp:53-93 | "no saved transfer" refusal | throw | holds |
| activation authority | `verify_handoff_authority` handoff_retirement.cpp:25-39 | n/a | false → `HANDOFF_AUTHORITY_INVALID` | holds |
| `fence.applied` | `load_fence_applied` wallet_recovery_markers.cpp:411-427 | not applied | not applied (log) | holds (restrictive: wallet_spend.cpp:30, wallet_scan.cpp:123) |
| `vault.synced` | `load_vault_synced` :373-409 | Tier-2 | Unreadable/shape → throw; MAC → Tier-2 | holds |
| `vault.fresh` | `load_vault_fresh` :128-146 | sync height unchanged | ignored | holds vacuously: freshness gates nothing that can sign (`usable_ranges` empty unless `has_sole_whole_tree`, whose freshness returns true; wallet_signer_setup.cpp:48-58, 346-360) |
| `origin.fresh` | `resolve_no_restore_marker` :311-328 | `provenance_unknown` | `provenance_unknown` | holds |
| `origin.fresh.pending` (CRTD) | `wallet_unlock.cpp:156-186`, `persist_origin_fresh` :289-305 | no fresh provenance | "planted" → `provenance_unknown`; no `origin.fresh` written | holds |
| **`recovered.marker`** | `load_recovered` :330-371 | fall through to `restore.pending` / `origin.fresh` | **same fall-through** (MAC, magic, network, `stoll` failure, *and* Unreadable via boolean `read_file`) | **gap: existing issue `recovered-marker-auth-failure-treated-as-absent`** |
| `backup.pending` | `backup_pending` :154-161 | false | false → twin sweeps allowed | outside the property (fresh bind-once signatures; parent's note) |
| `seed.enc` | `at_rest_read` at_rest.cpp:170-175 | nullopt | nullopt | holds for the property: unlock fails; restore treats `sealed_match` as unknown, and wiping still needs `overwrite` |
| `history.dat` | `load_outbound` | ignored | ignored | outside the property |

**Failure-mode cross-check.** FM 430 (auth failure → absent) and FM 433 (single null result): `recovered.marker` only. FM 160 (high-water treated as absent): closed. FM 423 / 432 (unknown version → absent): every magic mismatch above throws or resolves restrictively, except `recovered.marker`.

**Variant noted (not re-filed).** `load_recovered` reads with the boolean `read_file`. A `recovered.marker` that is a symlink, or that returns `EACCES`, is silently treated as absent with no log line, unlike the MAC-failure case. Its `restore.pending` probe uses `std::filesystem::exists(p, ec)`, which follows symlinks and returns false on error. That contrasts with `has_state_file` (lstat, fail-closed), which `has_restore_history_gap` uses for the same sentinel (guide §10 sibling divergence). Both belong under the existing issue's root cause: the recommendation there (treat any present-but-invalid marker as `provenance_unknown`) fixes them.

**Test to settle A.** Corrupt each file in the table in turn: flip one byte, replace it with a symlink, `chmod 000`. Unlock, then assert either an unlock failure or `provenance_unknown`/Tier-2. Expected: everything matches except the `recovered.marker` rows together with a valid bound `origin.fresh`.

### B — Authority decisions use authenticated records only

**Claim.** No decision that grants or widens signing, restore or authority may depend on an input an adversary or corruption could alter without the seed: a tag or magic byte read before authentication, file existence, a plaintext identifier, or a self-checksummed manifest. Peeks may restrict, or choose which authenticated check runs.

**Every unauthenticated input and the direction it can push:**

1. `has_ticket_tag` (installation.cpp:94-107). Used in `restore_from_mnemonic` (refuse, wallet_restore.cpp:98-107) and in locked `replay_payments` (refuse, wallet_replay.cpp:235). A damaged tag removes a refusal. Authority is still decided from `read_ticket` (MAC, exact size, role ≤ recovery) in `register_wallet_device` and `active_network_record`. A recovery ticket throws `RECOVERY_ONLY` (installation_storage.cpp:135-136). **Restrict-only.**
2. Stage magic (`open_staged_handoff` handoff_stage.cpp:69-71). It selects the AAD (`RECOVERY_MAGIC` vs `MAGIC`), and a flipped magic fails AEAD. **Selects check.**
3. Vault magic (`Vault::scope_match` vault.cpp:306-318). `SPCVAULF` gives Indeterminate, and `Vault::open` requires Matching. **Restrict-only.**
4. Seed role byte (`M/H/R/S`). Inside AEAD. Authenticated.
5. Installation record legacy magic `SPCINST1`. Inside MAC, sets `known_history=false`, which is restrictive per `require_account`.
6. **Bootstrap on absence** (`register_wallet_device` installation.cpp:248-266). `Assigned` (primary) is granted when four things hold: the record is absent or Unclaimed (authenticated or absent), the ticket is absent (authenticated absence: `read_record` returns nullopt only on `not_found`), and both `keys/device_id` and `keys/ranges.dat` are absent (lstat peeks). Absence cannot be authenticated, so the permissive branch rests on downstream checks:
   - `build_bind_signer` throws if `bindings.dat` or `vault.synced` exist without a vault (`previously_claimed`, wallet_signer_setup.cpp:223, 311-313);
   - it throws if any allocated tree has a cursor > 0 with no ranges (:129-132);
   - a regenerated keychain sets `provenance_unknown` unless an authentic creation sentinel *and* `datadir_in_creation_state` hold (wallet_unlock.cpp:156-186);
   - a copied full datadir carries the original writer's ranges, so `ensure_sole_device_ranges` refuses ("NO SIGNING AUTHORITY").
   The residual cases are filed: `sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation`, `unscoped-creation-sentinel-grants-fresh-provenance-on-another-installation`, `vault-model-second-install-guard-has-no-cross-host-counterpart`. **Backed downstream; residual cited.**
7. **`resume_device`** (wallet_restore.cpp:150-155). It skips the `sole_device` confirmation and the `restore.pending` / `recovered.marker` arming. Its inputs are: the presence of `device.ticket`, `ranges.dat` or `device_id` (unauthenticated; `device.ticket` is not even in `check_record`'s list), plus `state.verified` (some MAC-valid record of this seed, of any type). The authority itself is then decided by `register_wallet_device` from the authenticated ticket and record (`Open` mode cannot reclaim), and provenance is decided from authenticated markers. Only the confirmation prompt and the Tier marker depend on the peek. Cited: `restore-local-state-check-accepts-any-mac-valid-record-regardless-of-type`. **Backed downstream; residual cited.**
8. `seed_fp_matches` (plaintext `keys/seed.fp`). It only prevents deletion of state (wallet_restore.cpp:156-158). A mismatch enables a wipe only behind operator `overwrite=true`. **Restrict-only for authority.**
9. `binding_store_seed_matches` Foreign vs Unreadable, decided from the plaintext fingerprint header when the MAC fails. "Unreadable" refuses outright; "Foreign" permits an operator-armed overwrite (see A). The result is a wipe followed by the Tier-2 restore path, not a grant of authority. Noted under Ambiguities.
10. `keys/device_id` (plaintext). In production `signing_installation()` is never empty (wallet_rpc.hpp:75-77; main.cpp:328), so `w.device_id` always comes from the authenticated identity (wallet_signer_setup.cpp:229-230, 294). The file is only compared for refusal (:296-301), or used to add candidate predecessor replica *paths* whose contents must authenticate (:261-263). **Restrict-only / selects check.**
11. Presence peeks in `build_bind_signer` (`device_id` without `ranges.dat` → throw; `vault.location` → throw; `previously_claimed`), `require_empty_handoff_receiver`, `wallet_disaster_restore` check_directory, `active_network_record` receiver (record `not_found` → refuse). **Restrict-only.**
12. `restore.pending` (unauthenticated `{'1'}`). Present → `provenance_unknown` / `pending_import`. Absent → fall back to authenticated `origin.fresh`. **Restrict-only.**
13. Boot-time cosmetic parses: `load_recovered` and `load_vault_synced` without `km` (main.cpp:360-361; `marker_cosmetic_payload`). They set `recovered_height` / `vault_synced` from unauthenticated bytes. I traced every consumer:
    - At unlock, `build_bind_signer` calls `load_vault_synced` with `km` (wallet_signer_setup.cpp:316) before any use. `load_durable_state` calls `load_recovered` with `km` (wallet_unlock.cpp:278). The legacy boot calls `load_durable_state` too (main.cpp:465).
    - Between `km` being set and `load_durable_state`, the only reader is `persist_origin_fresh` (wallet_unlock.cpp:168). It requires `created_here`, which requires `recovered.marker` to be absent (creation state), so the cosmetic value is −1 there anyway.
    - While locked, the values feed only `getwalletinfo`/balances display, and no signing is possible.
    **Display-only.**
14. `watchonly.dat` (SHA-256 checksum only). It populates the watch set and `pub_active_root` while locked. `pub_active_root` is used as the change owner only when `w.km` is null (wallet_payment_plan.cpp:136-141), i.e. for a locked preview. Signing recomputes change from `km->peek_change()`, and the watch set is reconciled to seed-derivable owners at unlock (wallet_unlock.cpp:139-153). **Display-only.**
15. `pending/*.wire` (unauthenticated, read with `ifstream`, which follows symlinks). Re-broadcast only, after `check_replay_wire` (txid = filename, signatures, domain). No binding, cursor or input release is derived from them. Loose wires are excluded for an unlocked recovery signer. **No authority.**

**Failure-mode cross-check.** FM 428: every instance above is restrict-only, selects a check, or is backed downstream. FM 299 (cached wires): closed (re-broadcast only).

**Test to settle B.** In a fresh installation directory, take a datadir with `bindings.dat` + keychain + trees but no `device.ticket`, `device_id`, `ranges.dat` or vault. Unlock, and assert "configured signing-range vault is missing". Repeat with a vault present, and assert "NO SIGNING AUTHORITY".

### C — Filesystem namespace integrity

**Claim.** The adversary is a co-resident unprivileged user who can create files in shared locations (shared backup folder, system temp dir, and any directory the wallet uses that is not private). For every read and write of signing state and backups:
- (i) a planted symlink at the final path is never followed;
- (ii) a pre-existing file or directory is never adopted as if the wallet had written it;
- (iii) temporaries are exclusive and unpredictable;
- (iv) created files and directories get restrictive modes regardless of the inherited umask;
- (v) by extension, the directories holding authoritative state are private.

**Writes.** Every durable write goes through `atomic_write` (enumerated: at_rest, binding_store, highwater, key_manager_store ×2, recovery_journal ×3, handoff_activation, handoff_stage, installation_lock, installation_record, installation_storage, wallet_payments, recovery markers, wallet_replay, wallet_restore, wallet_server cookie, wallet_signer_setup `device_id`, wallet_state_files, wallet_unlock ×2, wallet_vault_store ×2).
- `O_CREAT|O_EXCL|O_NOFOLLOW`, 0600 explicit: (i) and (iv) hold for files.
- `rename` replaces a symlink rather than following it: (i) holds for the target.
- Name `<path>.tmp.<pid>.<++seq>`, preceded by an unconditional `unlink`: (iii) fails on "unpredictable". In a shared sticky folder, another user's planted temp cannot be unlinked, and the exclusive open fails. Every mandatory backup write (wallet_spend.cpp:173, wallet_replay.cpp:295, wallet_signer_setup.cpp:83/136/333) then fails closed. The result is DoS of all sends. **Filed** `predictable-atomic-write-temporaries-and-nonexclusive-scratch-dir` (Info).
- Lock files (`SigningLease`, `JournalLock`) use `O_CREAT|O_NOFOLLOW` 0600 without `O_EXCL`, inside the private installation directory. A pre-existing lock file is fine.
- Directories:
  - `DirectoryLock` uses `mkdir 0700` plus an `fstat` uid/mode check on the `O_NOFOLLOW` fd: (iv) and (v) hold for the installation directory.
  - Data directory: `create_directories` relies on umask 077, which `main` sets first thing (main.cpp:80), so new directories are independent of the inherited umask. A pre-existing datadir is only symlink-checked on its final component. The `chmod` result is ignored, and owner and mode are never verified. `keys/` and `pending/` are adopted as they exist (a symlinked `keys/` is followed). (v) fails: **cited** `walletd-accepts-datadir-owned-by-another-user` (Low; same root cause, not re-filed).
  - Scratch directory `$TMPDIR/specie-walletd-creation-<pid>-<steady ns>` (wallet_recovery_markers.cpp:184-199). `create_directories` accepts an existing directory or a symlink to one, and the `ec` is ignored. (ii)/(iii) fail. The name is hard to predict, so the impact is creation DoS only; nothing secret is written. **Filed** in the same Info issue.

**Reads.** `read_file_status` uses `O_NOFOLLOW` on the final component, so (i) holds. Readers that also check `symlink_status == regular`: `binding_store_seed_matches`, `read_record`, `read_installation_record`, `read_stage`, `read_own_vault`, `SigningLease`, `check_record`. A planted regular file is never trusted on presence alone (A/B above). The exceptions are unauthenticated files whose content grants nothing (B14, B15). Gaps that are not authority-relevant:
- No `O_NONBLOCK` or `S_ISREG` in `read_file_status`. A FIFO at a state path blocks the reader (FM 437; DoS; parent noted).
- `load_pending_wires`, `load_watchonly` and the CLI/node cookie readers use `std::ifstream`, which follows symlinks.
- A directory at a state path makes `read()` throw `EISDIR`. That fails closed at unlock, but at boot `load_recovered(ctx)` (main.cpp:360) is outside any `try`, so the daemon terminates. Own-datadir DoS only.

**Shared backup folder.** Replica names are `vault-<MAC tag>-<sha256(writer)>.bin`.
- A planted symlink or non-regular file at the own or predecessor path throws (fail closed).
- A planted regular file must authenticate under the vault key and scope.
- A same-scope authentic file from another writer at the own path is the existing `own-vault-replica-writer-identity-not-checked-on-load` (cited).
- Deletion fails closed ("configured signing-range vault is missing").
- Rollback of the replica merges as a union over the authoritative local `bindings.dat`.

**Test to settle C.** (a) As in the filed issue: pre-create the next temp names in a 1777 backup folder and watch `send` fail. (b) Start walletd on a datadir owned by another uid; per the existing issue it should start today.

### D — Persisted-record decoders are strict and canonical

**Claim.** Every decoder of signing-state, vault, journal and package formats must reject trailing bytes, duplicate keys, and out-of-range or non-canonical fields. Where authenticated content is ambiguous, it must not be resolved toward the permissive interpretation. Read in the strongest form, this applies inside authenticated content too, as defense against a buggy, newer or alternate writer.

| Decoder | Trailing | Duplicates | Ranges / canonical | Verdict |
|---|---|---|---|---|
| `ReplayBlob::deserialize` binding_store.cpp:102-188 | rejected | n/a | version, A_MAX on fee/expiry/a_lock/amount, canonical Words, counts ≤ MAX | strict (spec l.167, 479) |
| `read_binding_record` :246-293 | bounded by caller | n/a | flag consistency, count ≤ MAX_INPUTS and = inputs, charge non-zero; slot values unbounded (inside AEAD) | strict enough |
| `read_signing_freezes` :309-338 | caller | rejected | branch ≤ 1, ≤ 2 branches | strict |
| `read_recovery_leaves` recovery_leaves.cpp:49-75 | exact multiple | rejected | branch ≤ 1, non-empty | strict |
| `decode_signing_journal` :361-396 | via leaves | paths rejected | `Path::valid` | strict |
| keychain `open_keychain` :147-212 | rejected | rejected | canonical roots, account match | strict |
| `Bds::load` xmss_w24.hpp:445-548 | rejected | n/a | h/k/leaf_idx/limbs/retain/stack-sum checked; treehash `height`/`next_idx`, stack heights, `completed` byte unchecked | lenient inside AEAD; a bad value gives a wrong auth path, which verify-before-release catches. Noted |
| `highwater_deserialize` highwater.cpp:75-114 | rejected | rejected | `valid_floor` | strict |
| `decode_ranges` + `load_ranges` | rejected (`parse_content` non-writer `p == end`) | writer sequences rejected; range records allowed | network byte, flag ≤ 1, NUL-terminated dir, `RangeRecord::valid` | identical duplicate ranges are harmless (`ranges_conflict` false, merge dedups) |
| `read_set` (used/invoices) | count exact | rejected | — | strict |
| `read_record` (ticket) | exact size | n/a | network, role ≤ recovery | strict |
| `read_installation_record` + `network_record` | inventory exact | ordered (rejects dups) | per-state exact sizes, `known_history` ≤ 1 | strict |
| `RecoveryJournal::read` | exact | n/a | fields ≤ 2 | strict |
| `Vault` `parse_content` (writer) | via leaves | bindings rejected; pending_allocs and ranges allowed | pending leaf = 0, `Path::valid`, scan checkpoint consistency, sequence ≠ 0 | duplicates harmless (merge dedups) |
| `deserialize_manifest` (watch-only) | exact | paths rejected | canonical, change ≤ 1 | strict (display only) |
| markers | MAC'd frame | — | `vault.synced` `from_chars` full; `fence.applied` exact; `origin.fresh` exact size; **`recovered.marker` `std::stoll`** (negative, whitespace, trailing accepted); `vault.fresh` `strtoll` (trailing accepted); CRTD/BKUP payload unchecked | **gap: negative height → Tier 0, skipping `restore.pending`/`origin.fresh`** |
| **handoff stage body** handoff_stage.cpp:88-91 | journal tail exact | **maps/sets via Bitcoin `Unserialize`: duplicate key → first wins, silently** (serialize.h:968-979) | CompactSize canonical | **gap: ambiguous floors resolved to first (possibly lower) value** |
| at-rest header | AEAD | — | ops/mem bounds | strict |

The two gaps are filed together as `lenient-decoders-recovered-marker-height-and-stage-maps` (Info): no shipped writer emits such input, and both sit inside authenticated content. FM 231, 296 and 436 are otherwise closed.

**Tests to settle D.** These are the two unit tests in the issue: a negative `recovered.marker` plus `restore.pending` should give `provenance_unknown`; a duplicate `hw` key in a sealed stage should make `open_staged_handoff` throw.

## Issues filed

- `/workspace/audits/wallet-onetime-key/issues/plausible/predictable-atomic-write-temporaries-and-nonexclusive-scratch-dir.md` (Info; C)
- `/workspace/audits/wallet-onetime-key/issues/plausible/lenient-decoders-recovered-marker-height-and-stage-maps.md` (Info; D)

Cited, not re-filed:
- `recovered-marker-auth-failure-treated-as-absent` (A; plus the Unreadable variant)
- `walletd-accepts-datadir-owned-by-another-user` (C)
- `own-vault-replica-writer-identity-not-checked-on-load` (C)
- `restore-local-state-check-accepts-any-mac-valid-record-regardless-of-type` (B7)
- `sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation` (B6)
- `unscoped-creation-sentinel-grants-fresh-provenance-on-another-installation` (B6)
- `absent-tree-cursor-and-highwater-read-as-first-use` (A)
- `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf` (unauthenticated BDS state load)

## Unanchored findings

None.

## Out-of-batch findings (in scope of the main property, other nodes; not filed)

- Credential readers (`ReadCookie` in wallet_cli.cpp:261-271, the node cookie in node_rpc_transport.cpp:37-40) use `std::ifstream`, which follows symlinks, with no owner or mode check. This belongs to the "Credential files cannot be pre-created or substituted" node (unticked). walletd's own cookie write uses `atomic_write` (wallet_server.cpp:72), so it inherits the predictable-temp DoS only inside the datadir.
- `has_ticket_tag` refusals can be bypassed by a damaged tag in a locked replay, re-broadcasting a recovery receiver's inherited loose wires. These are existing signatures only (the parent noted this).

## Out-of-scope observations (do not violate the main property; not filed)

- An unauthenticated `backup.pending` reads as "no backup pending", which enables unattended twin sweeps (parent noted).
- A `history.dat` that fails its MAC is ignored.
- `createwallet` over RPC does not call `datadir_has_history` (unlike the `--passphrase` boot path, main.cpp:385). Sealing a new seed over a foreign datadir makes the next unlock fail closed on the foreign `bindings.dat` MAC. Liveness only.
- `datadir_has_history_excluding_creation` uses `std::filesystem::exists(p, ec)`, which follows symlinks and is false on error, while `has_state_file` / `datadir_in_creation_state` use lstat and are fail-closed. A dangling symlink at a history path lets boot seal a new seed over it. Liveness only, as above.

## Items to add to enumeration lists

- **To `security-properties.md`** (under "Filesystem namespace integrity"):
  - `Temporaries in shared locations are unpredictable as well as exclusive, and a pre-existing temporary or scratch directory is never adopted`.
  - `Every directory holding authoritative signing state (installation directory, data directory and its keys/ and pending/ subdirectories) is verified owner-only before it is read or written`. The second already exists as the parent run's suggestion; repeated because C cannot close without it.
- **To `security-properties.md`** (under "Persisted-record decoders…"): `Decoders of authenticated content still reject out-of-range values and duplicate keys rather than trusting the writer (markers, package maps, BDS state)`.
- **To `failure-modes.md`**:
  - `Temporary names derived from pid and a counter in a shared folder let another user pre-create the next temporary, so every mandatory backup write fails (DoS of the release gate)`.
  - `Inherited serialization helpers (Bitcoin std::map/std::set Unserialize) silently collapse duplicate keys (first wins) inside wallet package formats`.
  - `A marker payload parsed with a lenient integer parser (stoll/strtoll) accepts a negative or sentinel value that maps to the permissive "absent" state while skipping the absent-path checks`.
  - `A boolean read helper merges Unreadable into Absent at a reader whose absence is permissive (recovered.marker)`.
- **To `code-locations.md`**:
  - `wallet/core/src/atomic_file.cpp: atomic_write` (temp naming, pre-unlink);
  - `wallet/walletd/src/wallet_recovery_markers.cpp: write_marker_under_seed (scratch dir), load_recovered (stoll), datadir_has_history_excluding_creation (exists vs lstat)`;
  - `wallet/walletd/src/handoff_stage.cpp: open_staged_handoff (Bitcoin-serializer body decode)`;
  - `node/src/bitcoin_shell/serialize.h: Unserialize(std::map/std::set)` (used by the wallet package decoder);
  - `node/consensus/xmss_w24.hpp: Bds::load`;
  - `wallet/walletd/src/wallet_boot_secrets.cpp: read_passphrase_file` (the reference pattern for private-file reads).
- **To `spec-statements.md`**: none found. Neither the wallet spec nor the file-formats doc states a filesystem or temp-file rule. The sub-property C rests on the audit's threat model, not on a spec statement. Recording that absence here.

## Missing from targets

Nothing needed. libsodium (`crypto_auth`, XChaCha20-Poly1305, `crypto_generichash`, `crypto_pwhash`) is relied on as documented and is already listed in `missing.md`.

## Ambiguities / uncertainties

- C's "shared backup folders" is read here as "a folder other local users can write to". For cloud-sync folders under the user's home, the predictable-temp issue does not apply.
- `binding_store_seed_matches` lets a plaintext fingerprint header decide between "refuse import" and "allow an operator-armed overwrite". I judged this not to be an authority decision, because the result is a wipe followed by the Tier-2 restore path that requires a recovery scan. A reviewer who reads "restore decision" (B) more broadly may want it filed as Info.
- Severity of the temp-name DoS: I chose Info because every effect is fail-closed and recoverable by reconfiguring. A reviewer weighting "sends blocked indefinitely by a co-resident user" more heavily could argue for Low.
