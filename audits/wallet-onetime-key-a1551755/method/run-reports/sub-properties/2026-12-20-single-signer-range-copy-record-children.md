# Sub-property Audit Run: children of "Single active ordinary signer per seed" (range claims, conflict freezes, copy protection, record monotonicity)

**Batch**: `security-properties.md` lines 73-76 (children of line 71, "Single active ordinary signer per seed")

**Items audited**:
- A (Foreign or partial range claims never become authority): the argument closes for unlock, import, handoff and self-claim. It has a gap in Tier-2 reclaim, which checks foreign claims only in predecessor writers' replicas, not in other writers' replicas in the configured backup folder. Filed `sole-device-reclaim-ignores-foreign-writer-replicas-in-backup-folder` (Low).
- B (Range-overlap and conflict alarms freeze durably): the argument closes. The freeze is stored three times (bindings.dat signer freezes, conflicting records in `ranges.dat` from which the freeze is recomputed, and the vault `freezes.branches`), so it survives a restart and a rollback of any single location. There is no code path that clears it and nothing trims intervals. Gap: the receiver's predecessor-claim stripping drops an overlapping foreign record with no alarm and no age bound. Filed `handoff-receiver-drops-predecessor-range-claims-without-age-bound` (Info). The replay-metadata abort is already filed (`vault-merge-aborts-union-on-replay-metadata-mismatch`).
- C (Copy protection of signing directories): the argument closes for copies that carry `keys/device.ticket`, `keys/device_id` or `keys/ranges.dat`, for prepared or activated receivers, and for loss of the OS-account record (all fail closed as `Closed`). The remaining gap is the already-filed `sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation`. A crash-window variant of it is noted below and not filed separately.
- D (Ownership and installation records are immutable or monotone): the argument closes in-process. The record moves only forward through its state machine under `DirectoryLock` with compare-and-swap admission. Tickets, `ranges.dat` and vault writers are seed-MAC'd, ranges and sequences only grow, and file substitution of tickets or ranges fails closed. The gap is a rollback of the OS-account record, which revives superseded tickets. That is already filed as `handoff-retirement-recorded-only-in-installation-record`; this run adds a reclaim variant to it (below), not filed separately.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Self-claim happens only on genuinely empty range state` — holds (previously-claimed evidence, cursor check, own-vault merge before the check). Fragility noted: the installation record's account inventory, the one piece of evidence outside the datadir, is not consulted.
- Inside A: `Tier-2 reclaim refuses when any foreign writer claim exists in recorded state the wallet can read` — gap (issue filed).
- Inside A: `Receiver-side predecessor-claim exception is bounded to pre-retirement snapshots` — gap (Info issue filed; it bears mainly on B).
- Inside B: `Freeze evidence is stored redundantly so a rollback of one location cannot clear it` — holds (three locations).
- Inside B: `No path clears a branch or owner freeze` — holds (only the seed-replacing restore clears in-memory `w.frozen_branches`, and it also deletes that seed's state).
- Inside C: `Copy recognition binds to state outside the datadir (record salt) and to directory identity` — holds, within the documented limits (whole-account clone or rollback, in-place rollback).
- Inside C: `A directory with no prior identity bootstraps only on a genuinely new installation and genuinely new datadir` — gap, already filed (sealed-seed copy).
- Inside D: `Superseding transitions (retire, reclaim salt rotation) survive rollback of the OS-account record` — gap, already filed for retirement; reclaim variant noted.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE, TARGET.md, `missing.md`.
- `security-properties.md` header and lines 55-90.
- `failure-modes.md` sections at lines 42-55 (mutable ownership records: copy detection, range trims and upgrades, leases), 201-265 (handoff, passive import and merge, restore), 415-438 (concurrency, migration, on-disk authenticity).
- `spec-statements.md`: `#ws-snapshot-writer-auth-sequence`, `#ws-installation-network-binding`, `#ws-copy-protection`, `#ws-single-signer-whole-tree`, `#ws-sole-ownership-verification`, `#ws-range-overlap-alarm`, `#ws-wr-restore-path3-tier2`, scenarios 2, 3 and 8, `#vm-*` model invariants (passive copy, freeze sticky, self-claim durable, conflict definition), `#ff-keychain-highwater-ranges`, `#ff-installation-seed-record`, `#ff-device-ticket-recovery-head`, `#ff-writer-*`, `#ff-vault-folder-scope-tag`, `#rt-copied-directory-transfer-required`, `#rt-three-paths-handoff-disaster-sole`, `#rt-installation-check-limits`.
- Code read in full or in the relevant spans:
  - walletd: `wallet_signer_setup.cpp` (all), `installation.cpp` (all), `installation_storage.cpp` and `.hpp` (all), `installation_directory.cpp`, `installation_lock.cpp` and `.hpp`, `wallet_vault_store.cpp` (all), `wallet_state_files.cpp` (all), `wallet_restore.cpp` (all), `wallet_unlock.cpp:90-215`, `main.cpp:310-470`, `wallet_rpc_setup.cpp` (`createwallet`), `wallet_recovery_markers.cpp` (`declare_wallet_creation`), `wallet_rpc_vault.cpp` (`vaultimport`), `handoff_activation.cpp:100-200`.
  - walletcore: `leaf_cursor.cpp` (all), `vault.cpp` (content codec, `encode_ranges` and `decode_ranges`, `merge`), `binding.cpp:85-190`, `binding_sign.cpp:56-150`, `binding_store.cpp:395-461`.
- Earlier run logs and issues were read for orientation only: their headers, plus the `predecessor` grep.

## Argument summary

### A — Foreign or partial range claims never become authority

**Claim (strongest reading).** An ordinary installation gets non-empty `usable_ranges` (the only input to `next_leaf_for` for ordinary and end-of-life signing) only when every range record it knows of is a whole-tree `[0, 2^16)` claim by its own writer ID on both branches. No path changes a foreign or partial record into that form, and no path adopts authority while a foreign or partial claim exists in state the wallet can read. Adversary: a second installation, a stale or foreign backup, crash or loss of local files, and user mistakes (copy, restore, import).

1. **Single gate.** Every ordinary and EOL signature reserves its leaf through `BindOnceSigner::next_leaf_for` (`binding_sign.cpp:44,84`). That calls `ranges_for_()`, which walletd installs as `usable_ranges(w)` (`wallet_signer_setup.cpp:344`). `usable_ranges` returns `{}` unless `has_sole_whole_tree` holds (`:35-59`). `has_sole_whole_tree` fails on *any* record that is not `device_id == w.device_id && [0, LEAF_CAPACITY)`, and requires both branches. If `{}` is returned, `effective_ranges` is empty, `range_for` throws `NoLeafRange` (`binding.cpp:160-166`). Recovery signing is a separate path (`recovery_destination_` refuses ordinary signing). The missing-`set_device` default is already filed (`unenrolled-bind-once-signer-defaults-to-whole-tree`).
2. **What `w.device_id` is anchored to.** In production an installation always exists (`main.cpp:327-333`, fatal otherwise). So `w.device_id = identity.range_owner` (Reclaimed record bytes, MAC'd) or `identity.id` (ticket ID, MAC'd ticket matched to the record's primary) (`wallet_signer_setup.cpp:294`). The plaintext `keys/device_id` is only compared, and a mismatch on a primary refuses (`:295-301`).
3. **Self-claim only on empty state.** The only code that creates whole-tree records is in three places: `ensure_sole_device_ranges` (`:94-138`), handoff `materialize` (`handoff_activation.cpp:144`), and the reclaim `range_owner` adoption. `ensure_sole_device_ranges` refuses if any branch is frozen. It returns `false` (no claim) if `w.ranges` is non-empty and not sole. It throws if `previously_claimed` (non-empty ranges, writer sequences, `device_id`, bindings or `vault.synced`) or if any allocated tree has a non-zero cursor. It runs *after* the own and predecessor vaults are merged (`:318-325`), so claims held only in the vault are seen. Missing `ranges.dat` next to an existing `device_id` throws (`:218-219`). An unreadable, unauthenticated or wrong-network `ranges.dat` throws (`wallet_state_files.cpp:123-140`). An unreadable or unauthenticated own vault throws (`wallet_vault_store.cpp:91-102`). A missing own vault on a previously claimed, non-new-writer wallet throws (`:311-313`).
4. **Imports never upgrade.** `Vault::merge` only *appends* incoming records that are not already held. It never edits or removes existing ones (`vault.cpp:401-434`). Foreign records therefore only make `has_sole_whole_tree` fail. Passive import does not touch the installation record or the ticket.
5. **Handoff.** The source must hold sole whole-tree ranges (`require_source_ranges`, `with_handoff_source`). The receiver must be empty and gets whole-tree records under its own prepared ID (`materialize`).
6. **Reclaim (gap).** `check_owner` requires every record in `w.ranges`, the own replica and *predecessor* replicas to be whole-tree for one owner, then adopts that owner (`:274-293`). The predecessor set comes only from IDs already named in local state (`:256-264`). Replicas of other writers in the configured folder (`replica_prefix` + `sha256(writer)`) are never listed or read. A foreign writer that is actually active and backs up to the same folder is therefore invisible to the "no foreign claims" check that the spec requires before Tier-2. **Filed** `sole-device-reclaim-ignores-foreign-writer-replicas-in-backup-folder` (Low).
   - Confirm or rule out: walletd test with two installation fixtures sharing a vault folder, handoff A → B, copy of A's pre-handoff datadir on a third fixture, `importmnemonic sole_device=true`. Expected `SOLE_DEVICE_CONFLICT`. Predicted: success.
7. **Fragility (not filed).** `previously_claimed` uses only datadir evidence. The installation record's account inventory (`record.accounts` holds `(account, ticket)` after the first successful `build_bind_signer`, via `admit_signing_account`) proves that this ticket has signed before, but it is not consulted. Suppose a selective loss wipes `ranges.dat`, `device_id`, the tree files, `bindings.dat`, `vault.synced` and the own vault, while `device.ticket` survives. The primary then self-claims afresh with only `keys/highwater` as its floor. No realistic loss pattern was found that keeps exactly the ticket. This is close to the filed `absent-tree-cursor-and-highwater-read-as-first-use`. Fault injection to confirm: delete exactly that file set on a primary and unlock.

### B — Range-overlap and conflict alarms freeze durably

**Claim.** Any partial overlap between different writers, or any non-identical overlap within one writer, whether found in local `ranges.dat`, the own or predecessor replicas at unlock, or a `vaultimport`, (i) freezes ordinary signing on that branch, (ii) is recorded so that it survives a restart and a rollback of any single storage location, (iii) is surfaced, and (iv) keeps the conflicting records (no trimming).

1. **Conflict definition** (`leaf_cursor.cpp:101-111`) matches the model `#vm-conflict-definition` exactly: same device means non-identical overlap; different devices means overlap not strictly nested. Identical intervals from two device IDs count as a conflict, so a second whole-tree writer always freezes.
2. **Detection points.** `Vault::merge` compares every incoming record against the existing records *and* the incoming records already appended (`vault.cpp:403-418`), so conflicts inside one snapshot are caught. Local-only conflicts are recomputed on every call by `frozen_branches_of` (`wallet_signer_setup.cpp:21-29`), pairwise over `w.ranges`.
3. **Freeze effect.** `frozen_branches_of` takes the union of signer freezes, `w.frozen_branches` and recomputed conflicts. `usable_ranges` drops frozen branches. `require_unfrozen` throws `NoLeafRange` on a signer-frozen branch (`binding.cpp:140-149`) and is called from `next_leaf_for`, `bind_and_sign`, `resign` and the recovery paths. `ensure_sole_device_ranges` refuses to self-claim over any frozen branch.
4. **Durability (three locations).**
   - (a) `merge_and_freeze` calls `signer->freeze_conflicts(local.freezes.branches, …)` (`wallet_vault_store.cpp:117-118`). `Vault::merge` puts the range-conflict branches there (`vault.cpp:452-453`). `freeze_conflicts` persists to `bindings.dat`, and the pending flag blocks signing if the write fails (`binding.cpp:98-111`).
   - (b) The conflicting records are appended to `w.ranges` and written with `store_ranges` (import: `save_range_assignment`, which locks the wallet on failure, `wallet_vault_store.cpp:284-287`; unlock: `load_own_vault`, `:140-143`), so (2) recomputes the freeze from `ranges.dat`.
   - (c) Every vault snapshot carries `freezes.branches ∪ frozen_branches_of(w)` (`seal_writer_snapshot`, `:51-53`). At unlock, `load_own_vault` merges incoming freezes back into the signer.
   - Rolling back any single one of `bindings.dat`, `ranges.dat` or the vault replica leaves the freeze in place. If all three are in the datadir (default `vault.bin`) and the whole datadir is rolled back, that is the filed `in-place-datadir-rollback-undetected-with-default-vault`.
   - The `VaultReplayConflict` path freezes and persists the range-conflict branches (`vault.cpp:423-429`, `wallet_vault_store.cpp:123-128`) but does not keep the incoming records. That falls under the filed `vault-merge-aborts-union-on-replay-metadata-mismatch`. Variant noted: a non-conflicting foreign nested claim in such a snapshot is also dropped. Signing on the branch stays frozen.
5. **No clearing path.** A grep for writes to freeze state finds only `wallet_restore.cpp:263` (seed-replacing restore, which also deletes that seed's `bindings.dat` and `ranges.dat`) and the load in `binding_store.cpp:456`.
6. **No trimming.** `usable_after_conflicts` (which drops records) has no production caller. `effective_ranges` trims only at nested grants of *other* devices, and only for the read-side computation.
7. **Gap (Info filed).** `import_vault` deletes all incoming ranges when the writer is the handoff predecessor and all its claims are whole-tree (`wallet_vault_store.cpp:250-258`), with no bound on the snapshot's sequence. The receiver never records the predecessor's last sequence (`handoff_activation.cpp:144-146`). A post-retirement snapshot from a revived source therefore loses its overlapping claims with no alarm. **Filed** `handoff-receiver-drops-predecessor-range-claims-without-age-bound` (Info).
   - Confirm: after handoff, export a newer snapshot under the predecessor writer ID and `vaultimport` it on the receiver. Expect `range_conflicts == 0`.

### C — Copy protection of signing directories

**Claim.** For any data directory D opened on installation I (OS-account record outside D): if D is a copy, a move or a restore of a directory registered elsewhere, or an unactivated receiver, ordinary signing is refused, and nothing in D alone can make D a fresh whole-tree signer.

1. **State outside D.** The record lives in `getpwuid(geteuid())->pw_dir/.specie-wallet-installation` (`installation_directory.cpp`), not `$HOME`. `require_separate_installation` refuses an installation directory inside D (`installation_storage.cpp:153-157`). `DirectoryLock` enforces owner-only mode 0700 with `O_NOFOLLOW` and an exclusive `flock`.
2. **Placement binding.** A ticket is valid for D only if `ticket.placement == sha256(record salt ‖ canonical(D) ‖ st_dev/st_ino)` (`installation_storage.cpp:111-120`), and is primary only if its ID equals the record's primary (`installation.cpp:267-268`). Both files are seed-MAC'd, so a non-seed-holder cannot forge either.
3. **Cases.**
   - Copy with ticket, on a new installation: a new record with a random salt means a placement mismatch. The ticket exists, so bootstrap is false. A new non-bootstrap ticket is written and the record becomes `Closed`. `build_bind_signer` throws `DEVICE_TRANSFER_REQUIRED` (`wallet_signer_setup.cpp:302-307`).
   - Copy on the same installation: a different path or inode means a mismatch. The record is not `Unclaimed`, so the result is non-primary.
   - Copy with the ticket deleted but `device_id` or `ranges.dat` kept: bootstrap requires both to be absent (`installation.cpp:251-253`).
   - Copy with all three deleted but history kept: `previously_claimed` and the own-vault foreign ranges or missing-vault checks refuse (A.3).
   - Record lost or OS reinstalled: the new salt makes the existing ticket mismatch, so `Closed` and fail closed.
   - Prepared or activated receiver copied: a receiver ticket without a record throws (`installation_storage.cpp:137-141`). With a record, the placement pin is required (`installation.cpp:165-171, 230-235`).
   - `Closed` becomes primary only through `finish_wallet_reclaim` (Tier 2, sibling line 79).
4. **Gap (already filed).** A directory with only `seed.enc` (no ticket, `device_id` or `ranges.dat`) on a new installation bootstraps as primary: `sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation`.
   - Variant for that issue: if the createwallet RPC is interrupted after `at_rest_write` and before `wallet_unlock` completes (`wallet_rpc_setup.cpp:146-155`), the directory holds `seed.enc` plus an *authentic* `created.pending`. A copy opened on another installation then gets `created_here`, which means fresh provenance and no rescan requirement. So that issue's suggested fix ("do not bootstrap without a valid `created.pending`") would not cover this window.
   - `--seed-hex` on a fresh datadir behaves the same way but is restricted to regtest (`main.cpp:224-228`), so it is not a production finding.
5. **Documented limits.** Cloning or rolling back the whole OS account, VM clones, and in-place directory rollback with the same inode (`#rt-installation-check-limits`; filed `in-place-datadir-rollback-undetected-with-default-vault`). Network filesystems: filed `datadir-exclusion-and-durability-unchecked-on-network-filesystems`.

### D — Ownership and installation records are immutable or monotone

**Claim.** No RPC, import, reclaim or file substitution can rewrite the installation record, ticket, writer identity or range records so as to give a second installation authority overlapping a still-active one.

1. **Installation record.**
   - Every write happens under `DirectoryLock`, through `record.save` (MAC'd, `atomic_write`).
   - State transitions: Unclaimed → Assigned/Closed (`register`), Unclaimed → AwaitingHandoff → Installing → Activated, Unclaimed → RecoveryOnly, Assigned/Reclaimed/Activated/RecoveryOnly/ActivatedRecovery → Retired, and Assigned/Closed/Reclaimed → Reclaimed (reclaim only; `active_network_record` refuses RecoveryOnly, Retired, Awaiting/Installing and non-receiver Activated, `installation_storage.cpp:130-152`).
   - No path returns a record to Unclaimed. `network_record` creates one only when the file is `not_found`, and any other read failure throws (`read_installation_record`).
   - Account admission is compare-and-swap on the record hash (`installation_lock.cpp:37-53`).
2. **Tickets.** These are written only by `register_wallet_device` (a fresh random ID for an unrecognised directory), `prepare_wallet_handoff`, `finish_wallet_reclaim` and recovery preparation, all under the lock. A substituted older authentic ticket fails placement after the salt rotation of a reclaim, or meets a Retired record.
3. **Writer identity.**
   - The writer is derived from the authenticated record or ticket (A.2).
   - Vault writer sequences only rise (`remember_writer`, `wallet_vault_store.cpp:28-38`).
   - An imported snapshot claiming our own writer ID can add only records that cause conflicts, which freeze.
   - Arbitrary vaults can be minted only with the seed-derived vault key, which means a seed holder who could already steal funds.
4. **Range records.**
   - These only grow: merge appends, `load_own_vault` and `import_vault` store only on growth, and `materialize` writes to an empty receiver.
   - The only removal is the seed-replacing restore, which needs an unmatched seed and `sole_device` to sign afterwards.
   - A substituted foreign or older `ranges.dat` (MAC'd per account) at worst loses records. Those records come back from the vault, or the substituted ones conflict and freeze.
5. **Gap (already filed): record rollback.** The record is the only place that holds retirement and salt rotation. Restoring an older authentic record from a home-directory backup revives superseded tickets. Retirement: `handoff-retirement-recorded-only-in-installation-record`.
   - **Reclaim variant (reference, not filed):** directory D1 is primary, the user reclaims into D2 on the same installation (salt rotated, D1 retired), then the record is rolled back. D1's old ticket matches placement again, so D1 is primary at its old cursors, while D2's ticket now mismatches and D2 is refused. D2's confirmed spends raise D1's floor, because the range owner is preserved, but D2's unconfirmed signatures above D1's cursor do not. Same root cause, same fix (an anti-rollback marker for superseding transitions outside the record, or in each datadir).
   - Confirm: reclaim on a fixture installation, restore the pre-reclaim record bytes, unlock D1.

## Issues filed
- `/workspace/audits/wallet-onetime-key/issues/plausible/sole-device-reclaim-ignores-foreign-writer-replicas-in-backup-folder.md` (Low, item A)
- `/workspace/audits/wallet-onetime-key/issues/plausible/handoff-receiver-drops-predecessor-range-claims-without-age-bound.md` (Info, item B)

Referenced (not duplicated): `sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation` (C, with a crash-window variant), `handoff-retirement-recorded-only-in-installation-record` (D, with a reclaim variant), `vault-merge-aborts-union-on-replay-metadata-mismatch` (B, ranges-dropped variant), `unenrolled-bind-once-signer-defaults-to-whole-tree` (A.1), `in-place-datadir-rollback-undetected-with-default-vault` (B.4, C.5), `absent-tree-cursor-and-highwater-read-as-first-use` (A.7).

## Unanchored findings
- None.

## Out-of-batch findings
- Tier-2 reclaim (line 79): after reclaim the new installation signs as the *old* writer ID (`range_owner` preserved) while writing its replica under the new ticket's file name (`writer_replica` uses `installation_device->id`, `wallet_vault_store.cpp:86-89`). If the old writer is in fact alive elsewhere, the two share one writer ID. Range-level conflict detection then cannot fire (identical records count as "held"), and neither installation reads the other's replica after reclaim. Detection falls back to binding-digest collisions. This is a design trade-off (keeping immutable claims). It belongs in the line-79 audit.
- Handoff completeness (line 86): the source requires whole-tree ranges, so it has no range conflicts, but the signer's `freezes_.branches` may contain branches frozen through the replay-conflict path. I did not check whether `with_handoff_source` refuses or carries them. The package does carry `journal.freezes` (`handoff_activation.cpp:121`), so this is probably fine.

**Out-of-scope observations**: none.

## Items to add to enumeration lists
- **To `security-properties.md`**: under line 79 (or 73), `Tier-2 reclaim inspects every writer replica for this seed, network and account in the configured backup folder, and refuses on any claim by a writer other than the adopted owner`.
- **To `security-properties.md`**: under line 74, `Predecessor-claim exceptions on a handoff receiver are bounded to snapshots at or before the source's retirement sequence`.
- **To `failure-modes.md`** (under "Range claims are trimmed, upgraded or self-claimed outside the range-integrity rules"): `The foreign-claim check before a reclaim or self-claim reads only replicas of writer IDs already known locally, so an active foreign writer's replica in the shared backup folder is never inspected`.
- **To `failure-modes.md`**: `A deliberate exception that strips a known writer's claims on import (retired handoff predecessor) has no age or sequence bound, so post-retirement evidence of the same writer is silently discarded`.
- **To `failure-modes.md`**: `Whether a wallet was previously claimed is judged only from data-directory files, while evidence outside the data directory (the installation record's signing-account inventory) is ignored`.
- **To `code-locations.md`**: `wallet/walletd/src/wallet_vault_store.cpp` `import_vault()` lines 250-258: the predecessor whole-tree range strip (`from_retired_source`), with no sequence bound. `wallet/walletd/src/wallet_signer_setup.cpp` lines 255-271: the reclaim predecessor-ID set, which governs which replicas the foreign-claim check sees. `wallet/walletd/src/installation_lock.cpp` `SigningLease::admit_account()`: compare-and-swap admission of `(account, ticket)` into the record.
- **To `spec-statements.md`**: none new. The cited statements are all present.

## Missing from targets
- None needed for this batch.

## Ambiguities / uncertainties
- `#ws-range-overlap-alarm` says "any overlapping records belonging to one writer" count as a failure. The code and the model (`#vm-conflict-definition`) exempt *identical* duplicates of one writer. That is harmless, but it is a literal divergence. Operator question: is an exact duplicate meant to be benign?
- Nested foreign grants (legacy enrolment) do not freeze, but they make `has_sole_whole_tree` fail, so signing is refused with no alarm. I took this as consistent with the spec ("partially overlapping"). Please confirm that refusal without a freeze is the intended outcome.
- The reclaim issue's severity depends on how often users point several installations at one cloud backup folder. I would ask the operator whether a shared folder across a handoff is a supported or expected configuration.
- All conclusions come from static reading. No build or test was possible in this container.
