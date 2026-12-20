# Sub-property Audit Run: Encrypted vault and backup integrity (union merge, double-sign alarm, sticky freezes, scope binding)

**Batch**: security-properties.md, children of "Encrypted vault and backup integrity" (line 89): lines 91-94

**Items audited**:
- A (Pure set-union merge: vault import never deletes or overwrites existing bindings, recovery leaves or freezes, and non-conflicting records merge even when conflicts exist elsewhere): The "never deletes or overwrites" half holds (`binding_merge.cpp:stage_binding_records/apply_to`, `vault.cpp:Vault::merge`, `recovery_leaves.cpp:merge_recovery_leaves`, `binding.cpp:adopt_bindings`). The "non-conflicting records merge despite conflicts elsewhere" half fails only on the same-digest replay-metadata path. That path is already filed as `vault-merge-aborts-union-on-replay-metadata-mismatch.md` (referenced, not duplicated). This run adds one extension to it: the same abort also drops the blob's non-conflicting range claims and pending allocations, and skips `remember_writer`.
- B (Double-sign alarm on conflicting bindings: two bindings for one path with distinct digests immediately raise an alarm, freeze all coins at the affected owner and refuse further signing on that path): The freeze and refusal parts hold. The owner freeze is persisted before anything else, and `require_unfrozen` gates every signing entry point, including replay and recovery. Coins are excluded through `owner_conflicted`. The "immediately raise an alarm" part has a gap, filed as `double-sign-alarm-surfaced-only-on-fully-successful-vaultimport.md` (Info).
- C (Freezes are sticky: signing freezes persist across relock, restart, import, handoff and restore, and no operation silently clears them): Argument closes. Freezes live in `bindings.dat` (MAC'd, sealed, fail-closed load), are only ever unioned, and travel through the vault, handoff and import. The only clearing site is `wallet_restore.cpp` `replace_local_state`, which is reachable only when local state belongs to a different seed. There are residual crash and rollback caveats, noted below and owned by sibling properties.
- D (Vault authentication and scope binding: vault containers are authenticated under the vault key and scoped to seed fingerprint, network, account and writer, so containers from another seed, network, account or writer, or altered ones, are rejected): Seed, network, account and integrity hold. The scope tag is keyed with the vault key, sits inside the AEAD AAD, and is recomputed from the caller's own scope. Legacy, unscoped and old-magic containers fail closed. Writer is authenticated but not scoped: same-scope snapshots from another writer are accepted as "own" on every path except handoff. Filed as `own-vault-replica-writer-identity-not-checked-on-load.md` (Info). No leaf-reuse consequence, because of the union merge.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Merge write-back never drops records: every replica write (autosave, folder selection, handoff receiver seal) is a superset of the replica it replaces and of the live journal`. Argument closes. `seal_vault_merged` re-reads the target (and, when selecting, the current replica), merges each into the live signer with `load_own_vault`, then snapshots the signer journal plus `frozen_branches_of(w)` plus `w.ranges` (`wallet_vault_store.cpp:160-183, 45-70`). A missing expected replica throws.
- Inside A: `Merge completion only fills empty metadata`. Argument closes. Completion fires only when the digest and replay are equal, and only adds `input_slots` or a `request` that is locally empty (`binding_merge.cpp:29-39`). `ReplayBlob::operator==` compares every field, including v2 fields (`binding_store.cpp:190-200`). `PaymentRequest` equality includes `charge`.
- Inside A: `A union failure on one record does not lose freezes or exclusions already learned`. Holds for freezes and recovery leaves: the `VaultReplayConflict` catch in `Vault::merge` and `merge_and_freeze` latches incoming freezes, range-conflict branches, digest-conflict owners and recovery observations. It does not hold for bindings, ranges or pending allocations (existing issue, extended above).
- Inside B: `Conflict freeze is durable before the alarm returns and before any further signing`. Argument closes. `freeze_conflicts` sets `freezes_pending_` and persists. A failed write leaves `freezes_pending_` set, and `require_unfrozen` then refuses all signing (`binding.cpp:98-111, 140-149`).
- Inside B: `Every signing entry point honours owner freezes`. Argument closes. The entry points are `bind_and_sign` (`binding_sign.cpp:37`), `bind_inputs` through `next_leaf_for` (`binding.cpp:156`), `resign` (`binding.cpp:244`), `sign_recovery_leaf` (`recovery_sign.cpp:175`) and `sign_bound_recovery` (`recovery_sign.cpp:94`). The walletd post-sign withhold is at `wallet_spend.cpp:174-178`.
- Inside B: `Alarm is surfaced to the user`. Gap, filed (Info).
- Inside C: `Freeze state has a single durable home and a reload that never narrows it`. Argument closes. `BindOnceSigner::load` is called only from the constructor and replaces in-memory state from the authenticated file. Every mutation is an insert. No erase of `freezes_` exists anywhere (grep plus reading of `binding*.cpp` and `recovery_sign.cpp`).
- Inside D: `Scope fields are inside authenticated data, not an unauthenticated header`. Argument closes (details below).
- Inside D: `Own-replica load is writer-scoped`. Gap, filed (Info).
- Inside D: `Older and newer container or plaintext versions fail closed`. Argument closes for this release. The `SPCVAULF` result is `Indeterminate`, and `open` returns nullopt for it. Any other outer magic is `Unrelated`. Inner magic must be `SPCVLTW3`, and an unknown replay version fails `ReplayBlob::deserialize`. `read_own_vault` throws rather than treating the replica as empty. How an older release treats a W3 or AUL2 container could not be checked, because only one release is in `targets/`.

**Context loaded**:
- Code, read in full: `wallet/core/src/vault.cpp`, `wallet/core/include/specie/wallet/vault.h`, `wallet/core/src/binding_merge.cpp`, `wallet/core/src/binding_record.hpp`, `wallet/core/src/binding.cpp`, `wallet/core/include/specie/wallet/binding.h`, `wallet/core/src/binding_sign.cpp`, `wallet/walletd/src/wallet_vault_store.cpp`, `wallet/walletd/src/wallet_signer_setup.cpp`.
- Code, read in part: `binding_store.cpp` (`read_binding_record`, `validate_input_slots`, freeze codec, `decode_signing_journal`, `persist`/`load`, `ReplayBlob::deserialize`/`==`), `recovery_leaves.cpp`, `recovery_sign.cpp:75-225`, `recovery_journal.cpp:100-149`, `wallet_rpc_vault.cpp:125-200`, `wallet_restore.cpp:1-330`, `wallet_unlock.cpp` (`wallet_lock`, unlock), `handoff_state.cpp:40-190`, `handoff_activation.cpp:100-190`, `wallet_coins.cpp:85-235`, `wallet_spend.cpp:160-200`, `wallet_rpc.hpp` (`vault_scope`).
- Models: `wallet/model/vault_state_model.py` (structure, `I_FREEZE_STICKY`, `import_blob`), `formal/banded-xmss/BandedXMSS.tla` (`MergeM`, `ImportPassiveBackup`, handoff merge).
- Spec statements: `#ws-vault-contents`, `#ws-backup-trust-model`, `#ws-union-merge-pure`, `#ws-double-sign-alarm`, `#ws-snapshot-writer-auth-sequence`, `#ws-no-peer-replica-scan`, `#ws-range-overlap-alarm`, `#ws-scenario-02-merge-conflict`, `#ff-freeze-encoding-union`, `#ff-vault-plaintext-sealed`, `#ff-writer-stamped-scoped-only`, `#ff-vault-folder-scope-tag`, `#vm-i-freeze-sticky`, `#rt-vault-import-no-clear-restrictions`.
- Failure modes: `failure-modes.md:219-237` (passive import / vault merge block), `:112`, `:123-125`, `:224`, `:251`.
- Code-locations entries: `code-locations.md` items 205-259, 386-405, 815-847.

## Argument summary

### A: Pure set-union merge

Claim (strongest reading): for every authenticated incoming snapshot I and local state L, after import the local bindings, recovery leaves, freezes and range claims are each a superset of their values before import. No existing binding's `dig` or `replay` changes. Every incoming record that does not conflict with L is adopted, even when other records in I conflict. Adversary: a second installation, or a stale or altered backup (altered ones are excluded by D).

1. **Bindings are never removed or rebound.** `stage_binding_records` (`binding_merge.cpp:6-49`) only stages `updates` for absent paths and "completions". On a digest mismatch it records a `MergeConflict` and keeps the local binding (`:19-22`). `BindingMerge::apply_to` (`:51-55`) calls `std::map::merge`, which moves only absent keys. The remaining keys (completions) are assigned a copy of `prior` with only empty `input_slots` or `request` filled in (`:29-39`). So `dig` and `replay` are unchanged.
2. **Recovery leaves only grow.** `merge_recovery_leaves` ORs bitmaps and never clears (`recovery_leaves.cpp:13-28`). `Vault::merge` builds `observations` from both sides, including bits derived from both binding sets (`vault.cpp:390-395`). `adopt_bindings` merges `known` into `recovery_leaves_` (`binding.cpp:276-288`).
3. **Freezes only grow.** `Vault::merge` inserts incoming branches and owners, plus conflict owners and branches (`vault.cpp:449-454`). `merge_and_freeze` hands `local.freezes`, which starts empty and is filled from incoming plus conflicts, to `BindOnceSigner::freeze_conflicts`. That function inserts into the persisted set (`wallet_vault_store.cpp:117-118`, `binding.cpp:98-111`).
4. **Ranges only grow.** Incoming claims are appended unless they are identical, and every overlap is recorded as a `RangeConflict` (`vault.cpp:401-419`). `import_vault` and `load_own_vault` replace `w.ranges` only with the merged superset (`wallet_vault_store.cpp:140-143, 271-287`). `from_retired_source` strips only *incoming* predecessor whole-tree claims (`:250-258`), never local ones.
5. **Non-conflicting records merge despite conflicts.** Digest conflicts and range conflicts do not stop the merge (`binding_merge.cpp:19-22`; `vault.cpp:431-455` with a sink always supplied by walletd). **Gap:** the same-digest, different-replay/slots/request case sets `inconsistent` and throws `VaultReplayConflict` with nothing staged (`binding_merge.cpp:23-28, 41-47`). This is the existing issue. It also loses the blob's non-conflicting ranges and pending allocations, and skips `remember_writer`, because `Vault::merge` rethrows before assigning `into.ranges` (`vault.cpp:420-430`) and `import_vault` never reaches its range or sequence steps. Freezes and recovery leaves are still latched. The other throws inside the merge (`validate_replay`, `validate_input_slots`, invalid pending allocation, freeze or range validity) cannot be reached after `parse_content`, because the decoder enforces the same constraints (`vault.cpp:123-221`, `binding_store.cpp:246-290, 309-338`).
6. **Write-back never undoes the union.** See the sub-leaf above.

Cross-check against failure modes `:221-224` and `:125`. Incoming never wins a conflict. Completion cannot change `dig` or `replay`. A partial apply before throwing does not happen: staging is pure, and on the replay-conflict path only freezes and leaves are applied, which is intended. The whole-merge abort is the existing issue.

### B: Double-sign alarm on conflicting bindings

Claim: whenever two bindings for one path with different `dig` meet (vault import, own-replica load at unlock, pre-spend refresh or autosave, handoff activation), the wallet (i) surfaces an alarm at once, (ii) durably freezes the owner (change, index) so every coin there is excluded, and (iii) refuses every later signature at that path, and in fact at that owner.

1. **Detection.** All merge sites go through `stage_binding_records`: `Vault::merge` for import and own-replica load, and `adopt_bindings` for handoff activation and the payment adoption. Each detects `prior.dig != record.dig` (`binding_merge.cpp:19-22`). There is no other path that writes bindings except `reserve` (`binding_sign.cpp:125-135`, which throws if the path is bound) and recovery signing, which checks `map_.contains(path)` (`recovery_sign.cpp:197-200`).
2. **Durable owner freeze before anything else.** `Vault::merge` adds the owner (`vault.cpp:451-452`). On the replay-conflict path, `binding_merge.cpp:44-45` adds conflict owners to the exception. `merge_and_freeze` persists through `freeze_conflicts` on both paths (`wallet_vault_store.cpp:118, 124`) before `adopt_vault_payments` and before any range or writer step. `adopt_bindings` itself also adds owners and persists, holding `storage_failed_` across the write (`binding.cpp:289-298`). If persist fails, `freezes_pending_` or `storage_failed_` stays set, and `require_unfrozen` refuses everything.
3. **Refusal.** See the sub-leaf list. `require_unfrozen` checks `freezes_.owners.count({change,index})`. This is owner-granular, which covers the path and every other leaf of the address. Walletd also withholds a just-signed transaction if a post-sign vault merge froze an input's owner (`wallet_spend.cpp:173-179`).
4. **Coins at the owner.** `coin_committed` treats any coin whose owner is conflicted as committed (`wallet_coins.cpp:99-107`). `reconcile_conflicted_coins` adds them to the durable `used.dat` (`:128-142`). `release_expired_freezes` puts conflicted-owner coins in `unprovable` and never releases them (`:173`). Recovery signing calls `require_unfrozen` per input (`recovery_sign.cpp:175`). This is why `conflict-freezes-block-disaster-evacuation.md` exists.
5. **Alarm.** **Gap (filed).** The user-visible alarm exists only in a fully successful `vaultimport` response and its closing log line (`wallet_vault_store.cpp:295-301`, `wallet_rpc_vault.cpp:171-199`). An import that fails after the freeze, a `VaultReplayConflict` carrying digest conflicts, and every own-replica merge (`load_own_vault`, `:145-146`, Info log only) all freeze silently. No status RPC exposes `frozen_owners()`.

Model check: `BandedXMSS.tla` `MergeM` keeps the destination binding and models no alarm or freeze (`:162-163`). The bounded `vault_state_model.py` treats bindings as a plain set, with no digest-conflict alarm and no owner freezes. Neither model covers B (see Out-of-batch findings).

### C: Freezes are sticky

Claim: once a branch or owner freeze is recorded, no relock, restart, import, handoff (either side), restore, reclaim or schema change removes it unless an explicit, surfaced operation does so. The spec defines none, so the claim is that nothing ever removes it.

1. **Durable home.** Signer freezes are serialized in `bindings.dat` (`append_journal`, `binding_store.cpp:340-359`) under a seed MAC and AEAD seal with fingerprint AAD. `load` (`:423-458`) fails closed on unreadable, MAC-failed, foreign or malformed stores. Only an absent file gives an empty state. The single-magic format has no migration path that could default freezes to empty: `decode_signing_journal` requires the freeze section (`:385-388`). Recovery installations publish through `RecoveryJournal::commit`, which writes `.next`, then the head, then promotes; `reconcile` replays an interrupted promote (`recovery_journal.cpp:117-149`). Every persist carries `freezes_`.
2. **Branch freezes from range conflicts are durable too.** `Vault::merge` adds `rconf` branches to `into.freezes.branches` (`vault.cpp:453-454`), which `merge_and_freeze` persists. The in-memory `w.frozen_branches` (`freeze_on_conflicts`) is a duplicate. `frozen_branches_of` also re-derives conflicts from the persisted `w.ranges` (`wallet_signer_setup.cpp:21-29`).
3. **Relock.** `wallet_lock` resets the signer only. It does not clear `w.frozen_branches`, and re-unlock reloads `bindings.dat` (`wallet_unlock.cpp:254-263`, `wallet_signer_setup.cpp:177`).
4. **Restart.** The same reload. `ranges.dat` is reloaded by `load_ranges`.
5. **Import.** Union only (A3).
6. **Handoff.** The source's `collect_handoff_state` checks that the durable and live journals agree on freezes, then sets `journal.freezes.branches = frozen_branches_of(w)`, a superset (`handoff_state.cpp:74-77, 118`). `require_backup_coverage` requires backup freezes to be included (`:48-55`). The receiver runs `freeze_conflicts(state.journal.freezes…)` and `checkpoint_journal`, and seals the freezes into its first vault (`handoff_activation.cpp:120-123, 163-167`).
7. **Restore.** `restore_from_mnemonic` deletes `bindings.dat` and clears `w.frozen_branches` only under `replace_local_state`. That requires `unmatched`: no record verifies under the phrase, and either the sealed seed differs or `seed.fp` does not match (`wallet_restore.cpp:157-158, 200-264`). A same-seed re-import preserves everything (`:282-286`). An Unreadable or Foreign `bindings.dat` alongside matching records is refused (`:142-148`). A seed restore into an empty datadir has no local freezes to keep, and they come back from the vault through `vaultimport` or own-vault load (`ff-freeze-encoding-union`).
8. **Reclaim.** Freezes are untouched. A non-empty `frozen_branches_of` makes `ensure_sole_device_ranges` return false, so reclaim throws (`wallet_signer_setup.cpp:94-106, 325-326`).
9. **Coin-level freeze release.** `release_expired_freezes` never releases conflicted-owner coins (`wallet_coins.cpp:173`).

Residual caveats, all outside C's mechanism:
- A freeze whose persist fails, or is interrupted by a crash, lives only in memory. `vaultimport` returns an error, and after relock or restart it is gone unless the conflict is re-encountered. That is guaranteed for own-replica conflicts, but not for a one-off imported blob. The import never completed, so this is not a *silent* clear. It overlaps with the alarm-surfacing issue.
- Whole-state rollback of `bindings.dat` together with the vault can drop freezes. That belongs to the rollback sibling properties (security-properties.md lines 100-101).

`vault_state_model.py` checks `I_FREEZE_STICKY` only for branch freezes across `relock_unlock` and `boot`. Owner freezes, handoff and restore are unmodelled.

### D: Vault authentication and scope binding

Claim: `Vault::open` returns content only if the blob was sealed under this seed's vault key, for this exact (seed fingerprint, network, account), and is byte-for-byte unaltered. Snapshots from another writer are not accepted as this installation's own replica.

1. **Integrity.** The AEAD is XChaCha20-Poly1305 under `sha256(vault_key)` with a random 24-byte nonce. The AAD is the entire header: magic, nonce and scope tag (`vault.cpp:320-353`). `open` decrypts with `blob[0:HEADER_SIZE]` as AAD (`:373-382`) and then runs the strict `parse_content(pt, true)` (`:123-221`). That parser rejects trailing bytes through `read_recovery_leaves`' exact-multiple and `p != end` loop (`recovery_leaves.cpp:49-75`), duplicate paths, nonzero pending leaves and invalid ranges or freezes.
2. **Scope binding.** The tag is BLAKE2b-128 keyed with the raw 48-byte vault key over `BLOB_MAGIC || nonce || fingerprint || network byte || account LE32` (`vault.cpp:293-304`). `open` recomputes it from the *caller's* scope (`w.vault_scope()` = {`seed_fingerprint(seed)`, `w.net`, `w.account`}, `wallet_rpc.hpp:88-93`) and requires `Matching` before decrypting (`:360-362`). Because the tag is in the AAD, an attacker cannot change it without breaking the AEAD, and cannot produce a matching tag for another scope without the vault key. The network enum has three values, so the byte cast is injective. The account is the full 32 bits. The fingerprint covers all 64 seed bytes, so two seeds that share `bip39[32:64]`, and therefore the vault key, are still separated. The scope therefore lives inside authenticated data, not an unauthenticated header.
3. **Other seed.** A different `bip39[32:64]` gives a different vault key, so both the tag and the AEAD fail. The same second half gives a different fingerprint, so the tag fails.
4. **Legacy and versioned containers.** `SPCVAULF` gives `Indeterminate`, a short `SPCVAUL2` header gives `Indeterminate`, and anything else gives `Unrelated`. `open` requires `Matching`. Older inner magics fail `parse_content`. Callers fail closed: `read_own_vault` throws (`wallet_vault_store.cpp:91-102`), `import_vault` raises `RPC_INVALID_PARAMETER`, and restore does not treat a non-opening `vault.bin` as this wallet's (`wallet_restore.cpp:218-232`).
5. **Writer.** **Gap (filed, Info).** The writer is authenticated, being inside the plaintext, but it is not part of the scope. `read_own_vault` does not compare `content->writer->device_id` with `w.device_id`, and `vault_is_own_replica` is never called. Only the handoff source checks it (`handoff_state.cpp:177-178`). Under the threat model ("supply a stale or altered backup"), a folder host can put another writer's authentic snapshot at the own path. Because of A, this causes only availability effects (branch freezes, refused handoff) and the loss of the "own backup present" signal.

The scope-tag check is a parallel implementation, compared as siblings. The selector (`replica_prefix`, a wallet-MAC over `SPCVFILE || net`) and the container tag are separate mechanisms. Only the container tag is trusted for acceptance. The prefix only selects files, which is correct.

## Issues filed
- `own-vault-replica-writer-identity-not-checked-on-load` (Info, item D)
- `double-sign-alarm-surfaced-only-on-fully-successful-vaultimport` (Info, item B)
- Referenced, not duplicated: `vault-merge-aborts-union-on-replay-metadata-mismatch` (item A). Suggested extension for its validator: the abort also drops non-conflicting incoming range claims and pending allocations and skips `remember_writer`.

## Unanchored findings
- None.

## Out-of-batch findings
- **Model fidelity (belongs to "Formal and bounded models match the shipped code").** `BandedXMSS.tla` `MergeM` (`:162-163`) silently keeps the destination binding on a digest conflict and models neither the double-sign alarm nor owner freezes. `vault_state_model.py` treats bindings as a plain set and checks `I_FREEZE_STICKY` only for range-conflict branch freezes across relock and boot. Owner freezes, freeze transfer in handoff and freezes after restore or import are all unmodelled. The existing model-fidelity issues (`tla-model-overstates-…`, `vault-state-model-never-checks-…`) do not cover this. Suggest a dispatch for the model-fidelity node.
- **Range persistence after a failed write (`load_own_vault`).** `load_own_vault` updates `w.ranges` in memory before `store_ranges`. If `store_ranges` throws, a later re-merge sees equal sizes and never retries the store. No record is lost: the vault still holds the claims, the next autosave writes them back, and the next unlock re-merges them. Noted for the "Backup location management preserves records" sibling.
- **`wallet_recovery_markers.cpp:185-200`** creates a scratch KeyManager under the shared temp directory with a predictable name (pid plus a steady-clock count). This is outside the batch. Another unprivileged user could pre-create or watch it. Suggest a check under the custody-key or shared-location failure modes if no existing run covered it.

## Out-of-scope observations
- None.

## Items to add to enumeration lists
- **To `security-properties.md`** (children of "Encrypted vault and backup integrity"):
  - `Own-replica loads are writer-scoped: a snapshot at this installation's replica path is accepted as its own backup only when its authenticated writer is this installation's writer, on every path (unlock, pre-spend refresh, autosave, folder selection), not just handoff.`
  - `The double-sign alarm is surfaced at the moment the conflict is frozen, durably queryable (status RPC/UI) and reported even when the surrounding import later fails.`
  - `A freeze that cannot be persisted is never silently lost: a failed freeze write keeps signing blocked and the alarm visible until the freeze is durable.`
- **To `failure-modes.md`** (under "Passive backup import or vault merge…"):
  - `The double-sign alarm is reported only at the end of a successful import, so a later failure (backup write, writer-sequence write, replay-metadata mismatch) or an own-replica merge freezes silently.`
  - `A same-scope snapshot from another writer, or from a retired predecessor, is accepted as this installation's own replica because only the file name, not the authenticated writer, identifies it.`
  - `A whole-merge abort also drops the non-conflicting range claims, pending allocations and writer-sequence record carried by the same blob.`
- **To `code-locations.md`**:
  - `wallet/walletd/src/wallet_vault_store.cpp` `vault_is_own_replica()` lines 199-202: own-replica writer check, never called.
  - `wallet/walletd/src/handoff_state.cpp` lines 173-180: the only writer-identity check on the own replica (`HANDOFF_SOURCE_SHARED`).
  - `wallet/walletd/src/wallet_restore.cpp` lines 157-158, 200-264: the `replace_local_state` predicate and wipe, the only site that removes `bindings.dat` and clears `w.frozen_branches`.
  - `wallet/core/src/recovery_journal.cpp` `commit()` / `reconcile()` lines 117-149: how freeze persists are published for recovery installations.
- **To `spec-statements.md`**: none new. The relevant statements were already extracted.

## Missing from targets
- Any older or newer wallet release, needed to check how an older release treats an `SPCVAUL2` container or a `SPCVLTW3` plaintext (newer→older compatibility for D). Only the single checked-out release is present.

## Ambiguities / uncertainties
- D says "scoped to … writer". The spec (`#ws-backup-trust-model`) scopes containers only to seed fingerprint, network and account, and says the writer is *authenticated* (`#ws-snapshot-writer-auth-sequence`). I read "scoped to writer" as "the own-replica load accepts only this writer's snapshots". Passive `vaultimport` is meant to accept other writers. The filed issue is Info because the spec does not state this requirement explicitly.
- B's "immediately" is read as "surfaced to the user at the moment of freezing". A log-only alarm on unlock may be intended. The validator should weigh `Settings.tsx` (shows the alarm only from the `vaultimport` response).
- Static only. No build or tests were run. Each filed issue names the unit test that would confirm or refute it.
