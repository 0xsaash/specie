# Sub-property Audit Run: handoff completeness, handoff key separation, handoff account coverage, vault content completeness

**Batch**: `security-properties.md` lines 86, 87, 88 (children of "Planned handoff moves signing authority without overlap") and line 90 (child of "Encrypted vault and backup integrity")

**Items audited**:
- A (Handoff transfer is complete): the argument closes. The staged snapshot (`encode_snapshot`) carries everything that `next_leaf_for` and the floor provider consult:
  - bindings, with payment requests and delegated charges inside each record;
  - per-address floors computed as max(high-water, bound+1, durable tree cursor, chain-observed floor) for every allocated root;
  - recovery leaves, including tracker-observed ones;
  - owner and branch freezes;
  - used coins, paid invoices and cached wires.

  `materialize` applies all of these. The only serialized field it drops is `pending_spends`, which is in-memory and redundant with binding input reservations. No new issue.
- B (Handoff authentication keys are domain-separated): gap filed at Info as `handoff-activation-authority-shares-generic-wallet-mac-key`. The activation authority is kept apart from the passive-backup key (`DOM_VLT` vault key), but it is MAC'd with the generic `SPCHWMAC` wallet-file key that every other seed-keyed record uses. It is separated from those records only by its `SPCHNDAU` message prefix, not by a dedicated `K_xfer` as `#bx-handoff-epoch-keys` requires. No MAC oracle exists in shipped code, so there is no current attack.
- C (Handoff covers every account of the seed): the argument closes. A source can hand off only when its seed-wide installation record has `known_history` and exactly one admitted account, the one being handed off. This is checked in `SigningLease::prepare_account`/`require_account` (re-hashed under the exclusive lease) and again in `primary_at` at retirement. A legacy `SPCINST1` record has `known_history=false` and is refused. Retirement flips the seed-wide record to `Retired`. The receiver admits exactly the transferred account and can never open another one.
- D (Vault content completeness): the argument closes. `Vault::seal` / `serialize_content` write every field of `VaultContent`:
  - bindings with request id, terms and charge;
  - pending allocations;
  - ranges;
  - writer id, sequence and checkpoint;
  - freezes;
  - recovery leaves (plus the Band-3 paths of bindings).

  Every production save goes through `seal_writer_snapshot` (autosave, select-folder, `vaultexport`) or through the activation writer, and each fills all safety-critical fields from the live signer journal, daemon branch freezes and `w.ranges`.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `The staged snapshot equals the source's live state at retirement`. Holds. `require_current_stage` re-encodes the live state and byte-compares it with the authenticated stage under the exclusive lease (`handoff_stage.cpp:106-120`), so a payment made between staging and retiring forces `HANDOFF_STAGE_STALE`.
- Inside A: `Every floor the receiver needs is anchored to a durable source value`. Holds. `collect_handoff_state` requires durable journal == live journal, saved high-water == live, `verify_durable_keychain`, and `durable_cursor` (which throws on unpersisted fences or a live/saved mismatch) (`handoff_state.cpp:58-130`; `key_manager.cpp:77-85`).
- Inside A: `The configured backup holds nothing the package lacks`. Holds. `require_backup_coverage` checks that backup bindings, recovery leaves and freezes are subsets of the journal. Backup ranges must be sole whole-tree. Backup pending allocations must be within the keychain (`handoff_state.cpp:28-57, 165-187`).
- Inside A: `Delegated-charge and payment-ID history is carried as part of the binding records`. Holds. `append_binding_record` serializes `request->id`, `terms`, and `charge{units, reserved_at}` (`binding_store.cpp:223-244`). `check_delegated_budget` reads only binding records (`delegated_budget.cpp:8-38`), and `stage_binding_records` keeps the request when adopting into an empty receiver (`binding_merge.cpp:6-46`).
- Inside B: `No other MAC'd record or RPC output can equal an SPCHNDAU body`. Holds today. Every one of the roughly 20 `wallet_mac_append` / `marker_frame_write` / `write_record` writers starts with a distinct compile-time 8-byte magic, and the verifier demands an exact length and exact bytes (`handoff_retirement.cpp:25-39`). This is the fragile step behind the Info issue.
- Inside B: `A staged package or passive backup cannot substitute for the authority`. Holds. Activation needs both `transfer.id == SHA-256(blob)` and a valid MAC over the `SPCHNDAU` body. A stage blob is AEAD ciphertext under the seal key (AAD magic `SPCHNDST`/`SPCHNDRS`). A vault is AEAD under the `DOM_VLT`-derived key. A receiver request is `SPCHNDRQ` with a different length.
- Inside C: `No account can be admitted between the coverage check and retirement`. Holds. `SigningLease::exclusive` holds `DirectoryLock` and `LOCK_EX` across inspect, `require_account` and `retire`. `admit_account` needs the same `DirectoryLock` and fails afterwards because `sha256(current) != expected` (`installation_lock.cpp:9-62`).
- Inside D: `Range-conflict freezes reach the persisted vault`. Holds. `Vault::merge` adds conflict branches to `into.freezes.branches`. `merge_and_freeze` forwards them to `signer->freeze_conflicts`, which persists them in the journal, and `seal_writer_snapshot` also unions in `w.frozen_branches` (`vault.cpp:452-457`; `wallet_vault_store.cpp:45-54, 111-130`).

**Context loaded**:
- Code read in full:
  - `wallet/walletd/src/`: `handoff_state.{hpp,cpp}`, `handoff_stage.{hpp,cpp}`, `handoff_retirement.cpp`, `handoff_activation.cpp`, `handoff_request.cpp`, `installation.{hpp,cpp}`, `installation_record.{hpp,cpp}`, `installation_lock.{hpp,cpp}`, `wallet_vault_store.cpp`;
  - `wallet/core/src/`: `wallet_mac.cpp`, `vault.cpp`, `binding_merge.cpp`, `delegated_budget.cpp`;
  - headers `core/include/specie/wallet/{binding.h, vault.h, wallet_mac.h}`.
- Code read in part:
  - `wallet/core/src/`: `binding.cpp:120-301` (`journal_snapshot`, `next_leaf_for`, `adopt_bindings`), `binding_store.cpp:223-458`, `recovery_leaves.cpp`, `leaf_cursor.cpp:20-60`, `key_manager.cpp:77-164`, `recovery_journal.cpp:55-120`;
  - `wallet/walletd/src/`: `installation_storage.cpp:1-70`, `wallet_state_files.cpp:15-60`, `wallet_signer_setup.cpp:240-375`, `wallet_rpc_vault.cpp:100-175`, `wallet_payments.cpp:30-60`, `wallet_commitment_store.cpp:14-40`, `wallet_rpc.hpp` (`WalletContext`);
  - grep sweeps of all MAC call sites and record magics.
- Spec:
  - `#ws-planned-handoff-steps`, `#bx-handoff-epoch-keys`, `#bx-handoff-steps`, `#bx-handoff-interruption`, `#bx-handoff-liveness-limits`;
  - `#ws-vault-contents` (spec-statements.md:175-177), `#ff-handoff-stage-no-authority`, `#ff-writer-checkpoint-sequence`, `#rt-handoff-preview-verify` (account coverage), `#rt-handoff-stage-retire-activate`, `#ws-wr-restore-path1-handoff`;
  - `restore-trust-model.md:355, 405-437`.
- Failure modes: `failure-modes.md:201-218` (planned handoff, especially 210, 214 and 218) and `:219-235` (vault merge, scope and location).
- Prior material, used as research only: `runs/sub-properties/2026-12-20-handoff-stage-retire-activate-epoch.md`, `2026-12-20-1336.md` (which raised the `K_xfer` divergence as an ambiguity but did not file it), `2026-12-20-1359.md`, `2026-12-20-integrity-and-provenance.md`; issues `handoff-retirement-recorded-only-in-installation-record`, `handoff-receiver-drops-predecessor-range-claims-without-age-bound`.

Line-number note: all `walletd/src` citations below are file-relative.

## Argument summary

### A: handoff transfer is complete

Claim (strongest reading): consider any leaf ℓ of any address (change, index) of the transferred account that the source may have used to sign, or reserved, or seen used on chain or in the mempool. After activation, the receiver's `next_leaf_for` can never return ℓ, `sign_recovery` can never draw ℓ from Band 3, and every freeze, payment-ID record and delegated charge that constrains signing at the source also constrains it at the receiver. The adversary may lie through the receiver's node, crash either side, and redeliver packages.

What selection consults (`binding.cpp:152-188`, floor provider at `wallet_signer_setup.cpp:355-364`):
1. the tree cursor;
2. `highwater.high_water_for`;
3. the tracker's observed floor;
4. the highest bound leaf in range;
5. range claims;
6. `require_unfrozen` (owner and branch freezes, plus the storage latch);
7. for Band 3, `recovery_leaves_` and Band-3 bindings.

Coin selection also consults `used_coins`, `pending_spends`, and binding input reservations (`wallet_coins.cpp:96-105`).

How each item is carried:

| State | Source collection | In package | Receiver application |
|---|---|---|---|
| Bindings, with request/charge | `w.signer->journal_snapshot()`, required to equal the durable `BindOnceSigner(...).journal_snapshot()` (`handoff_state.cpp:74-77`) | `journal.append_to` → `append_binding_record`, which writes id, terms and charge | `signer.adopt_bindings` (`handoff_activation.cpp:121`), merged into an empty map, with the request kept |
| Tree cursor (2) and high-water (3) | Per allocated root: max(`w.highwater.hw`, bound+1, `km->durable_cursor`, `tracker->observed_leaf_floor`) (`handoff_state.cpp:69-108`); every floor address must be an allocated root and ≤ capacity | `floors.hw`, `birthday` and checkpoint | Raised by the previous receiver high-water and by `view.highest_leaf_used`, then `km.apply_leaf_fence` and `highwater_store` (`handoff_activation.cpp:89-114`); every transferred root must have a floor entry |
| Highest bound leaf (4) | Bindings | Bindings | Bindings |
| Range (5) | Source must be sole whole-tree on both branches (`require_source_ranges`) | n/a | Fresh `{destination, [0, 2^16)}` on both branches |
| Freezes (6) | Journal owners, plus `frozen_branches_of(w)` (signer and daemon) | `journal.freezes` | `signer.freeze_conflicts` + `checkpoint_journal` |
| Recovery exclusions (7) | Journal `recovery_leaves`, plus `tracker->observed_recovery_leaves` | `journal.recovery_leaves` | Plus `view.recovery_leaves(owner)`, then `adopt_bindings(bindings, recovery_leaves)` |
| Payment-ID history | Binding requests, plus `w.paid_invoices` (which must be a superset of the saved set) | Bindings, `paid_invoices` | `persist_invoices`; `recover_paid_from_bindings` on unlock |
| Delegated charges | Binding `request->charge` | Bindings | Bindings; `check_delegated_budget` reads bindings only |
| Used coins | `read_used_coins == w.used_coins` | `used_coins` | `persist_used` |
| Pending spends | `w.pending_spends` (in-memory only) | Serialized | **Not applied** (see below) |

Why this is sufficient:
- (a) Every signature the source released went through `bind_inputs`, whose binding is durable first (Write-ahead, ticked). The durable journal equals the live one, and the live one is in the package. So every used ordinary or end-of-life leaf ℓ has a binding, and the floor for its address is at least ℓ+1. The receiver's `next_leaf_for` returns at least max(bound+1, fenced cursor, hw), which is greater than ℓ.
- (b) Leaves reserved without a binding (a burned cursor, or a skip-to) are captured by `durable_cursor`. Leaves observed on chain are captured by the source's tracker floor and again by the receiver's scan.
- (c) The snapshot is the state at retirement, because `require_current_stage` byte-compares it under `g_wallet_mtx` and `LOCK_EX`.
- (d) Anything in the configured backup is a subset of the journal (`require_backup_coverage`).

Gaps examined and closed:
- `pending_spends` is serialized but not applied (`handoff_activation.cpp` never reads it). It is in-memory at the source too, so it is lost on any restart. The durable guards against re-spending an in-flight input are `used_coins` (transferred) and `has_input_reservation` over the binding replay inputs (transferred). Even if the receiver re-selected such a coin, the binding gate would assign a fresh leaf above bound+1, so no leaf is reused. This is not a gap for this property.
- Predecessor range claims are replaced by a fresh receiver claim. This is already filed as `handoff-receiver-drops-predecessor-range-claims-without-age-bound`, and is not re-filed.
- Recovery-role handoff sets floors to 0 by design, because ordinary signing is disabled on a `rec_only` receiver (`next_leaf_for` throws `RECOVERY_ONLY`). Band-3 exclusions and bindings are transferred, and `recovery_coverage` is re-committed only when `recovery_started`.

Confirming tests:
- On the source, bind an end-of-life sweep at leaf ℓ_eol and an ordinary payment at leaf ℓ on address (0, k), freeze owner (1, j), and record a delegated payment with a charge. Hand off. On the receiver, assert:
  - `next_leaf_for(0, k)` > max(ℓ, ℓ_eol);
  - `send` on (1, j) gives `VAULT_BINDING_CONFLICT`;
  - a delegated `send` that exceeds the window counting the source's charge gives `DELEGATED_WINDOW_LIMIT`;
  - re-using the source's payment_id with different terms gives `PAYMENT_ID_CONFLICT`.
- Fault injection: advance a tree cursor without binding (`skip_to`) on the source, then hand off, and assert that the receiver's cursor is at least that value.

### B: handoff authentication keys are domain-separated

Claim (strongest reading, per the paper): the key that authenticates activation, K_xfer, is derived under its own domain, distinct from the passive-backup key and from every other seed-derived key. Therefore no backup, staged package, receiver request or other wallet artifact can authenticate as an activation.

1. The authority is `SPCHNDAU || fp || net || account || source || destination || id` with an HMAC-SHA512-256 tag under `derive_record_key("SPCHWMAC", seed(account,0,0))` (`handoff_retirement.cpp:14-22, 41-59`; `wallet_mac.cpp:24-49`).
2. The passive-backup key is `derive_vault_key(bip39)` = h2(`bip39[32:64]` mod p, `DOM_VLT`) (`vault.cpp:232-254`). It uses different input and a different function, so it is **disjoint from the backup key** ✓.
3. Distinct from *other* keys: ✗. The same MAC key authenticates all of the following:
   - `bindings.dat`, `highwater`, the keychain and tree files, and the recovery journal head;
   - `used.dat`, invoices and history;
   - every marker and the range record;
   - the receiver request and the vault-file name tag;
   - for account 0, the installation record, ticket and index (`installation_seed` uses account 0).

   The stage AEAD uses the shared `SPCTREEK` seal key.
4. Type separation therefore reduces to: every MAC'd message begins with a unique constant magic, and the verifier demands exact length and bytes. I enumerated every call site. All magics are constants, none is `SPCHNDAU`, and every attacker-influenced body (for example, the counterparty text in history) comes after a constant prefix. So **today** no artifact authenticates as an activation, and the staged blob alone fails (`transfer.id` hash plus authority).

Gap: step 3. The design specifies `K_xfer = KDF(s, "HANDOFF")`. The code relies on an unenforced prefix convention across about 20 record types. Filed at Info: `issues/plausible/handoff-activation-authority-shares-generic-wallet-mac-key.md`.

Confirming test: a unit test that collects every MAC'd magic and asserts uniqueness. A negative test that feeds `activatehandoff` each other MAC'd file (high-water, a marker, the request) as `authority_hex` and expects `HANDOFF_AUTHORITY_INVALID`.

### C: handoff covers every account of the seed

Claim: the source can retire only if the handoff covers every account the source installation ever admitted for this seed and network. Retirement disables all of them. Handoff is refused when the source cannot prove its account history.

1. Admission: every signer-capable unlock calls `prepare_account`, which inserts (account, ticket) into the seed-wide network record, and `admit_signing_account` at the end of `setup_signer`, before the signer is used (`installation.cpp:278-281`; `wallet_signer_setup.cpp:371-372`; `installation_lock.cpp:37-53`). The inventory is append-only within a record, and `retire` keeps `record.accounts`.
2. Coverage check: `fully_covered = known_history && accounts.size()==1` (and `selected == account`). `require_account` re-reads the record under the `LOCK_EX`/`DirectoryLock` and requires that its hash is unchanged (`installation_lock.hpp:59-70`; `installation_lock.cpp:56-62`). `with_exclusive_source` calls this before `inspect` (`installation_lock.cpp:68-77`).
3. Retirement re-checks it independently: `primary_at` requires `known_history`, `accounts.size()==1`, the first account equal to `account`, and the ticket equal to the primary (`installation.cpp:27-42, 60-63`).
4. Unknown history: a legacy `SPCINST1` record gives `known_history=false` (`installation_record.cpp:49-52`), so the handoff is refused at both checks. `has_restore_history_gap` is also refused for ordinary sources (`handoff_state.cpp:154-156`).
5. Retirement is seed-wide: `record.data[1] = Retired` on the one network record, so no account of the seed can be opened on the source afterwards (`active_network_record` refuses it, per the prior run).
6. Receiver: the record moves `AwaitingHandoff` → `Installing` with `accounts = {account}` (an inactive record must have no accounts, `installation_storage.cpp:104-105`). An `Activated` receiver refuses `Open` mode and any other account (`installation.cpp:230-235`). So it can never start a fresh account whose history lives elsewhere.
7. Recovery role: `observe_recovery_account` applies the same `accounts.size()==1` rule.

Gap: none. Liveness note only: an installation that once admitted two accounts can never hand off ("Closing another signer preserves its entry", which is documented).

Confirming test: unlock account 0 and account 1 of one seed on one OS account (two data directories), lock both, open account 0, and run `previewhandoff`. Expect `HANDOFF_ACCOUNT_COVERAGE`. Separately, rewrite the record as `SPCINST1` (MAC'd with the seed key) and expect `HANDOFF_ACCOUNT_COVERAGE` / `HANDOFF_SOURCE_REQUIRED`.

### D: vault content completeness

Claim: every sealed vault the wallet writes carries (i) the binding map with payment IDs and delegated charges, (ii) observed or reserved Band-3 leaves, (iii) double-sign and range-conflict freezes, and (iv) ownership (range) records and writer metadata, all as of the save, and the decoder restores each of them exactly (`#ws-vault-contents`).

1. Serializer: `serialize_content` writes the writer, the bindings (through `append_binding_record`: digest, replay, slots, request id/terms, charge), pending allocations, ranges, and then, for writer snapshots, the freezes and the recovery leaves. The recovery leaves are unioned with the Band-3 paths of the bindings (`vault.cpp:80-121`). `Vault::seal` refuses a snapshot without a writer (`vault.cpp:323-324`), so the freeze and recovery sections are always present in a sealed vault.
2. Decoder: `parse_content` reads the same order, rejects duplicate paths, invalid paths and ranges, and nonzero pending-allocation leaves. `read_recovery_leaves` must consume exactly to the end (`vault.cpp:123-221`; `recovery_leaves.cpp:49-75`).
3. Save sites (every `Vault::seal` caller):
   - (a) `seal_writer_snapshot`, used by `autosave_vault`, `select_vault_directory` (through `seal_vault_merged`) and `vaultexport`. It takes bindings, recovery leaves and freezes from `signer->journal_snapshot()`, which throws if the journal is not durable, unions in `frozen_branches_of(w)`, and sets `ranges = w.ranges` and a writer with sequence last+1 reserved durably before sealing (`wallet_vault_store.cpp:45-70`).
   - (b) The activation writer: `VaultContent{journal.bindings, {}, local.ranges, writer, journal.recovery_leaves, journal.freezes}` (`handoff_activation.cpp:163-168`).

   There are no other sealers.
4. Merge-before-save: `seal_vault_merged` loads the target, and on selection the old configured vault, into the signer through `load_own_vault` before snapshotting. So a save never drops a record the previous file held, and range-conflict freezes from the merge are persisted through `freeze_conflicts` (`wallet_vault_store.cpp:111-183`).

Gaps examined and closed:
- `vaultexport` seals from an empty `vc`, without reading the on-disk vault, so it omits pending allocations. Those are "convenience only" per the spec (and no production code ever adds one; they are only carried through). Its bindings, recovery leaves and freezes come from the signer, which already merged the own vault at unlock.
- A recovery-only installation never writes a vault (`require_vault_writer`). This is documented (`restore-trust-model.md:355`, `#bx-handoff-liveness-limits`), so "every save" holds vacuously there. Loss of a recovery installation's journal falls back to the documented blind-repeat path. Not filed.
- Cursors and high-water floors are not in the vault. Item D does not list them, and the spec's vault definition does not include them either. Restore relies on bindings plus chain scans and fences (other sub-properties).

Confirming test: populate one of each record type (a binding with a charged request, an observed Band-3 leaf, owner and branch freezes, a range conflict from an import, a writer checkpoint), then call `autosave_vault`, `vaultsetlocation` and `vaultexport`, `Vault::open` each output, and compare the result field by field with the live journal and `w.ranges`.

## Issues filed

- `audits/wallet-onetime-key/issues/plausible/handoff-activation-authority-shares-generic-wallet-mac-key.md` (Info, item B)

## Unanchored findings

None.

## Out-of-scope observations

- `HandoffAccountState::pending_spends` is serialized into the package but never applied by `materialize`. It is dead weight and harmless to leaf safety (also noted by a prior run).
- `vaultexport` increments and reserves the writer sequence without merging the on-disk vault. Exported snapshots therefore drop pending allocations (convenience data only).
- `collect_handoff_state` creates a `recovery_leaves` entry with `|= *observed`. If the tracker ever returned a present-but-empty bitset, `append_recovery_leaves` would throw `invalid recovery leaf record` and block handoff. This is liveness only, and I did not verify that `observed_recovery_leaves` can return an empty bitset.

## Notes

- The parent "Planned handoff moves signing authority without overlap" is ticked. Items A and C hold independently by the arguments above. Item B's goal (a backup or stage cannot activate) holds, but the stated mechanism (a distinct key domain) does not.
- The sibling "Freezes are sticky" (line 93) is supported in part by the D sub-leaf on range-conflict freezes, but it was not labelled in this batch.

## Items to add to enumeration lists

- **To `security-properties.md`**: under line 87, "`Every seed-keyed MAC'd record type has a unique constant prefix and no MAC writer authenticates caller-controlled leading bytes` — the invariant the activation authority's separation actually rests on."
- **To `failure-modes.md`**: "A new or changed MAC'd record type under the shared wallet MAC key begins with caller-influenced bytes, or reuses another type's magic, creating a MAC oracle for the activation authority or another authority record."
- **To `failure-modes.md`**: "A field is serialized into the handoff package but not applied by the receiver (example: `pending_spends`). Check every field of `HandoffAccountState` for application in `materialize`."
- **To `code-locations.md`**:
  - `wallet/core/src/wallet_mac.cpp: derive_record_key / wallet_mac_append / wallet_seal` (the shared MAC and seal keys);
  - `wallet/walletd/src/installation_lock.{hpp,cpp}: SigningLease::prepare_account / require_account / admit_account` (account coverage);
  - `wallet/core/src/delegated_budget.cpp: check_delegated_budget`;
  - `wallet/core/src/binding_merge.cpp: stage_binding_records`.
- **To `spec-statements.md`**:
  - `restore-trust-model.md` "As with ordinary handoff, the transfer must cover the seed's admitted signing accounts." (line ~435);
  - `restore-trust-model.md:355` "The recovery wallet ... refuses to ... export a vault writer snapshot."

## Missing from targets

Nothing.

## Ambiguities / uncertainties

- B: I read "derived under a domain distinct from passive-backup and other keys" literally, which means a dedicated KDF label. If the coordinator accepts message-prefix separation under a shared key as "domain-separated", B closes and the filed issue is a design-divergence note only.
- C: "all admitted accounts" is satisfied by refusing any source with more than one admitted account, not by transferring several accounts. I read that as satisfying the claim.
- Every verdict is static. No build was possible, and the confirming tests are listed per item.
