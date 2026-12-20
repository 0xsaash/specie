# Sub-property Audit Run: format versioning (unknown versions, migration, downgrade) and signature-encodes-reserved-leaf

**Batch**: `security-properties.md` line 209-211 (children of "Upgrade and format migration preserve signing state") and line 213 (child of "Signer library correctness as used by the wallet").

**Items audited**:
- A (Unknown or unsupported versions fail closed): the argument closes for every safety record. Each loader separates Absent, Unreadable and Unrecognized, and throws or degrades restrictively on the last two. No safety record maps an unknown version to "absent, use fresh defaults".
  - The one restrictive-degradation exception is `recovered.marker`, already filed as `recovered-marker-auth-failure-treated-as-absent`.
  - Two non-signing records fail open on an unrecognized version: `backup.pending` and `history.dat`. Recorded as out of scope.
  - No new issue.
- B (Migration is lossless and write-ahead): the argument closes.
  - The only in-place format migration is `SPCINST1` → `SPCINST2`. It copies `data` verbatim, keeps `known_history=false`, and is written by `atomic_write` (temp file, fsync, rename, directory fsync).
  - Every other older format is refused, not migrated.
  - The recovery journal's multi-file publication (`.next`, then head, then promote) is write-ahead.
  - A file this release cannot read is never overwritten: `read_own_vault` throws before `seal_vault_merged`.
  - No new issue.
- C (Downgrade fails closed): the argument closes for every file and record type this release knows. A newer magic, version byte, state byte, ticket role or trailing section is refused, and advisory markers degrade restrictively.
  - It does not close for files or record types this release predates. There is no format epoch or required-feature marker.
  - That gap is already filed as `datadir-has-no-format-epoch-so-downgrade-is-undetected` (Info), anchored to this sub-property. Not re-filed.
- D (Signature encodes the reserved leaf): the argument closes.
  - In `Bds::sign`, the leaf index, WOTS+ secret, per-leaf randomizer and auth path all come from one `leaf_idx`.
  - `sign_at` skips forward to exactly `p.leaf`, and the skip refuses equal targets.
  - After persisting, `verify_signed_leaf` checks the leaf bytes at offset 7172 equal `p.leaf`. It then fully verifies the signature under an owner derived independently of the cursor state. Any mismatch burns the leaf and releases nothing.
  - Cursor, floor and fence semantics are consistently "next unused leaf".
  - No new issue.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Present safety records with an unrecognized magic or version throw rather than load as absent` — holds (table in A below).
- Inside A: `Inner payload versions are exact-match` — holds.
  - BDS state `SPXB` v1, `ReplayBlob` v1/v2, installation state byte ≤ `ActivatedRecovery` with per-state sizes, ticket role ≤ 3, marker version byte `'2'`, recovery-journal head field count ≤ 2.
- Inside A: `Advisory markers with an unrecognized version degrade toward restriction` — holds except `recovered.marker` (existing issue).
  - `fence.applied` leaves the fence pending.
  - `origin.fresh` and `created.pending` lead to provenance unknown.
  - `vault.fresh` only lowers freshness.
  - `vault.synced` throws on a non-'2' version and stays Tier-2 on a bad MAC.
- Inside A: `Same-seed mnemonic import refuses, rather than wipes, an unrecognized bindings.dat` — holds. `binding_store_seed_matches` returns `Unreadable` on a magic mismatch, which raises `BINDINGS_UNREADABLE` (`wallet_restore.cpp:44-47,146-147`).
- Inside B: `The only in-place migration (SPCINST1→SPCINST2) is lossless` — holds.
- Inside B: `Rewrites replace the old copy only after the new copy is durable` — holds (`atomic_write`, and `RecoveryJournal::commit`).
- Inside B: `A file unreadable in the current format is never rewritten` — holds (`read_own_vault` throws; loaders throw before any persist).
- Inside C: `Every known record's newer version fails closed` — holds.
- Inside C: `Unknown new files and record types are detected before signing` — **gap**; existing issue.
- Inside C: `Unversioned bodies (signing journal, vault writer snapshot, handoff package) reject appended sections` — holds by strict end-of-buffer parsing (`read_recovery_leaves` requires the exact remainder; `p != end` checks).
- Inside D: `One leaf variable drives leaf index, WOTS secret, randomizer and auth path` — holds.
- Inside D: `Forward-skip and cursor semantics have no off-by-one across layers` — holds.
- Inside D: `Post-persist leaf and signature verify gates every release path` — holds. It covers `sign_reserved`, `regenerate_`, cached signatures, `sign_bound_recovery` and the native recovery backend.
- Inside D: `Restored BDS state is strict and bound to its address` — holds.

**Context loaded**:
- Code (wallet core): `wallet/core/src/`:
  - `binding_store.cpp` (load, `decode_signing_journal`, `read_binding_record`, `ReplayBlob::deserialize`, `binding_store_seed_matches`)
  - `recovery_leaves.cpp`, `key_manager_store.cpp`, `key_manager.cpp` (`load_tree`, `apply_leaf_fence`)
  - `xmss_tree.cpp`, `signer.cpp`, `binding_sign.cpp`, `binding.cpp` (`next_leaf_for`, `regenerate_`, `checked_cached_signature`)
  - `leaf_cursor.cpp`, `highwater.cpp`, `vault.cpp` (`scope_match`, `open`, `parse_content`, `decode_ranges`)
  - `recovery_journal.cpp`, `recovery_sign.cpp`, `atomic_file.cpp`, `at_rest.cpp` (header)
- Code (walletd): `wallet/walletd/src/`:
  - `wallet_state_files.cpp`, `wallet_recovery_markers.cpp`, `installation_record.cpp`, `installation_storage.cpp`, `installation.cpp`
  - `wallet_vault_store.cpp`, `handoff_stage.cpp`, `handoff_activation.cpp` (materialize)
  - `wallet_restore.cpp`, `wallet_signer_setup.cpp` (`build_bind_signer`, floor provider), `wallet_unlock.cpp`
  - `wallet_payments.cpp` (`history.dat`), `wallet_commitment_store.cpp`, `wallet_recovery_native.cpp`, `wallet_scan.cpp` (`collect_observed_leaves`)
- Code (node signer library): `node/src/ledger/wallet_abi_shim.cpp`; `node/consensus/xmss_w24.hpp` (`Bds`, `serialize`/`deserialize`, `verify`, `sign_wire`); `node/src/ledger/xmss_verify.cpp`; `wallet/core/include/specie/wallet/abi.h` (sig layout constants).
- Spec: `wallet/docs/file-formats.md` (full). From `spec-statements.md`:
  - `#ws-wr-cursor-monotonic` ("MUST fail closed when cursor state is unavailable")
  - the `wr:cursor` handle-reconciliation statement (line 147: "MUST advance the handle via `specie_xmss_skip_to` to ℓ_next")
  - consensus wire-signature order (line 521) and "Deserialization MUST reject an unsupported version" (line 557)
  - (A3) fixed parameters (line 641)
  - Grep found no normative downgrade or migration rule.
- Failure modes: `failure-modes.md`:
  - lines 421-426 (upgrade/migration)
  - lines 427-436 (unrecognized read collapsed to absent; exact-magic newer equals absent; permissive decoders)
  - lines 140-156, 336-345 (off-by-one, BDS state, leaf/WOTS/auth from different variables, skip inconsistency)
- Prior research: run logs `2026-12-20-1422.md` (parent B and C) and `2026-12-20-process-exclusion-lock-scope-handle-ownership-legacy-records.md`; the related issues named above. I re-derived each step from code myself rather than relying on them.

**Argument summary**:

### A. Unknown or unsupported versions fail closed

Claim (strongest reading): for every file that holds or gates leaf-relevant state, a file that is present but carries a magic, version, state or section this release does not recognise must not be handled like a missing file. That rules out fresh defaults (cursor 0, empty bindings, no floors, no freezes, fresh provenance). It must be refused, or must degrade to a strictly more restrictive state. Adversary: a software change (newer writer) or a local fault. An attacker who can write files without the seed cannot pass the MACs, so the question is how the loaders branch, not forgery.

The common primitive is `read_file_status` (`atomic_file.cpp:117-137`). It returns `Absent` only for ENOENT; every other open failure is `Unreadable`. The boolean `read_file` collapses the two; uses of it are reviewed below.

| Record | Unrecognized / unknown version | Evidence |
|---|---|---|
| `bindings.dat` (`SPCBINDE`) | throw "corrupt binding store (magic/size)". An unknown `ReplayBlob` version (≠1,2) makes `read_binding_record` return nullopt, which throws "malformed binding record". Trailing bytes are not a multiple of 2056 or fail validation, which throws. | `binding_store.cpp:423-458`, `:101-110`, `:364-396`; `recovery_leaves.cpp:49-74` |
| tree cursor (`SPCTREEF`) | throw "unstamped, foreign, or corrupt". The inner BDS `SPXB` version ≠1 makes `Bds::load` return false, so `from_state` returns nullopt and the loader throws "refusing to rebuild at leaf 0". | `key_manager_store.cpp:49-97`; `xmss_w24.hpp:477-481`; `xmss_tree.cpp:105-111` |
| `keychain` (`SPCKEYCH`) | throw "corrupt keychain"; trailing bytes throw | `key_manager_store.cpp:150-209` |
| `keys/highwater` (`SPCHWTR1`) | `highwater_deserialize` returns nullopt, so `highwater_load` throws. Exact length is enforced (`p != signed_len`). | `highwater.cpp:76-133` |
| `ranges.dat` (`SPCRNGE2`, inner `SPCVLTL1`) | throw "invalid signing-range record"; an inner magic mismatch throws "malformed" | `wallet_state_files.cpp:115-143`; `vault.cpp:271-290` |
| `used.dat` / `invoices.dat` | throw "invalid frame or keyed MAC" | `wallet_commitment_store.cpp:29-57` |
| installation record | anything but `SPCINST1`/`SPCINST2` throws. State byte > `ActivatedRecovery` or a wrong per-state size throws. | `installation_record.cpp:38-80`; `installation_storage.cpp:68-109` |
| `device.ticket` (`SPCDEVC1`) | exact size and magic, else throw; role > 3 throws | `installation_storage.cpp:30-41,121-128` |
| recovery journal head (`SPCRECHD`) | `unverified()` throws; field count > 2 throws | `recovery_journal.cpp:84-103` |
| own vault replica (`SPCVAUL2` / `SPCVLTW3`) | an unknown container magic is `Unrelated`, so `open` returns nullopt and `read_own_vault` throws. An unknown plaintext magic or trailing data makes `parse_content` return nullopt, with the same result. | `vault.cpp:306-318,355-384,123-220`; `wallet_vault_store.cpp:88-100` |
| `handoff.stage` (`SPCHNDST`/`SPCHNDRS`) | magic or header mismatch throws `HANDOFF_STAGE_MISMATCH`; the journal tail is strict | `handoff_stage.cpp:37-41,64-92` |
| `seed.enc` (`ucaead01`, ver 1) | `at_rest_read` returns nullopt. Unlock fails; import treats it as "prior wallet exists" (`prior_wallet_exists`) and requires `overwrite=true` unless records verify. | `at_rest.cpp:117-124`; `wallet_restore.cpp:118-141` |
| `vault.location` (legacy) | refused on presence | `wallet_signer_setup.cpp:219-220` |
| `vault.synced` | byte 7 ≠ '2' throws; a bad MAC stays Tier-2 (restrictive) | `wallet_recovery_markers.cpp:378-415` |
| `fence.applied` | treated as fence pending (restrictive) | `:417-432` |
| `origin.fresh`, `created.pending` | provenance unknown (restrictive) | `:319-333`, `wallet_unlock.cpp:151-185` |
| `vault.fresh` | ignored; only lowers freshness (restrictive) | `:123-140` |
| `recovered.marker` | ignored as absent; restrictive unless an authentic `origin.fresh` survives. Existing issue `recovered-marker-auth-failure-treated-as-absent`. | `:335-370` |
| `backup.pending` | returns "not pending" (permissive). Gates only automatic twin sweeps and the onboarding resume prompt. Out of scope. | `:154-161`; `wallet_rpc_sweeps.cpp:98-100` |
| `history.dat` | ignored, then overwritten by the next `persist_outbound` (fresh defaults). Payment history only. Out of scope. | `wallet_payments.cpp:33-82` |

Two loaders catch errors, and both arm restriction:
- `trusted_highwater_present` (`wallet_recovery_markers.cpp:76-84`) returns false on a throw, which only arms the lost-state freeze (`maybe_mark_recovery_pending`).
- `wallet_unlock`'s outer catch (`wallet_unlock.cpp:187-195`) locks the wallet.

Same-seed import path:
- `local_restore_state` classifies an unrecognized `bindings.dat` as `Unreadable` and raises `BINDINGS_UNREADABLE` (`wallet_restore.cpp:44-47,146-147`).
- A newer-version record whose MAC verifies counts as `verified`, so `resume_device` preserves all files with no wipe.
- A wipe (`replace_local_state`) needs `unmatched`, plus `overwrite=true` when prior state exists.

Failure-mode cross-check:
- "Unrecognized version treated as absent" (line 423): closes for every safety record.
- "Exact-magic so newer = absent" (line 432): closes. A present file with a wrong magic throws; the only exception is the `recovered.marker` case already filed.
- "Read helper collapses missing and unreadable" (line 431): `read_file` is used only for markers whose absent branch is restrictive, plus `backup.pending`, `history.dat` and `seed.fp`, which are not signing state.

Confirming test: for each file in the table, write the same bytes with the magic's last byte changed ('2'→'3', '1'→'2'), call `walletunlock`, and assert unlock fails or `provenance=UNKNOWN`, and that the next `send` is refused. Apply the same mutation to the BDS inner version (byte 4 of the decrypted tree body) through a test hook.

### B. Migration is lossless and write-ahead

Claim: whenever a release rewrites a record from an older format, every field survives, and the old copy is not lost before the new copy is durable.

1. **Inventory of migrations.** A search of `core/src` and `walletd/src` for legacy, migrate, upgrade, reseal and version handling finds one in-place format migration: the `SPCINST1` installation record. All other older formats are refused, not migrated:
   - unscoped `SPCVAULF`: `Indeterminate`, so not opened
   - v1 markers: degrade (see A)
   - cleartext tree cursors: refused (`key_manager_store.cpp:80-85`)
   - development plaintext journals: refused (file-formats.md)
   - `vault.location`: refused
   - pre-freeze journal bodies: `read_signing_freezes` fails and the load throws
   - The watch-only manifest is regenerated, but it is not signing state.
2. **`SPCINST1` → `SPCINST2` is lossless.**
   - `read_installation_record` takes `data` as every byte after the legacy magic (`installation_record.cpp:49-52`) and sets `known_history=false`.
   - `encode` writes `data` length-prefixed, then the flag, then the account inventory (`:16-30`). The size bound is `data.size() ≤ header+255` (`installation_storage.cpp:83`), far below `UINT16_MAX`.
   - `known_history` is forced true only for `Unclaimed`/`AwaitingHandoff`, which require an empty inventory (`:104-107`). A v1 record has none, so no history claim is invented for leased states.
   - `network_record` rejects v1 for `Installing`/`Activated`/recovery states, because those require `known_history`.
3. **Write-ahead.**
   - Every rewrite goes through `atomic_write`: unique `O_EXCL|O_NOFOLLOW` temp file, full write, fsync (`F_FULLFSYNC` on macOS), rename over the target, directory fsync (`atomic_file.cpp:67-115`). The old copy disappears only by the atomic rename, after the new bytes are durable.
   - Recovery journal publication (`recovery_journal.cpp:137-148`) runs in this order:
     1. Durable `bindings.dat.next`.
     2. Durable head naming its hash.
     3. Rename to `bindings.dat`, then directory sync.
   - `reconcile` (`:117-129`) completes an interrupted promote only when `.next` matches the head hash. Otherwise it fails as unverified.
4. **No clobber of unreadable state.**
   - Every rewrite of a signing file is preceded by a successful load in the same process: bindings via `load()`, the tree via `read_tree`, ranges via `load_ranges`, the vault via `read_own_vault` in `seal_vault_merged` (`wallet_vault_store.cpp:160-184`).
   - Each of those loads throws on an unrecognized format, so an unreadable file is never overwritten.
   - The only deliberate wipe is `restore_from_mnemonic`'s `replace_local_state`, which is user-armed. It writes `restore.pending` first (`wallet_restore.cpp:187-198`).

Failure-mode cross-check:
- "Migration rewrites without carrying every field, or before the new copy is durable" (line 424): closes.
- "Bindings migrated or deleted while the leaf could still matter" (line 123): no migration touches bindings.

Confirming test: crash-hook (`set_crash_hook`) at `pre_rename` and `post_rename` during the first `record.save` of a `SPCINST1` fixture. Then reopen and assert either the original v1 or a v2 with identical `data` and `known_history=false`.

### C. Downgrade fails closed

Claim: a release must not sign from a data directory, vault, backup or package that carries records it cannot fully interpret.

1. **Known records under a newer version.** Each is refused or degrades restrictively, as shown in A. Specifically:
   - a newer outer magic throws (bindings, tree, keychain, highwater, ranges, used, invoices, installation, ticket, journal head, vault container and plaintext, handoff package);
   - a newer installation state byte throws (`state > ActivatedRecovery`);
   - a newer ticket role throws;
   - a newer `ReplayBlob` version (3+) makes the whole binding store fail to load, and makes vault import fail;
   - a newer BDS state version throws;
   - a newer marker version byte degrades restrictively (or throws for `vault.synced`).
2. **Appended sections inside unversioned bodies.**
   - The signing journal, vault writer snapshot and handoff body have no inner version. Forward compatibility rests on strict end-of-buffer parsing: `read_recovery_leaves` needs the remainder to be a whole number of 2056-byte records, each with branch ≤ 1 and a non-empty bitmap (`recovery_leaves.cpp:49-74`).
   - A newer release appending any other section is therefore refused. It is accepted only if the new bytes happen to form valid recovery-leaf records, which a deliberate format change would not produce.
   - Binding-record tag bits are fully allocated (count is 6 bits, plus the two flags), so a new flag cannot be silently dropped.
3. **Files and record types this release predates.**
   - No directory-level format epoch or required-feature marker exists. A search for `format_version`/`FORMAT_EPOCH`/`min_version` finds none.
   - A newer release's new safety file (in the datadir, keys dir or per-OS-user installation dir), or a re-keyed tree-file layout, would be invisible. Tree files are resolved by path only, so ENOENT yields a fresh leaf-0 tree, bounded only by bindings and highwater.
   - **Gap, already filed** as `datadir-has-no-format-epoch-so-downgrade-is-undetected` (Info, anchored to this sub-property). Not re-filed.
4. **Packages.** The handoff package magic is exact (`handoff_stage.cpp:37-41`). An older receiver refuses a newer package, so it stays inactive until upgraded. That costs liveness, not safety.

Confirming test, as in the existing issue: plant `keys/feature.N+1` or a `FORMAT` file with a higher epoch. Assert that `walletunlock` and `send` still succeed today, which demonstrates the gap.

### D. Signature encodes the reserved leaf

Claim: for every released signature, the `leaf_index` field, the WOTS+ key used, and the auth path all correspond to `p.leaf` of the committed binding. No layer (walletcore, shim, BDS) can shift by one.

1. **Reservation to signing coordinate.**
   - `bind_and_sign` requires `p.leaf == next_leaf_for(...)` (`binding_sign.cpp:44-48`).
   - `bind_inputs` builds `Path{change, index, uint32_t(leaf)}` from `next_leaf_for` (`:84-86`). The value is less than `LEAF_CAPACITY` by `next_leaf` (`leaf_cursor.cpp:31-56`), so the cast cannot truncate.
   - `reserve` durably commits the batch, then `sign_reserved(p)` signs exactly `p.leaf` with `map_.at(p).dig` (`binding_sign.cpp:120-152`).
2. **Cursor reconciliation, with no off-by-one.**
   - `XmssTree::sign_at`: if `leaf < cursor`, it throws `LeafBehindCursor`. If `leaf > cursor`, it calls `specie_xmss_skip_to(leaf)` (`xmss_tree.cpp:174-196`).
   - The shim refuses `leaf <= leaf_idx` and `leaf >= 2^16` (`wallet_abi_shim.cpp:252-262`).
   - `Bds::skip_to` advances until `leaf_idx == leaf` (`xmss_w24.hpp:388-393`). So at `specie_xmss_sign`, `leaf_idx == p.leaf`, which matches spec `wr:cursor` ("advance the handle via `specie_xmss_skip_to` to ℓ_next").
   - All layers use "next unused leaf" semantics:
     - `next_leaf_for` = max(range.lo, highest bound + 1, tree cursor, floor);
     - the persist callback raises highwater to the post-sign cursor (`leaf+1`) (`wallet_signer_setup.cpp:184-190`);
     - `observed_leaf_floor_in` returns `leaf+1` (`leaf_cursor.cpp:11-25`);
     - handoff floors use `*leaf + 1` (`handoff_activation.cpp:94-96`);
     - `apply_leaf_fence` skips to `fence` (the next usable leaf) or exhausts at `LEAF_CAPACITY` (`key_manager.cpp:85-104`).
3. **One variable for every part of the signature.**
   - `Bds::sign` (`xmss_w24.hpp:359-371`) sets `leaf = leaf_idx`. From it come `wots_sk(sk_seed, leaf)`, `wots_kp_for_leaf(kp, leaf)` and `sig.leaf_index = leaf`, and `sig.auth = auth` is the BDS path maintained for `leaf_idx`. `advance()` runs only after these are copied.
   - BDS traversal is the standard k=2 algorithm. Skips call the same `advance()` as sequential signing, so no separate code path exists for skips.
4. **Independent check before release.**
   - `persist(save())` runs, then `verify_signed_leaf` (`signer.cpp:14-26`) does two checks:
     - it reads the u32 at `SPECIE_SIG_LEAF_OFFSET` = 6404 + 16·48 = 7172 and requires it to equal `leaf`;
     - it calls `specie_sig_verify(owner, msg, sig)`.
   - The layout matches `serialize`: σ (133·48) ‖ kp (5·4) ‖ auth (16·48) ‖ leaf_index ‖ kp_tree (4·4), total 7192 (`xmss_w24.hpp:198-220`; `abi.h:27-30`).
   - `specie_sig_verify` (the weak C++ symbol; walletd does not link the Rust strong symbol, per run 1422) calls `VerifyTxSig`, then `verify_wire`. That folds the auth path using `sig.leaf_index` bits and tree tweaks (`xmss_w24.hpp:164-183`), so a path for any other leaf fails to reach the root.
   - `owner` is `expected_owner(p)`: the MAC'd keychain root, or `owner_root_for_seed`, independent of the loaded BDS state.
   - On any mismatch the cursor has already been persisted past the leaf, so the leaf is burned and nothing is released.
5. **Other release paths.**
   - `regenerate_` (`binding.cpp:225-239`) builds a fresh tree from the seed and calls `sign_at(p.leaf, bound dig)`. That is the same skip, sign and verify chain, so re-signing yields the byte-identical signature.
   - Cached signatures are re-verified by `checked_cached_signature` (`:208-223`).
   - Recovery: `sign_bound_recovery` uses either `sign_at` on a fresh tree, or `native_recovery_signature`, which is `sign_wire(sk_seed, kp, leaf_, digest)` with a disaster-band range check (`wallet_recovery_native.cpp:12-24`). Both then pass `verify_signed_leaf` (`recovery_sign.cpp:105-120`).
   - The stateless `specie_sig_sign` (leaf 0) has no production caller (existing Info issue).
6. **BDS restore.**
   - `Bds::load` (`xmss_w24.hpp:445-541`) checks magic `SPXB` and version 1, the (h,k) constraints and `leaf_idx ≤ 2^h`, that limbs are below P, that stack usage equals the stack length, and that no bytes trail.
   - The shim additionally requires `h == 16` (`wallet_abi_shim.cpp:305-318`).
   - The state is AEAD-sealed with the address `(change, index)` in the AAD (`key_manager_store.cpp:76-85`), so it cannot be swapped between addresses.
   - Saved state is always captured after `advance()` completes.
   - An exhausted state (`leaf_idx == 2^16`) is refused by `specie_xmss_sign` (`:231-232`).

Failure-mode cross-check, all closed:
- "Leaf index, WOTS secret and auth path from different variables" (line 335)
- "BDS path for the wrong leaf after skips, loads or exhaustion" (line 340): closed by construction plus post-verify
- "Off-by-one next vs last" (line 143)
- "Forward skip equality inconsistent across layers" (line 332): `XmssTree::skip_to` treats equality as a no-op, while `sign_at` and the shim refuse equality. Both callers check `leaf > cur` first, so the behaviour is consistent.
- "Width mismatch" (line 145): the u32 leaf in the signature compares against a u64 that is below 2^16.
- "Loaded state internally inconsistent" (line 153): caught by post-verify, so it burns rather than releases.

Confirming test: a fault injection that corrupts `auth[3]` in a saved BDS state, applied through the in-process handle via a test hook rather than the AEAD file. Then call `bind_and_sign`. Assert `SIGNATURE_VERIFICATION_FAILED`, the persisted cursor equals `leaf+1`, and the binding is retained. Also sweep `skip_to` targets {cur+1, cur+2, 2^k boundaries, 49151, 49152, 65535} and assert that `sig[7172..7176] == target` and verify passes.

**Issues filed**: none. Related existing issues re-confirmed:
- `datadir-has-no-format-epoch-so-downgrade-is-undetected` (C)
- `recovered-marker-auth-failure-treated-as-absent` (A, advisory-marker sub-leaf)
- `absent-tree-cursor-and-highwater-read-as-first-use` (C, path-only tree files)
- `signer-library-exposes-stateless-leaf0-and-in-memory-modes` (D, residual library surface)

**Unanchored findings**: none.

**Out-of-scope observations** (not filed; no leaf reuse or custody-key exposure):
- `history.dat` with an unrecognized version, or a bad MAC, is logged and ignored (`wallet_payments.cpp:57-62`). The next `record_outbound` then overwrites it with only new entries. This is exactly the "treated as absent and replaced with fresh defaults" pattern, but for payment history.
  - `paid_invoices` is also rebuilt from bindings and the strict `invoices.dat`, so double-pay protection does not depend on it.
- `backup.pending` with an unrecognized version, or a bad MAC, reads as "not pending" (`wallet_recovery_markers.cpp:154-161`). That re-enables automatic twin sweeps and hides the onboarding resume prompt before the phrase backup is confirmed. The custody effect is weak: it is a UI nudge, not a signing gate.
- `verify_wire` takes the per-leaf WOTS randomizer `wots_kp` from the signature, without recomputing it from `(kp_tree, leaf_index)`. Soundness rests on preimage resistance of the leaf compression, since the leaf position is still bound by the tree tweaks. This is a consensus-verifier design point, not a wallet issue.

**Items to add to enumeration lists** (not applied, per operator instruction):
- **To `security-properties.md`**:
  - Under "Upgrade and format migration": `Record bodies without an inner version reject appended or unknown sections — the signing journal, vault writer snapshot and handoff package parse strictly to end of buffer so a newer section cannot be silently skipped.`
  - Under "Signer library correctness": `Released signatures pass a post-persist leaf-and-root check on every release path (fresh sign, regenerate, cache, recovery backend).`
- **To `failure-modes.md`**:
  - `A best-effort record (history, backup-pending) that fails authentication or has an unrecognized version is ignored and then overwritten by the next write, erasing it.`
  - `An unversioned record body relies on strict trailing-byte rejection for forward compatibility; a decoder that tolerates trailing bytes would silently drop sections a newer release appends.`
- **To `code-locations.md`**:
  - `wallet/core/src/recovery_leaves.cpp: read_recovery_leaves (strict end-of-buffer)`
  - `node/consensus/xmss_w24.hpp: Bds::save / Bds::load (SPXB v1)`
  - `wallet/walletd/src/wallet_payments.cpp: load_outbound / persist_outbound`
  - `wallet/walletd/src/wallet_recovery_markers.cpp: backup_pending, trusted_highwater_present`
  - `wallet/walletd/src/wallet_restore.cpp: local_restore_state`
  - `wallet/walletd/src/wallet_recovery_native.cpp: native_recovery_signature`
  - `wallet/core/include/specie/wallet/abi.h: SPECIE_SIG_LEAF_OFFSET`
- **To `spec-statements.md`**:
  - `wallet/docs/file-formats.md`: "The loaders reject a wrong magic, bad authentication or malformed records" and "Previous plaintext development journals are refused and preserved" (informative, but these state the intended version behaviour).

**Missing from targets**: there is no earlier release (pre-0.1.0) of the wallet to check real downgrade or migration pairs against. It is not expected to exist.

**Ambiguities / uncertainties**:
- For A, I read "fail closed" as "refuse or degrade restrictively". Advisory markers deliberately degrade rather than throw. If the coordinator wants strict throw-only semantics, `fence.applied`, `origin.fresh`, `vault.fresh` and `recovered.marker` all deviate. Only the last is permissive in any reachable combination, and it is already filed.
- For C, I relied on the existing Info issue rather than filing a duplicate. Its severity depends on whether maintainers commit to a forward-compatibility scheme before the first format change.
- All conclusions are static; there was no build. The confirming tests are listed per item.
