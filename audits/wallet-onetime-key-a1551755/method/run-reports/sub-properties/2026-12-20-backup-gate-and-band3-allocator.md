# Sub-property Audit Run: backup gate on every release path, and the Band-3 allocator (cache, exclusion set, draw)

**Batch**: `security-properties.md` line 40 (Write-ahead durability / Backup vault updated before first broadcast / "Every release path honors the backup gate") and lines 58-60 (Disaster-recovery evacuation / Band-3 leaf allocation excludes every possibly-used leaf / three children).

Target: `targets/specie/specie` @ a1551755. All conclusions come from reading the code. Nothing was built or run.

## Items audited
(Readback of the dispatch labels, with each description echoed in parentheses.)

- A (Every release path honors the backup gate): **the argument closes.** Every ordinary signature reaches the node only through `PreparedSpend::broadcast` (`wallet_spend.cpp:202`) or `replay_payments` (`wallet_replay.cpp:228`). `PreparedSpend` can only be built after `autosave_vault(w, true, true)` succeeds (`wallet_spend.cpp:173`). An unlocked replay calls `autosave_vault(w,false,true)` before each broadcast (`wallet_replay.cpp:294-295`). A locked replay sends only wires that `persist_wire` wrote after a successful save. Recovery installations cannot configure a vault, so their gate is the journal-plus-head commit. No gap filed. One fragility is noted below.
- B (Disaster-band subtree cache is verified before use): **the argument closes, and the claim is vacuous in the shipped code.** No upper-subtree cache exists. Band-3 signing in walletd always uses `native_recovery_signature` (`wallet_recovery_native.cpp:12`). That function regenerates the whole tree from the seed through `specie_xmss::sign_wire` (`xmss_w24.hpp:278-290`, full `keygen`), and the result is checked by `verify_signed_leaf` against the owner root. The test-only `SPECIE_TEST_TREE_CACHE` is unreachable from `sign_bound_recovery`, because the backend is always set when a recovery destination exists (`wallet_signer_setup.cpp:177-182`).
- C (Band-3 exclusion set is complete): **the argument closes for the completeness and blocking claims.** Durable reservations, authenticated imports, chain observations and mempool observations all reach `recovery_leaves_` before the draw, and every node read failure throws. The one weakness is the known one: observations from the node are not authenticated. That is already filed as `node-reported-mempool-band3-leaves-permanently-consume-disaster-band` (liveness only). No new issue.
- D (Band-3 allocation is uniform, without replacement and isolated from the ordinary cursor): **the argument closes.** The draw is `randombytes_uniform(count)` (libsodium CSPRNG, no modulo bias), and the code walks to the rank-th unset bit. The used bit is set and committed through `persist_records` before signing, and reopen reloads it. `sign_recovery_leaf` never touches the tree cursor, the tree-state persister or the high-water floor.

## Items deferred
- None.

## Items skipped
- None.

## Sub-leaves identified
- Inside A: `A locked-wallet rebroadcast sends only wires whose binding's backup write already succeeded` (invariant: `persist_wire` is called only after `autosave_vault` succeeded). **Holds today.** Writers of `pending/*.wire`: `PreparedSpend::broadcast` (runs after the `PreparedSpend::sign` autosave) and handoff `materialize` (copies source wires the source had already backed up). Nothing re-checks this at replay time, so the property holds because of where the writers sit, not because replay enforces it. Recorded as a fragility; see Notes.
- Inside A: `A signature produced before a failed backup cannot be released without a later successful backup`. **Holds.** When `autosave_vault` throws, `PreparedSpend` is never built and the local `SignedTx` is destroyed. The signature stays in `BindOnceSigner::sig_cache_` (memory only). The only way to release it is `resign`, called from `reconstruct_wire` in `replay_payments`, and that path requires `w.signer` and runs `autosave_vault(required)` before broadcasting. Signing is deterministic, so keeping the signature in memory leaks nothing new.
- Inside A: `The recovery release path's gate is the recovery journal and head commit, because recovery installations cannot hold a vault`. **Holds.** `build_bind_signer` clears `vault_path` and refuses a vault directory for recovery (`wallet_signer_setup.cpp:199-207`). `autosave_vault` → `require_vault_writer` throws `RECOVERY_ONLY`. `sign_recovery_leaf` commits via `persist_records` → `RecoveryJournal::commit` before calling `sign_bound_recovery`.
- Inside C: `Exclusion set is refreshed against the node immediately before the draw, and the quote ID binds it`. **Holds.** `signrecoverysweep` calls `current_recovery_quote` before and after the console confirmation (`wallet_rpc_recovery_review.cpp:84,95`). Each call re-reads the mempool, adopts new observations durably (`adopt_bindings`, `wallet_rpc_recovery_preview.cpp:101-105`), and only then compares the quote ID. The ID hashes `known.to_string()`, the bitmap itself (`:30-33,192-194`). So a new Band-3 observation aborts the batch with `RECOVERY_QUOTE_CHANGED` and stays recorded.
- Inside D: `Draw failure after the random choice leaves no state change`. **Holds.** The `logic_error` check against `map_.contains(path)` (`recovery_sign.cpp:200-202`) comes before `storage_failed_ = true` and before `persist_records`. Only the copies `next_bindings` and `next_leaves` have been modified at that point.

## Context loaded
- **Spec:** `#ws-write-ahead-persistence`, `#rt-durable-save-before-send`, `#ws-wr-cursor-recovery-band-allocation`, `#ws-wr-cursor-verified-resumption`, `#bx-evac-leaf-selection`, `#bx-band3-subtree-cache-verify`, `#bx-instantiation-bands`, `#ff-recovery-leaf-bitmap`, `#ff-recovery-journal-publication`, `#ws-wr-restore-path2-disaster`, `#ws-union-merge-pure`.
- **Failure modes:** lines 171-184 (Band-3 draw, cache, exclusion, uniformity, ordinary-cursor isolation), 236-242 (backup before broadcast, background, cached wires, retained signatures, recovery path), 18, 63, 112.
- **Code, wallet-core:** `recovery.{h,cpp}`, `recovery_leaves.{h,cpp}`, `recovery_scan.h`, `recovery_sign.cpp`, `binding.cpp` (constructor, `expected_owner`, `next_leaf_for`, `adopt_bindings`, `recovery_records_for`), `binding_store.cpp` (`decode_signing_journal`, `persist_records`, `load`), `binding_sign.cpp` (`bind_inputs`), `xmss_tree.{h,cpp}`, `coin_tracker.cpp` (`process_block` leaf observation, `observed_recovery_leaves`), `leaf_cursor.cpp` (`observed_leaf_floor_in`), `vault.cpp` (`Vault::merge`).
- **Code, walletd:** `wallet_spend.cpp`, `wallet_replay.cpp`, `wallet_rpc_history.cpp` (`rebroadcast`), `wallet_rpc_payment.cpp`, `wallet_rpc_bridge.cpp`, `wallet_rpc_sweeps.cpp` (`sweep_selected`, `sweep_ready_twins`, consolidation), `wallet_rpc_context.cpp` (`wallet_sync_tick`), `wallet_vault_store.cpp` (`autosave_vault`, `import_vault`, `merge_and_freeze`, `adopt_vault_payments`), `wallet_signer_setup.cpp` (`build_bind_signer`), `wallet_scan.cpp`, `wallet_rpc_recovery_preview.cpp`, `wallet_rpc_recovery_review.cpp`, `wallet_recovery_native.cpp`, `handoff_replay.cpp`, `handoff_activation.cpp` (`materialize`), `real_chain_client.cpp` (`read_mempool`, `get_mempool`, `broadcast`), `wallet_cli.cpp` (checked: an RPC client only, no signing).
- **Node:** `node/consensus/xmss_w24.hpp` (`sign_wire`).

## Argument summary

### A — Every release path honors the backup gate
**Claim (strongest reading).** For every byte sequence containing a WOTS+/XMSS signature that walletd sends to a node (or returns to a caller), a durable write of the configured backup vault containing that signature's binding has succeeded. On a recovery installation the configured durability target is the recovery journal plus head. If that write fails, the signature leaves only after a later successful write. The adversary may inject crashes, make the backup folder fail or become unreadable, and call any RPC its credential permits.

**Step 1. Enumerate release sinks.** `grep` finds two calls to `chain->broadcast`: `wallet_spend.cpp:207` (`PreparedSpend::broadcast`) and `wallet_replay.cpp:299` (`replay_payments`). No RPC returns signed hex: every result exposes only `wire_bytes`. The CLI and the Tauri shell sign nothing locally. Handoff moves wires between installations: `collect_handoff_wires` checks them without re-signing, and `materialize` writes them to the receiver's `pending/`.

**Step 2. Callers of `PreparedSpend::broadcast`.** These are payment (`wallet_rpc_payment.cpp:292`), bridge lock (`wallet_rpc_bridge.cpp:167`), owner sweep and the background `sweep_ready_twins` (`wallet_rpc_sweeps.cpp:83`, through `sweep_selected`), consolidation (`:211`), and recovery (`wallet_rpc_recovery_review.cpp:99`). Every ordinary-kind instance comes from `PreparedSpend::sign`. That function calls `sign_tx`, then `autosave_vault(w, true, /*required*/ true)` (`wallet_spend.cpp:173`), then re-checks freezes, and only then constructs `PreparedSpend` (`:180`). With `required=true`, `autosave_vault` rethrows every failure: vault unavailable, a missing own replica, a seal failure or an `atomic_write` failure (`wallet_vault_store.cpp:220-245`). It writes a snapshot sealed from `signer->journal_snapshot()`, which already holds the new binding, because `reserve` persisted it before signing. When autosave fails, the exception unwinds before `PreparedSpend` exists, so no wire is serialized and `persist_wire` is never reached. That satisfies `#ws-write-ahead-persistence` ("A failed durability write MUST leave the inputs bound and withhold the transaction"). The background tick (`wallet_sync_tick` → `sweep_ready_twins`) uses the same function and catches only `UniValue` errors and `std::exception` after the throw, so nothing is broadcast after a failure.

**Step 3. `replay_payments`.**
- (a) With an unlocked ordinary signer, every target, whether a disk wire or a wire reconstructed through `resign`, is preceded by `autosave_vault(w,false,true)` (`wallet_replay.cpp:294-295`). This is the path `#rt-durable-save-before-send` prescribes ("use exact rebroadcast once the binding has been backed up").
- (b) With a locked wallet (`!w.signer`), journal reconstruction is skipped (`needs_journal && w.signer`, `:246`). Only `pending/*.wire` files are sent, and no autosave runs. This is safe because of the sub-leaf invariant: a wire is persisted only in `PreparedSpend::broadcast`, which runs after a successful autosave, and in handoff `materialize`, which copies wires the source persisted after its own successful autosave. Locked replay is also refused for recovery and handoff-receiver tickets (`:235`).
- (c) On a recovery signer, disk wires are ignored (`:239`) and no autosave runs. Recovery bindings are released only after `persist_records` committed them through `RecoveryJournal::commit`.

**Step 4. Recovery release.** `PreparedSpend::recovery` → `sign_recovery_leaf` sets `storage_failed_ = true`, calls `persist_records(next_bindings, next_leaves, coverage, blind_repeat)` (recovery journal commit with head), swaps the in-memory maps, clears the flag, and only then calls `sign_bound_recovery` (`recovery_sign.cpp:210-224`). Recovery installations are barred from configuring a vault (`wallet_signer_setup.cpp:199-207`; `select_vault_directory` and `autosave_vault` both refuse with `RECOVERY_ONLY`), so the journal plus head is the whole durability target. `PreparedSpend::broadcast` skips `persist_wire` for recovery (`wallet_spend.cpp:205`).

**Step 5. Handoff.** The source exports wires after verifying each against its binding (`handoff_replay.cpp:26-76`). The receiver writes the bindings to its own vault inside `materialize` (`handoff_activation.cpp:162-169`). It writes the wires (`:152-153`) just before that vault write. If the vault write fails, activation throws and the receiver ticket stays a receiver ticket, so locked replay refuses (`wallet_replay.cpp:235`). In either case each wire's binding was already backed up on the source.

**Step 6. Retention.** The signature survives a failed autosave only in `sig_cache_`, in memory. Step 3(a) is the only way to release it, and it re-runs the gate.

**Failure-mode cross-check.**
- 237 ("non-fatal on some signing path"): not present. Every signing caller passes `required=true`; only `import_vault` and `merge_vault` use the non-fatal mode, and neither releases anything.
- 239 (background path): covered by Step 2.
- 240 (wires rebroadcast without re-check): the locked path does not re-check; see the fragility in Notes.
- 241 (retained signature): covered by Step 6.
- 242 (recovery path): covered by Step 4.
- 238 (sync-folder write treated as off-device): out of this item's scope; already a separate property.

### B — Disaster-band subtree cache is verified before use
**Claim.** If cached upper-subtree data (the two 48-byte siblings of `#bx-band3-subtree-cache-verify`) is ever used to rebuild the Band-3 subtree, the wallet folds it and checks it against `pk` before allocating or committing a leaf, and on mismatch it falls back without burning a leaf.

**Argument.**
1. Search for cached sibling or subtree data. No such field exists in `VaultContent`, the keychain manifest, the watch-only record or the journal. `grep subtree|cache` finds only the `SPECIE_TEST_TREE_CACHE` full-tree BDS cache (`xmss_tree.cpp:59-102`) and the owner-root memo in `recovery.cpp` (keyed by SHA-256 of the seed, holding derived roots and no tree data).
2. Band-3 signing goes through `sign_bound_recovery`. That function requires `recovery_destination_`, and walletd always installs `native_recovery_signature` when a destination exists (`wallet_signer_setup.cpp:177-182`). The native backend calls `sign_wire`, which runs a full `keygen((int)H, sk_seed, kp_tree)` for the auth path (`xmss_w24.hpp:278-290`). No cached data is involved, and `verify_signed_leaf(owner, dig, leaf, sig)` checks the signature against the owner root (`recovery_sign.cpp:112`).
3. The `XmssTree` path, which does honor the test cache, is reached in recovery only when `recovery_backend_` is null. That cannot happen while `recovery_destination_` is set in walletd. The fallback in `regenerate_` (used by `resign`) builds an `XmssTree`, signs only the already-bound digest, and verifies against the expected owner.
4. The expected owner is `owner_for_` → `km->allocated_roots` or `owner_root_for_seed` (`wallet_signer_setup.cpp:192-200`). A wrong root would fail verification after commit and burn the leaf. That is fail-closed (no reuse), and it can only happen through a corrupted root map, not a cache.

**Conclusion.** No cache is used, so the spec's fold-and-check step is not implemented and not needed. The property holds without it. If a cache is added later, this item must be re-argued.

### C — Band-3 exclusion set is complete
**Claim.** At the moment `sample_recovery_leaf` runs for a (change, index), the bitmap it receives contains every Band-3 index from (i) durable local reservations (journal bindings and bits), (ii) authenticated imports (vault import, handoff package), (iii) the synchronized chain, and (iv) the node's current mempool. Any node read failure prevents the draw.

**Argument.**
1. **The draw input** is `next_leaves = recovery_leaves_` (`recovery_sign.cpp:196-199`), keyed by (change, index) inside the account's signer. A batch's inputs all belong to the single quoted source, because `current_recovery_quote` filters `coin.owner != *owner`.
2. **(i) Durable reservations.** `load()` → `decode_signing_journal` reads the bitmap records, then runs `record_recovery_path` over every binding with leaf ≥ 49152 (`binding_store.cpp:391-394`). After load, every Band-3 binding therefore has its bit set. New reservations set the bit inside the same `persist_records` commit. As a backstop, a drawn leaf that has a binding but no bit throws before any state change (`recovery_sign.cpp:200-202`).
3. **(ii) Imports.** `import_vault` → `Vault::merge` unions incoming bits and the paths of incoming bindings (`vault.cpp:390-395`) → `adopt_vault_payments` → `signer->adopt_bindings(merged.bindings, merged.recovery_leaves)`, which persists. On a replay conflict, `merge_and_freeze` still adopts `error.recovery_leaves`. Handoff `materialize` adopts `state.journal.recovery_leaves`, adds `view.recovery_leaves(owner)` from a fresh scan, and checkpoints.
4. **(iii) Chain.**
   - The initial restore scan (`scan_wallet`, `apply_wallet_scan`) builds `ScanRecoveryView` from genesis with linked blocks (`recovery_scan.h:52-104`).
   - `recover()` records Band-3 leaves for touched owners and rejects out-of-band values.
   - `apply_wallet_scan` adds `view.recovery_leaves` for every allocated root, including roots beyond the gap (`wallet_scan.cpp:179-182`), and adopts durably (`:188-191`).
   - Afterwards, `sync_logged` → `collect_observed_leaves` → `adopt_bindings` runs on every tick, also in recovery mode (`wallet_scan.cpp:250-254`). `CoinTracker` never clears `observed_leaves_` on disconnect, and the signer's bits are monotone.
   - The quote additionally ORs `tracker->observed_recovery_leaves(*owner)` into the bitmap (`wallet_rpc_recovery_preview.cpp:73`).
5. **(iv) Mempool.** `current_recovery_quote` reads `recovery_mempool`, which wraps every exception as `MEMPOOL_UNAVAILABLE`, and sets bits for the source and for other wallet roots (`:86-100`). It adopts them durably before comparing the quote ID (`:101-105`). `signrecoverysweep` runs this read again after confirmation and right before signing (`wallet_rpc_recovery_review.cpp:95`).
6. **Blocking on read failure.**
   - `read_mempool` throws on a non-array, a duplicate, a missing or mismatched transaction, or an empty input list (`real_chain_client.cpp:388-404`).
   - Block reads throw inside `ScanRecoveryView` and tracker sync.
   - The quote requires `tracker->last_scanned() == tip`, a matching tip hash, a synced node, no pruning on recovery, no `chain_check_pending` or `chain_diverged`, and `recovered_height ≥ 0` (`:55-70,145-147`).
   - A spend that lacks a valid `leaf_index` (in blocks, `has_unindexed_spend`; in the mempool, `missing_index`) refuses with `RESTORE_UNFENCED`, and the restore scan refuses on `unfenced_spent`.
7. **Account scoping.** Observations keyed to another account throw (`wallet_scan.cpp:184-185`).

**Residual risk, accepted by the design.** A lying or eclipsing node can withhold Band-3 spends altogether. The code cannot detect that. The spec puts it in the human attestation plus uniform-draw collision bound (`#bx-limitations`, `recovery_scan.h` header comment). It is not a read failure, so it does not contradict "blocking on any node read failure".

**Known weakness, already filed.** Node-reported leaf indices are adopted without verifying the signature. This only adds bits (liveness and exhaustion, BlindRepeat downgrade) and cannot cause reuse. It is covered by `node-reported-mempool-band3-leaves-permanently-consume-disaster-band`.

### D — Band-3 allocation is uniform, without replacement and isolated from the ordinary cursor
**Uniform.**
- `sample_recovery_leaf` computes `count = 16384 − popcount`, refuses when `count == 0`, calls `sodium_init()` and checks the result, then draws `rank = randombytes_uniform(count)`. libsodium's function rejects biased samples, so there is no modulo bias, and the generator is the OS CSPRNG.
- The code then returns the rank-th unset index in ascending order (`recovery_sign.cpp:38-49`). The `rank-- == 0` post-decrement selects exactly the 0-based rank-th clear bit, so every free index has probability 1/count.
- No `randombytes_set_implementation` or deterministic RNG exists outside tests or vendor code.

**Without replacement within a batch.** `paths` is keyed by address, so there is one draw per address per batch. Inputs that share an address reuse the same signature under one digest (`recovery_sign.cpp:217-223`).

**Without replacement across batches.**
- The draw sets `used.set(...)` in `next_leaves`.
- `persist_records` commits bits, bindings and coverage atomically through `RecoveryJournal` (head-selected) before `sign_bound_recovery`.
- If the commit fails, `storage_failed_` stays true, `recovery_use()` returns `Unverified`, and signing is refused until reopen. Reopen reloads from the head-selected journal.
- A crash after commit leaves the bit set. A crash before the head is replaced leaves no signature, because signing comes after commit.
- Concurrency is excluded by `mu_` and the installation lock.

**Isolated from the ordinary cursor.**
- `sign_recovery_leaf` and `sign_bound_recovery` never call `tree_for_`, `persist_state_`, `next_leaf_for` or high-water functions. The native backend is stateless.
- In recovery mode, `collect_observed_leaves` skips the high-water raise (`wallet_scan.cpp:36`), and `apply_wallet_scan` forces `fence = 0` (`:162-166`).
- `next_leaf_for` and `bind_inputs` refuse on recovery installations (`binding.cpp:154-155`, `binding_sign.cpp:62-63`).
- Handoff `materialize` zeroes floors for recovery receivers (`handoff_activation.cpp:108-109`).

## Issues filed
- None. Every gap I found was either closed by further reading or already covered by an existing plausible issue (see C and Notes).

## Unanchored findings
- None.

## Out-of-batch findings
These are observations only, not filed.
- **Reverse direction of D, ordinary installation.** On an ordinary installation, a Band-3 leaf observed on chain enters `observed_leaf_floor_in` because the effective range is the whole tree `[0, 65536)` (`leaf_cursor.cpp:14-26`, `wallet_scan.cpp:35-37`). Likewise, `recover()`'s `highest_leaf_used` includes Band-3 leaves in the Tier-2 restore fence. So if a recovery evacuates an address and the original signer later resurfaces, that signer's ordinary cursor jumps past the end-of-life band and the address is exhausted. This is not reuse; arguably it is the desired fail-closed outcome after evacuation. The fabricated-leaf variant is already filed as `node-fabricated-spend-permanently-raises-leaf-floor`. It belongs to failure modes 71 and 183 ("and vice versa"), not to D.
- **Test-cache root trust.** `XmssTree::owner_root_for_seed` under `SPECIE_TEST_TREE_CACHE` returns the root of any cached state file whose name suffix matches SHA-256(seed), without recomputing it (`xmss_tree.cpp:59-79,94-98`). The switch is test-only and already covered by `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf`.

## Notes
- **Fragility under A (no new issue).** Locked-wallet `rebroadcast` sends `pending/*.wire` without re-checking the backup gate (`wallet_replay.cpp:239,294`). Today this is safe only because both writers of `pending/` run after a successful backup. A future writer that persists a wire earlier (for example "persist before signing returns" for crash replay) would silently break the gate. The existing `retired-source-still-rebroadcasts-cached-signed-wires` already records that the autosave is skipped when there is no signer. Suggested hardening: record, per wire, the vault sequence that backed it up, or refuse locked replay of wires whose binding is missing from the own replica.
- **Unlabelled sibling.** "Band-3 reservation is committed atomically before signing" (line 61) is closely implied by the D argument (`persist_records` comes before `sign_bound_recovery`), but it was not labelled here and is not claimed as audited.

## Items to add to enumeration lists
- **To `failure-modes.md`:** "A release path that is safe only because of where cached signed wires are written: a later change persists a wire before the backup gate, and locked replay broadcasts it without re-checking." (A variant of line 240 that names the locked-replay path specifically.)
- **To `failure-modes.md`:** "A Band-3 leaf observed on chain or in the mempool raises an ordinary installation's cursor floor, because the effective range is the whole tree rather than the normal and end-of-life bands." (This makes the "vice versa" half of line 183 explicit.)
- **To `code-locations.md`:**
  - `wallet/walletd/src/wallet_recovery_native.cpp` (`native_recovery_signature`, the only Band-3 signer in walletd)
  - `wallet/walletd/src/wallet_rpc_recovery_preview.cpp` (`current_recovery_quote`, which refreshes the exclusion set and binds the quote ID to the bitmap)
  - `wallet/walletd/src/wallet_rpc_recovery_review.cpp` (`signrecoverysweep`, which calls the quote twice)
  - `wallet/walletd/src/real_chain_client.cpp` (`read_mempool`, which fails closed)
  - `node/consensus/xmss_w24.hpp` (`sign_wire`, full-tree regeneration)
  
  Check for duplicates before adding.
- **To `spec-statements.md`:** none new. `#bx-band3-subtree-cache-verify` should be annotated "not implemented: no cache exists" when the coordinator reviews it.
- **To `security-properties.md`:** under "Every release path honors the backup gate", consider a child "Locked-wallet replay releases only wires persisted after a successful backup".

## Missing from targets
- None needed for this batch. libsodium's `randombytes_uniform` is external (a system package). Its unbiased-rejection behaviour is assumed from libsodium's documented contract, not read from source.

## Ambiguities / uncertainties
- **Spec text vs. recovery installations.** `#ws-write-ahead-persistence` requires updating "its configured backup vault", but recovery installations are forbidden to configure one. As a result, when a recovery device dies mid-sweep, the next recovery is a blind repeat. The operator guide documents this, and the spec's handoff and blind-repeat rules expect it. I read the rule as satisfied vacuously. A reviewer may decide whether the spec intends recovery to have an off-device backup.
- **B's spec step is unimplemented.** It is harmless today because no cache exists.
