# Sub-property Audit Run: restore/rollback children (single-file rollback, whole-state rollback, quarantine, discovery)

**Batch**: security-properties.md, "Restore, rollback and recovery from lost state", children at lines 100, 101, 102 and 105. The unlabeled grandchildren of C (lines 103-104) and D (line 106) were argued as part of their parent and are not ticked from this run.

**Items audited** (aviation readback):
- A (Rollback resistance of local signing state):
  - The argument closes for the tree cursor, the binding journal (`bindings.dat`), the recovery journal and its head, `keys/highwater`, `keys/ranges.dat` and the vault. Each leaf is recorded in at least three of these before its signature leaves the signer: `bindings.dat` before signing, the tree file and high-water inside `sign_at`'s persist callback, and the vault before broadcast. `next_leaf_for` takes the maximum over all of them. Ranges are effectively binary.
  - Gap (installation record): the filed `handoff-retirement-recorded-only-in-installation-record` covers handoff.
  - New gap filed: the reclaim variant, where re-salting the record is the only retirement of the pre-reclaim installation. `reclaim-ticket-retirement-recorded-only-in-installation-record` (Low).
- B (Whole-state rollback is detected or safely bounded):
  - A copy or re-creation of the directory is detected: the placement inode changes, so unlock gives `DEVICE_TRANSFER_REQUIRED`, and reclaim applies the stride.
  - An in-place rollback with the default vault is neither detected nor documented. This is the filed `in-place-datadir-rollback-undetected-with-default-vault`.
  - New gap filed: the external-folder mitigation that issue relies on is itself rolled back, because the folder selection lives only in `keys/ranges.dat`. `vault-folder-selection-rolls-back-with-datadir` (Low).
  - Full VM or disk rollback is excluded only by paper assumption A4, with no operator-facing warning (part of the in-place issue).
- C (Restored coins with possible prior signatures are quarantined):
  - The argument closes for the existence and non-bypassability of the hold. Every spend path goes through `PreparedSpend::sign` guards. `COIN_SETTLING` has no override. Arming is mandatory and can never be set for consolidation. A visible mempool spend of a recovered input is a hard refusal. A restored wallet cannot hand off, which would otherwise launder the hold. The bounded-race warning text is present.
  - Gaps already filed: cool-down of 128 blocks, not mempool expiry, and the visible-spend hold is not kept (`tier2-cool-down-shorter-than-mempool-expiry-and-quarantine-not-held`); arming keyed on node-reported coin height (`post-restore-coins-bypass-node-trust-arming`); no competing-spend monitoring (`suspect-coin-spend-monitoring-not-implemented`). No new issue.
- D (Owner discovery covers every touched address):
  - The scan side closes: a full linked block scan from genesis; touched means ever-received or ever-signed, mempool included; gap limit 1 pinned and matching the KAT; any read error throws.
  - New gap filed on the allocation side. Receive rotation accepts a depth-1, node-reported receipt, so a lost receipt breaks dense allocation and seed restore misses the next address. When the restored wallet later allocates that address, it gets no history rescan and signs leaf 0 again. `receive-rotation-gap-hides-address-from-restore-and-reallocation-skips-history-rescan` (Low).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Every signature is recorded in bindings.dat, the tree file and keys/highwater before it leaves the signer, and in the vault before broadcast.` Holds: `binding_sign.cpp:125-152`, `wallet_signer_setup.cpp:185-191`, `wallet_spend.cpp:173`.
- Inside A: `Chain-observed floors have an independent source in the tracker, which rescans from genesis after every daemon start.` Holds for blocks that are still on the chain. **Fragility**: a foreign-signed leaf seen in a block that was later reorged out is held durably only in `keys/highwater`. The tracker keeps it in memory but not across a restart. The tree cursor is not raised by chain floors (see the filed `address-reserve-checks-use-tree-cursor-not-effective-next-leaf`). So rolling back `keys/highwater` alone, after a restart, loses that floor. Exploiting this needs a foreign signer (the lost device after a Tier-2 reclaim, or a fabricated block) whose leaf is above this device's fenced cursor. That is bounded by the 1024 stride. Not filed; recorded here as hint quality.
- Inside A: `Recovery journal (Band-3 installations): head ↔ journal hash binding.` Holds. Rolling back either file alone gives a hash mismatch and `RECOVERY_JOURNAL_UNVERIFIED` (`recovery_journal.cpp:reconcile/verify`).
- Inside A: `Leaf ranges are effectively binary (sole whole-tree or no signing).` Holds. `carve_range` is unreachable from walletd. `usable_ranges` returns `{}` unless `has_sole_whole_tree`. So a `ranges.dat` rollback cannot narrow the range that `highest_bound` is computed in.
- Inside A: `Writer sequence after ranges.dat rollback.` Holds for single-file rollback, because `load_own_vault → remember_writer` re-raises it from the own vault.
- Inside A: `Restore and handoff fences live in two stores.` Holds. `apply_wallet_scan` raises high-water, then `adopt_recovered → apply_leaf_fence` persists the tree. Handoff activation does both (`handoff_activation.cpp:89-114`).
- Inside A: `Installation-record rollback after reclaim.` Gap, filed.
- Inside A: `Marker rollbacks` (`recovered`, `fence.applied`, `origin.fresh`, `restore.pending`). Fail-safe in every case:
  - a deleted `recovered` marker gives `provenance_unknown`, because `persist_recovered` removed `origin.fresh`;
  - a deleted `fence.applied` gives `RESTORE_FENCE_PENDING`.
  - Exception: an older `recovered` value (after two restores) moves the quarantine anchor down. Only the node-trust arming is weakened, and the fences stay. Not filed.
- Inside B: `In-place rollback is fenced when the snapshot already names a current external replica.` Holds, through the union in `load_own_vault`. It fails when the snapshot predates the selection or a folder switch (filed).
- Inside B: `Copy or re-creation detection.` Holds. `placement` hashes the path, `st_dev`, `st_ino` and the record salt. On a mismatch the ticket is regenerated as non-bootstrap, giving `DEVICE_TRANSFER_REQUIRED` and forcing reclaim with stride.
- Inside C: `Quarantine cannot be laundered by planned handoff.` Holds. `with_handoff_source` refuses when `has_restore_history_gap`.
- Inside C: `Quarantine cannot be lifted by vault absence.` Holds, because `coin_vault_cleared` needs `vault_synced`, which no current code path writes (`persist_vault_synced` and `store_vault_checkpoint` have no callers). Reclaim and replace delete any legacy `vault.synced`.
- Inside C: `Quarantine and settle use the node-reported tip and coin height.` Node-controlled. It is compensated only by arming. The arming bypass is covered by the filed `post-restore-coins-bypass-node-trust-arming`.
- Inside D: `Dense allocation holds against reorgs or lying nodes at rotation time.` Gap, filed.
- Inside D: `Newly allocated or watched owners get a history rescan before signing.` Gap, filed with the above. Only unlock and a deep reorg rewind the tracker.
- Inside D: `Change branch density.` Holds. The change index advances only when `tree(1,c).cursor() ≥ SWEEP_LEAF_BEGIN`, and `c` has then signed, so it is touched. An unconfirmed change to `c+1` is reused by the next transaction. (After restore, `adopt_recovered` uses `h+1`. That is still dense; the node-trust aspect is the filed `post-restore-coins-bypass-node-trust-arming`.)

**Context loaded**:
- security-properties.md (property paragraph and the Restore subtree); failure-modes.md sections "Rollback of wallet state" (all children), "Next-leaf selection" (lower bounds), "The anti-rollback high-water record", "A restore path resumes …" (all children, including quarantine and markers), "Owner discovery misses …" (all four children), and "Chain data … node-controlled tip".
- spec-statements: `#ws-anti-rollback-floor`, the next-leaf rule (line 139), `#ws-snapshot-writer-auth-sequence`, `#bx-assumption-a4-no-rollback`, `#dt-residual-boundary-rollback-out-of-scope`, `#tla-rollback-mutant-a4`, `#ff-mac-no-rollback-detection`, `#ff-superseded-sequence-limits`, `#ws-historical-owner-index`, `#ws-wr-gap-touched`, `#ws-wr-gap-dense-allocation`. Also the wallet spec tex for `wr:restore` (i)-(iv), §Withheld signatures, §Passive backup union merge, §Installation identity, §Planned handoff.
- Code:
  - core: `binding.cpp` (`next_leaf_for`), `binding_sign.cpp`, `binding_store.cpp` (load/persist), `highwater.cpp`, `leaf_cursor.cpp`, `recovery_journal.cpp`, `recovery.cpp`, `recovery_scan.h`, `key_manager.cpp` (tree load, fence, allocation, rotation, `adopt_recovered`), `coin_tracker.cpp` (watch, ingest, sync, `has_chain_receipt`).
  - walletd: `wallet_signer_setup.cpp`, `wallet_vault_store.cpp`, `wallet_state_files.cpp`, `wallet_spend.cpp`, `wallet_coins.cpp`, `wallet_scan.cpp`, `wallet_restore.cpp`, `wallet_recovery_markers.cpp`, `wallet_unlock.cpp`, `wallet_rpc_receive.cpp`, `wallet_rpc_sweeps.cpp` (sign call sites), `wallet_rpc_mining.cpp`, `installation.cpp`, `installation_storage.cpp`, `installation_lock.{hpp,cpp}`, `installation_directory.cpp`, `handoff_state.cpp`, `handoff_activation.cpp` (floors and markers).
- Docs: `wallet/docs/operator-guide.md`, `restore-trust-model.md`, `file-formats.md` (rollback passages). Earlier run `2026-12-20-1445.md` and the related plausible issues were read as research.

## Argument summary

### A — Rollback resistance of local signing state
**Claim (strongest reading).** For an ordinary signer, an older authentic copy of any one of these must not lower `next_leaf_for(c,i)` below one past any leaf that ever signed, and must not drop a binding whose signature may have been released: `keys/tree<c>[_<i>]`, `bindings.dat` (journal), the recovery journal or its head, `keys/highwater`, `keys/ranges.dat`, the own vault, or the installation record. Adversary: the user, or a supplier of stale files, restoring one file.

1. **Next-leaf rule.** `BindOnceSigner::next_leaf_for` (`binding.cpp:152-188`) returns `next_leaf(r, highest_bound_in_r, max(tree cursor, floor_for_))`. `floor_for_` is `max(highwater.high_water_for, tracker.observed_leaf_floor)` and throws on an unindexed spend (`wallet_signer_setup.cpp:361-370`). `map_` is `bindings.dat` merged by union with the own vault, and with predecessor vaults on reclaim (`load_own_vault`, `adopt_bindings`). This matches spec line 139 and `#ws-anti-rollback-floor`.
2. **Write-ahead into several stores.**
   - `bind_inputs`/`bind_and_sign` call `reserve()`, which persists `bindings.dat` before signing (`binding_sign.cpp:125-135`).
   - `sign_reserved → tree.sign_at(..., persist_state_)` persists the tree state and then raises and checkpoints high-water (`wallet_signer_setup.cpp:185-191`) before `sign_at` returns.
   - `PreparedSpend::sign` runs `autosave_vault(w, true, true)` (required) before any `broadcast()` (`wallet_spend.cpp:173`).
   - So every released signature at leaf L is in at least three independent files, and in four once broadcast.
3. **Per file.**
   - **Tree file.** A lower cursor is overridden by bindings and high-water. `sign_at(p.leaf)` skips forward. Other consumers that read only the tree cursor are covered by filed issues (`address-reserve-checks-use-tree-cursor-not-effective-next-leaf`, `absent-tree-cursor-and-highwater-read-as-first-use`).
   - **bindings.dat.**
     - The leaf is covered by the tree file and high-water.
     - Bindings, freezes and recovery leaves are restored from the vault union at unlock (`load_own_vault`). The vault is saved before broadcast. Only a binding whose signature was withheld after a vault-save failure is lost, and its leaf is still covered.
     - The recovery-journal variant fails closed: the head stores `sha256(bindings.dat)` (`recovery_journal.cpp:reconcile`).
   - **Head.** Rolled back alone, it gives a mismatch and `RECOVERY_JOURNAL_UNVERIFIED`.
   - **keys/highwater.**
     - The leaf is covered by the tree and bindings. Restore and handoff fences are in the tree as well (`apply_leaf_fence` persists).
     - Chain-observed floors are recomputed, because the in-memory tracker rescans from height 0 after each start. `require_sign_freshness` waits until `highwater.last_scanned_height ≥ node tip`, and that value advances only as the tracker progresses.
     - **Fragility**: a floor from a reorged-out block exists only in high-water (sub-leaf above).
   - **ranges.dat.**
     - Ranges are binary (sole whole tree or none), so they cannot narrow `highest_bound`.
     - The writer sequence is re-raised from the own vault.
     - The folder selection is lost (single-file: still safe, because `bindings.dat` is current; whole-state: filed under B).
     - A missing file while `device_id` exists gives a throw.
   - **Vault.** Union only. An older own vault adds nothing and removes nothing (`Vault::merge`). `remember_writer` is a no-op for a lower sequence.
   - **Installation record.**
     - Handoff retirement: filed earlier.
     - Reclaim: filed now. P1's ticket validates again against the old salt, and nothing else records the reclaim.
     - Rolling back to "absent" or `Unclaimed` gives a new salt, so tickets mismatch and the wallet refuses (`register_wallet_device`: non-bootstrap ticket).
     - Recovery tickets refuse ordinary signing in any record state.
   - **device.ticket.** An older ticket mismatches the current salt or placement, so it is overwritten and signing is refused.
   - **keys/keychain.** An older manifest lowers `active_`/`change_active_`, but per-address tree, high-water and bindings still bound the leaves. Unwatched addresses lose tracking until re-allocated, and are covered by their own tree file.
4. **Cross-check against failure modes.** "Older authentic copy accepted because the MAC proves origin" (all MAC-only, but max-of-sources compensates); "two files rolled back together" (B); "installation record or ticket rollback" (gap); "writer sequence rollback" (compensated for single-file); "applied-fence and marker rollback" (fail-safe); "absent cursor file read as fresh" (filed Info).

**Verdict.** The argument closes for every listed signing file except the installation record. Two gaps there: handoff (filed earlier) and reclaim (filed now).

### B — Whole-state rollback is detected or safely bounded
**Claim.** Rolling back all local copies together is detected, fenced or documented as a hazard.
1. **Detection by placement.** The ticket placement hashes the canonical path, `st_dev`, `st_ino` and the installation salt (`installation_storage.cpp:111-120`). Restoring or copying into a new directory changes the inode, so the ticket is regenerated as non-bootstrap and unlock refuses with `DEVICE_TRANSFER_REQUIRED`. Recovery then needs `importmnemonic sole_device=true`, which runs the Tier-2 stride and cool-down. This is a real fence.
2. **In-place rollback** (same directory inode, for example a ZFS/btrfs snapshot or a backup restored into the folder). Nothing in the data directory changes placement. The installation record (outside the directory) stores no signing progress. With the default vault there is no independent store. Filed as `in-place-datadir-rollback-undetected-with-default-vault`.
3. **External folder bound.** If the rolled-back `ranges.dat` names the current external folder, `read_own_vault(writer_replica(dir))` returns the current replica and the union restores the bindings. That bounds reuse to signatures whose vault save never completed, and those were withheld. **Gap**: the selection itself is in `ranges.dat`, so a snapshot older than the selection or a folder switch reads a stale vault. Filed (Low).
4. **Chain bound.** Confirmed post-snapshot spends are fenced by the tracker floor after rescan. Only unconfirmed post-snapshot signatures are exposed.
5. **Documentation.** The paper excludes "full-disk state rollback of an active signer" (A4), and `#dt-residual-boundary-rollback-out-of-scope` repeats that. `file-formats.md` says "A MAC cannot distinguish a current file from an older authentic copy; the wallet specification defines the signing and restore obligations across rollback". `restore-trust-model.md` warns only about recovery installations. `operator-guide.md` has no warning for ordinary signers. Not documented as an operator hazard (part of the in-place issue).

**Verdict.** Detected for copies and re-creation; neither detected nor documented for in-place rollback (two filed gaps).

### C — Restored coins with possible prior signatures are quarantined
**Claim.** After a restore, coins whose spend the earlier installation may have signed are refused or quarantined until visible conflicting spends settle, and consolidating them is presented as a bounded race.
1. **Which coins.** `coin_pre_recovery` means `coin.height ≤ recovered_height`. `recovered_height` is set by the restore scan (`apply_wallet_scan`: `max(recovered, tip)`, monotone) or by a non-reclaim seed import (`restore_from_mnemonic`, tip). Reclaim forces `provenance_unknown` and `vault_synced=false` before the scan.
2. **Refusal on every path.** All ordinary signing goes through `PreparedSpend::sign`: send, bridge lock, `sweepowner`, consolidation, and twin auto-sweep (which also filters through `unattended_pool`). It applies:
   - `guard_inputs_not_quarantined`: `COIN_SETTLING` until `recovered + RECOVERY_SETTLE_BLOCKS`, with no override, and a refusal when the tip is unknown;
   - `guard_withheld_risk`: needs `allow_recovery_risk`, and consolidation can never arm;
   - `guard_inputs_no_pending_spend`: a visible mempool spend of a recovered input is a hard refusal, and a mempool read failure is a refusal (`recovery_mempool` throws).

   The disaster path uses Band-3 leaves and does not need the ordinary quarantine for leaf safety.
3. **Bounded race.** `RECOVERY_WARNING` (`wallet_coins.cpp:27-42`) says consolidation after the cool-down is "a bounded race", tells the user to watch for a competing spend, and says depth `D` ends exposure. This matches §Withheld signatures ("MUST be presented"). It is returned in the `RECOVERY_RISK_NOT_ARMED` error.
4. **Hold not laundered.**
   - `with_handoff_source` refuses when `has_restore_history_gap`.
   - Deleting the `recovered` marker gives `provenance_unknown`, so signing is refused until a rescan, which re-arms the hold at a later height.
   - Reclaim recomputes it.
5. **Grandchild: monitoring.** Not implemented (no comparison of observed spends with own bindings, no alarm). Filed earlier (`suspect-coin-spend-monitoring-not-implemented`, Info).
6. **Grandchild: lifted only by covering evidence.** `coin_vault_cleared` is effectively dead, so no vault-absence clearing. The settle window is lifted by node-reported tip progress, but arming stays required. Deviation from spec `wr:restore` (iii) on cool-down length, and the visible-spend hold not held after the spend disappears: filed earlier (`tier2-cool-down-shorter-than-mempool-expiry-and-quarantine-not-held`).
7. **Keyed on node-reported coin height.** A lying node, or a deep reorg, can relabel a pre-restore coin as post-restore. Same root cause as `post-restore-coins-bypass-node-trust-arming`.

**Verdict.** The structure holds. The remaining gaps are all already filed.

### D — Owner discovery covers every touched address
**Claim.** Recovery scans treat every ever-received, bound or pending-allocated address as touched, allocate densely with gap limit 1, and query a historical index, so restore finds every address with funds or signed leaves.
1. **Historical index.** `ScanRecoveryView` walks every block from 0 with `get_linked_block` (hash-linked) and records every output, spent or not, plus bridge releases, by owner. It also records every signing leaf from block and mempool inputs (`recovery_scan.h`). This matches `#ws-historical-owner-index`.
2. **Touched predicate.**
   - `recover()` uses `!outs.empty() || ever_signed(owner)`, which is a superset of the seed-only predicate (`#ws-wr-gap-touched`).
   - Vault-bound addresses beyond the gap still constrain `next_leaf_for` through the bindings (`owner_for` derives roots on demand).
   - `pending_allocs` are carried through vault merges but never produced. Allocation is persisted in the keychain manifest instead. No gap for leaf safety.
3. **Gap limit.** `GAP_LIMIT = 1` (`consts.h:37`), equal to `kdf.gap_limit` in `conformance/wallet_kats.json`. The disaster path uses the same constant plus `RECOVERY_DESTINATION_PROBE`.
4. **Dense allocation.**
   - Change branch: holds (sub-leaf).
   - Receive branch: rotation requires `has_chain_receipt`, which means depth ≥ 1, node-supplied, and not re-checked after a reorg. Spec requires "MUST NOT allocate index n+1 until index n is retired". **Gap**: a reorged-out or faked receipt leaves `n` untouched and `n+1` used.
   - The restored wallet then allocates `n+1` with `watch_owner` only. The tracker records spends only for owners watched at ingestion, so no rescan happens, and `next_leaf_for` returns 0. Filed (Low).
5. **Grandchild: no silent truncation.**
   - Holds. `get_linked_block`, the mempool read (`MEMPOOL_UNAVAILABLE`), and an invalid commitment all throw.
   - `scan_wallet` pins the tip and re-checks it (`RESTORE_TIP_CHANGED`).
   - `apply_wallet_scan` refuses `RESTORE_UNFENCED` on a leaf-less spend and `NODE_BEHIND` below the checkpoint.
   - Single-account discovery matches the spec ("multi-account seeds require the account list out of band").

**Verdict.** The scan side holds. The allocation side has one new gap.

**Issues filed**:
- `/workspace/audits/wallet-onetime-key/issues/plausible/receive-rotation-gap-hides-address-from-restore-and-reallocation-skips-history-rescan.md` (Low; D)
- `/workspace/audits/wallet-onetime-key/issues/plausible/reclaim-ticket-retirement-recorded-only-in-installation-record.md` (Low; A)
- `/workspace/audits/wallet-onetime-key/issues/plausible/vault-folder-selection-rolls-back-with-datadir.md` (Low; B, a variant of the filed in-place issue)

Referenced, not duplicated: `handoff-retirement-recorded-only-in-installation-record` (A), `in-place-datadir-rollback-undetected-with-default-vault` (B), `tier2-cool-down-shorter-than-mempool-expiry-and-quarantine-not-held`, `post-restore-coins-bypass-node-trust-arming`, `suspect-coin-spend-monitoring-not-implemented` (C), `absent-tree-cursor-and-highwater-read-as-first-use`, `address-reserve-checks-use-tree-cursor-not-effective-next-leaf` (A).

**Unanchored findings**: none.

**Out-of-batch findings** (in scope of the main property, other parents; not filed):
- `require_sign_freshness` compares the *persisted* `highwater.last_scanned_height` with the node tip. Right after a daemon restart the in-memory tracker starts from height 0. If the node tip has not advanced, signing is allowed before the tracker has rescanned. Floors are still held by the persisted high-water, but `has_unindexed_spend` and fresh observed leaves are not available yet. This belongs to "Freshness gating of new bindings"; a future dispatch should check whether anything depends on tracker completeness at sign time.
- Signing never re-reads the installation record (`SigningLease::require_account` is used only on handoff paths). A running daemon keeps signing after its record was retired or changed by another process on the same account. This belongs to "Single active ordinary signer per seed".

**Out-of-scope observations** (not filed):
- Because `has_restore_history_gap` is sticky, a restored wallet can never use planned handoff (`HANDOFF_SOURCE_INCOMPLETE` forever). This is a usability limitation, not leaf reuse.
- Rotation is allowed on any receipt, not only at retirement. Apart from the reorg aspect this is harmless, but it deviates from the wording of `wr:gap`.

**Items to add to enumeration lists**:
- To `security-properties.md` (under D): "Newly allocated or newly watched addresses get a history rescan (or a fail-closed floor) before their first binding, so an address with history the wallet did not know cannot start at leaf 0." Under D: "Receive rotation requires a receipt buried beyond the reorg horizon (or retirement), so a reorg or lying node cannot break dense allocation." Under B: "The location of every independent signing-state store (backup folder, replicas) is recorded outside the store that can be rolled back."
- To `failure-modes.md`:
  - "A newly watched owner is added to the tracker without rescanning history, so its chain-observed floor is 0 and an address used in an earlier life signs from leaf 0."
  - "Address rotation is gated on a reorgable or node-asserted receipt, so a lost receipt leaves an untouched index before a used one."
  - "The selection of the independent backup location is stored only in the rolled-back directory, so rollback silently drops the independent source."
  - "An authority change (reclaim re-salt) is stored only in one rollback-unprotected record whose retired party cannot be marked."
  - "A chain-observed floor from a reorged-out block survives only in one file."
- To `code-locations.md`:
  - `wallet/core/src/coin_tracker.cpp: CoinTracker::watch_owner, has_chain_receipt, ingest observed_leaves_`
  - `wallet/walletd/src/wallet_rpc_receive.cpp: receive_address/require_receipt, rotateaddress`
  - `wallet/core/src/key_manager.cpp: active_receive_address, pregenerate_next, active_change_index`
  - `wallet/walletd/src/installation.cpp: finish_wallet_reclaim`
  - `wallet/walletd/src/wallet_vault_store.cpp: select_vault_directory`
  - `wallet/walletd/src/wallet_state_files.cpp: range_payload/load_ranges (directory selection)`
  - `wallet/walletd/src/installation_lock.cpp: SigningLease::require_account`
- To `spec-statements.md`:
  - wallet spec `wr:restore` (ii) "quarantine any coin with an unmatched visible spend until it confirms to depth D or disappears for longer than the cool-down" and (iii) "global first-spend cool-down of at least the network's mempool-expiry and practical-reorg window", as separate statements if not already present;
  - §Installation identity "An installation MUST retain state outside the signing directory sufficient to distinguish a copied directory from the original installation."

**Missing from targets**: none.

**Ambiguities / uncertainties**:
- Severities assume these hazards are not covered by paper assumption A4. The reclaim and folder-selection issues involve the user restoring older files, which the property paragraph puts in scope.
- For the D issue: I did not confirm whether the UI or any automation calls `rotateaddress` without a user click. The receipt depth is confirmed statically (`coin.height < last_node_count_`, current hash match).
- All conclusions are static (no build). Confirmation tests are listed in each issue's Reproduction section. For the A sub-leaf on reorged-out floors: inject a block with a foreign leaf, reorg it out, restart, roll back `keys/highwater` alone, and check the next leaf.
