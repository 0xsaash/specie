# Sub-property Audit Run: planned handoff, from stage through activation to stale packages

**Batch**: `security-properties.md` lines 82–85, the children of "Planned handoff moves signing authority without overlap"

**Items audited**:
- A (Staged package carries no authority): the argument closes. `stagehandoff` returns only the AEAD-sealed snapshot. Activation also needs the `SPCHNDAU` authority MAC, and only `redeliver_retired_handoff` produces it, after `retired_handoff_source` finds a `Retired` record pinned to (destination, transfer id). Staging never touches the installation record, so the source stays primary.
- B (Retire-before-export): the argument closes for crashes, I/O errors and retries. The only gap is the one already filed: retirement is stored in one file, the installation record, and restoring an older authentic copy of that file re-enables the source (`handoff-retirement-recorded-only-in-installation-record`, Low). No new issue.
- C (Activation verifies and applies the package atomically): the argument closes. "Newer epoch" is not represented anywhere in the code. Its job is done by one-shot installation-record states: `AwaitingHandoff` (only reachable from a fresh `Unclaimed` record), then `Installing` with a pin, then `Activated`, plus a (source, id) pin. Without record rollback this is at least as strong as the epoch, because each record accepts at most one activation ever. The divergence from the paper is already noted in `tla-model-overstates-monotonicity-and-band3-crash-coverage`.
- D (Handoff epochs are monotonic and stale packages are inert): the argument closes. An `Activated` or `ActivatedRecovery` record with a matching pin returns `false` before `materialize`. A different pin, the other role, `Retired`, a missing record or a different destination id throws. A reset receiver data directory cannot re-prepare or sign. Old packages are bound to one destination id, so they cannot activate a third installation. The only residual is the same record-rollback root cause (see Notes).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside B: `Retirement commit is durable before any authority leaves the source`. `atomic_write` does fsync(tmp), rename, fsync(dir). `retired_handoff_source` re-syncs the installation directory before the authority is MAC'd. Holds.
- Inside B: `A failure after the retirement commit has started leaves the source locked`. `committing=true` leads to `wallet_lock` in the `catch(...)`, and `SigningLeaseLost` leads to `wallet_lock` in `with_handoff_source`. Holds.
- Inside B: `Redelivery cannot be steered to another receiver or package`. The selection must equal the pinned `destination+transfer_id`, the stage SHA-256 must equal the id, and redelivery never unlocks. Holds.
- Inside B: `No signing can interleave between the stage-equality check and the retirement commit`. The global `g_wallet_mtx` is held for every RPC and for the sync tick (`try_to_lock`), the exclusive `flock` lease blocks other daemons of this seed on this OS account, and the recovery-console wait re-checks `w.signer.get() != signer` after re-locking. Holds.
- Inside C: `Activation's chain check can only raise floors`. Holds. The checkpoint hash is verified on the receiver's node, chain-observed leaves only `raise`, and `HANDOFF_CHAIN_CHANGED` leaves the record in `Installing`, so the activation can be retried.
- Inside C: `Retrying from Installing is idempotent over partial state`. Holds. `highwater_load(previous)` raises floors, `apply_leaf_fence` is monotone, `adopt_bindings` is a union, and `adopt_handoff_addresses` refuses an existing keychain that is not a subset of the transfer.
- Inside D: `A reset receiver data directory cannot reactivate`. Holds. A new inode means the ticket is missing, so `HANDOFF_AWAITING_ACTIVATION`; re-preparing gives `HANDOFF_DESTINATION_IN_USE` because the record is not `AwaitingHandoff`. If the inode and ticket are kept, `activatehandoff` returns `already_active`, and unlock needs all six state files (`wallet_unlock.cpp:109-120`).

**Context loaded**:
- Code (read in full): `wallet/walletd/src/{handoff_stage.cpp/.hpp, handoff_retirement.cpp/.hpp, handoff_activation.cpp, handoff_state.cpp, handoff_request.cpp, wallet_rpc_handoff.cpp, wallet_rpc_transfer.cpp, installation.cpp/.hpp, installation_storage.cpp/.hpp, installation_record.cpp/.hpp, installation_lock.cpp/.hpp, installation_directory.cpp}`.
- Code (in part): `installation_recovery.cpp` (`destination_of`, `identify_recovery_source`, `prepare_disaster_recovery`), `wallet_rpc_context.cpp` (mutex, sync tick, `wait_without_wallet_lock`), `wallet_rpc_recovery_review.cpp:60-160`, `wallet_unlock.cpp:70-264`, `wallet_restore.cpp:90-215`, `main.cpp:320-450`, `wallet_state_files.cpp` (marker MAC), and in `wallet/core/src/` `wallet_mac.cpp`, `atomic_file.cpp` and `key_manager.cpp:30-170`.
- Spec: `#ws-planned-handoff-steps`, `#bx-handoff-epoch-keys`, `#bx-handoff-steps`, `#bx-handoff-interruption`, `#bx-handoff-liveness-limits`, `#bx-prop-handoff`, `#tla-action-handoff-retire-activate`, `#ff-handoff-stage-no-authority`, `#ff-recovery-handoff-package`, `#rt-handoff-stage-retire-activate`, `#rt-handoff-preview-verify`, and `restore-trust-model.md:25-45, 240-300`.
- Failure modes: `failure-modes.md:201-218` (the whole planned-handoff subtree), `:14-24` (rollback of authority records) and `:43` (seed-derived authority records).
- Prior material, used as research only: run logs `2026-12-20-1336.md` (item C) and `2026-12-20-single-signer-tail-and-handoff-receiver.md`; issues `handoff-retirement-recorded-only-in-installation-record`, `handoff-receiver-drops-predecessor-range-claims-without-age-bound`, `tla-model-overstates-monotonicity-and-band3-crash-coverage`.

## Argument summary

### A: staged package carries no authority

Claim (strongest reading): no artifact produced before `ExclusiveSource::retire` commits lets any installation pass `activate_handoff`, and producing those artifacts never removes the source's ordinary signing authority. The adversary may hold every staged blob, the receiver request and every previous package, and may replay them over any channel.

1. Staging produces `MAGIC || wallet_seal(body, seed_for, header)` (`handoff_stage.cpp:154-194`). The AAD header binds the role magic, seed fingerprint, network, account, source and destination. Nothing else is returned (`wallet_rpc_handoff.cpp` `stagehandoff`).
2. `activate_handoff` (`handoff_activation.cpp:177-188`) first requires `transfer.id == SHA-256(bytes)` and then `verify_handoff_authority`. That checks an exact-length `SPCHNDAU || fp || net || account || source || destination || id` body plus the wallet MAC (`handoff_retirement.cpp:255-269`). A staged blob alone fails here.
3. The authority body is MAC'd in exactly one place, `redeliver_retired_handoff` (`handoff_retirement.cpp:271-289`). It first calls `retired_handoff_source`, which needs `record.data[1] == Retired` and a pinned selection equal to `destination + transfer_id` (`installation.cpp:197-216`). I listed every `wallet_mac_append` and `marker_frame_write` caller in `walletd/src` and `core/src`. All of them use fixed 8-byte magics, and none starts with `SPCHNDAU`, so no MAC oracle exists in shipped code. The key is shared with the markers and records (`wallet_mac.cpp:27-49`, one MAC key per account), and the records are separated only by their magic.
4. Staging and preview go through `with_handoff_source` and then `SigningLease::exclusive`. That takes `LOCK_EX` for the callback and converts back to `LOCK_SH`. The installation record is not written. If the conversion fails, the result is `SigningLeaseLost` and a `wallet_lock`, but the record stays `Assigned`/`Activated`/…, so a re-unlock restores signing. The source therefore keeps its authority (failure mode `:203`, second half).
5. No signing path checks `handoff.stage`. Its only readers are creation and history detection (`wallet_recovery_markers.cpp:208,249,286`) and restore cleanup (`wallet_restore.cpp:202`).

Anchor (`AUDIT-GUIDE §8`): the authority is anchored to the `Retired` record in the source's private installation directory, which is authenticated with the seed MAC.

Gap: none new. Inherent: any party that holds the seed and runs non-shipped code can mint the MAC (failure mode `:43`). The threat model does not give the adversary the seed, and a prior run judged this inherent.

Confirming test: `stagehandoff`, then `activatehandoff` on the receiver with `authority_hex` taken from a request, a ticket or a stage. Expect `HANDOFF_AUTHORITY_INVALID`. Then confirm that `send` still succeeds on the source.

### B: retire-before-export

Claim: in `retirehandoff`, the source's `Retired` state is durable on disk before any byte of authority is returned. Every failure after the commit has started leaves the source locked. Every failure before the commit leaves the source active and returns no authority. Retries return byte-identical blob and authority for the same (destination, id) and never unlock the source. No reservation made by the source can be missing from the package.

1. **Ordering** (`handoff_retirement.cpp:291-314`):
   - `with_handoff_source` holds the global RPC mutex (`RpcTrace`), the exclusive `flock` lease and the installation `DirectoryLock` (`installation_lock.cpp:105-131`);
   - `collect_handoff_state` requires the durable journal to equal the live one, the saved high-water to equal the live one, `verify_durable_keychain` and `durable_cursor` to pass, and backup ⊆ journal (`handoff_state.cpp:58-130, 149-197`);
   - `require_current_stage` re-encodes the live state and compares it byte-for-byte with the authenticated staged body (`handoff_stage.cpp:138-152`);
   - `committing=true`;
   - `ExclusiveSource::retire` (`installation.cpp:176-195`) re-reads the record, checks the state and primary, truncates the record to the header plus (destination, id), and calls `record.save`, which uses `atomic_write`;
   - `wallet_lock`;
   - redelivery, which syncs the installation directory again before computing the MAC.
2. **Durability**: `atomic_write` (`atomic_file.cpp:67-106`) does a write, fsync (`F_FULLFSYNC` on macOS), rename and fsync of the parent directory. The stage file was fsynced when written, and `read_pinned_handoff` syncs its directory again. So when the authority is computed, the retirement and the package are both durable.
3. **Crash matrix**:
   - before the rename: the record is unchanged, the source can still sign, and no authority was produced;
   - after the rename but before the directory sync, followed by power loss: the record may revert, and no authority was produced;
   - after the rename, then an error: the wallet is locked; on restart unlock is refused (`active_network_record` → `HANDOFF_SOURCE_RETIRED`); `retirehandoff` on a locked wallet goes to `redeliver_retired_handoff`;
   - after the commit but before the RPC reply: same as the previous case.

   No cell lets the source sign while an authority exists.
4. **In-flight settlement**: every signing RPC and `sweep_ready_twins` (sync tick, `try_to_lock`) holds `g_wallet_mtx`. The recovery console releases the lock while it waits, but before it reserves anything it re-checks `w.signer.get() != signer` and the quote (`wallet_rpc_recovery_review.cpp:90-96`), so a retirement in between cancels it. Reservations are durable before signing, so "settled" means "in the durable journal". `collect_handoff_state` refuses when the durable and live journals differ. A reserved but unsigned binding is transferred and can only be replayed exactly.
5. **Redelivery without re-enabling**: `retirehandoff` sends `w.km ? retire_handoff : redeliver_retired_handoff`. A retired seed cannot be unlocked anywhere on this OS account: `Open`/`Reclaim`/`--seed-hex` are refused by `active_network_record`, `Disaster` by `destination_of`, which needs `RecoveryOnly`, `prepare_handoff` by the `AwaitingHandoff` check, and restore by `reserve_wallet_network`. So `w.km` is always null for it, and redelivery reads only the record, the ticket and the stage.

Gap (already filed, not refiled): retirement is recorded only in the installation record. Restoring an older authentic copy of that one file brings the source back as primary at the receiver's starting cursors (`handoff-retirement-recorded-only-in-installation-record`). To confirm: retire, copy back the pre-retirement `~/.specie-wallet-installation/<idx>`, then `walletunlock` the source and expect it to succeed.

Liveness only, not filed: if `handoff.stage` is lost after retirement (for example, `importmnemonic overwrite=true` of a *different* seed into the retired source's directory deletes it at `wallet_restore.cpp:202`), redelivery becomes impossible. This is the paper's accepted "liveness limits" trade-off, and evacuation still works.

Confirming test: install an `atomic_file` crash hook at `post_rename` and `pre_dirsync` inside `ExclusiveSource::retire`, then assert that (a) unlock is refused after restart and (b) `retirehandoff` returns the same `blob_hex` and `authority_hex` both times.

### C: activation verifies and applies atomically

Claim: the receiver installs state only from a package whose AEAD and authority MAC verify for its own seed fingerprint, network, account and destination id. Its prepared record must be fresh (the analogue of "newer epoch"). The checkpoint must lie on the receiver's node's chain. The receiver becomes signable only after every state file has been written, and a crash at any point leaves either "not signable, retry possible" or "fully activated".

1. **Identity**: `install_retired_handoff` (`installation.cpp:271-325`) requires all of:
   - the record state is in {`AwaitingHandoff`, the role's `Installing*`, the role's `Activated*`};
   - the receiver ticket is present;
   - the record's placement equals the ticket's placement, which equals `placement(datadir)` (path, `st_dev` and `st_ino`, salted);
   - the ticket id equals the record id, which equals the supplied `destination`.

   Network: AAD, `network_record` and `read_ticket`. Account: AAD, the authority body, and `record.accounts.contains({w.account, ticket})` on later calls. Seed: fingerprint in the AAD.
2. **Freshness instead of an epoch**: `AwaitingHandoff` is only reachable from `Unclaimed` with a fresh directory and no ticket (`installation.cpp:250-256`). `Retired` is terminal. No code path sets a record back to `AwaitingHandoff`. Each installation record can therefore accept exactly one activation, which is stricter than "e_T > e_B" because the legitimate "newer package to an already-activated receiver" case can never arise. The receiver is required to be empty when the record first leaves `AwaitingHandoff` (`require_empty_handoff_receiver`).
3. **Chain**:
   - `require_synced_chain`: synced, not pruned, correct network;
   - the checkpoint height and hash match on the receiver's node (`NODE_FORKED`);
   - floors are raised by `highest_leaf_used`;
   - an unindexed spend refuses activation;
   - the tip is re-checked at the end (`HANDOFF_CHAIN_CHANGED`).

   A lying node can only withhold raises. The package floors, max(bound+1, durable cursor, observed), are the authoritative lower bound.
4. **Atomicity**: the commit point is the record: `Installing` (pinned, fsynced) → `materialize` → `Activated` (fsynced). `active_network_record` refuses `Installing`/`InstallingRecovery`. Unlock of an `Activated` receiver also needs all six state files. A retry from `Installing` skips `check_empty`, but `materialize` is monotone over partial state (sub-leaf above).

Gap: none. Divergence from the paper: no epoch is stored. Each record accepts one activation instead. This is already recorded in `tla-model-overstates-monotonicity-and-band3-crash-coverage` (line 79).

Confirming tests:
- crash hook at each `atomic_write` inside `materialize`, then restart: unlock should fail with `HANDOFF_AWAITING_ACTIVATION`, and a retried `activatehandoff` should give `activated`;
- a package for account 1 delivered to an account-0 receiver: expect `HANDOFF_STAGE_MISMATCH`.

### D: stale packages are inert

Claim: after a receiver has activated, no package or authority (duplicate, older, for another destination, for another role, or from another source) reaches `materialize` or changes receiver state. No package authorizes any installation other than its pinned destination.

1. Exact duplicate: the record is `Activated*`, the pin matches, `sync_directory`, `return false`, and neither `check_empty` nor `materialize` runs.
2. A different (source, id) for the same destination, for example from a revived source or from a recovery installation that retired to the same receiver: pin mismatch, so it throws. A package for the other role: the state is not in the role's set, so it throws.
3. A receiver that has itself retired (B→C): `Retired` is not in the accepted set, so it throws.
4. A third installation C, whether a second prepared receiver, a copied receiver directory, or a receiver re-prepared after its installation directory was deleted: its id or placement differs from the pinned destination, so it throws. The source's record pins one destination, so `retired_handoff_source` refuses any other selection.
5. A reset receiver data directory: covered by the sub-leaf above.
6. Record rollback on the receiver side:
   - rolled back to `AwaitingHandoff`: `check_empty` fails, and unlock is refused;
   - rolled back to `Installing`: `materialize` runs again. Cursors cannot fall, because high-water is max'd with the previous value, fences are monotone, bindings are unioned and extra roots are refused. But `paid_invoices`, `used` and the vault writer sequence (reset to 1) are overwritten with the package's older values.

   This needs a home-directory snapshot taken during the `Installing` window, and it shares the root cause of the filed record-rollback issue. Not filed separately (see Notes).

Gap: none new. Whole-OS-account or VM clones of a prepared receiver (identical `st_dev`/`st_ino`) would let one package activate two clones. This is a documented limitation (`restore-trust-model.md:33-35`), so it is not filed.

## Issues filed

None. The one gap found in this batch is already covered by `issues/plausible/handoff-retirement-recorded-only-in-installation-record.md`.

## Unanchored findings

None.

## Out-of-scope observations

- `importmnemonic overwrite=true` of a different seed into a retired source's directory deletes `handoff.stage` (`wallet_restore.cpp:202`). The undelivered package is then lost for good. This is liveness only, and the explicit overwrite confirmation is required.
- `HandoffAccountState::pending_spends` is serialized but never applied by `materialize`. It is not relevant to leaf safety (this was also noted by a prior run).

## Notes

- The sibling "Handoff authentication keys are domain-separated" is not labelled in this batch. In the code, the authority, the receiver request, every marker and (for account 0) the installation record and ticket all use the same MAC key, `SHA256("SPCHWMAC" || seed(account,0,0,0))`, separated only by their 8-byte magic. The paper asks for a distinct `K_xfer`. The vault key is separate. A future dispatch should argue that item explicitly.
- Under D, the record-rollback-to-`Installing` re-materialize (overwriting invoices, used coins and the vault writer sequence) bears on "Writer checkpoint and sequence monotonicity". It shares the root cause of the filed record-rollback issue.

## Items to add to enumeration lists

- **To `failure-modes.md`**: "A retry of an interrupted receiver activation (`Installing`) re-applies the package over state that the receiver has since advanced, overwriting payment history, used-coin sets or the writer sequence instead of merging them."
- **To `failure-modes.md`**: "A redelivery-only artifact needed after retirement (the stage file) can be deleted by a path that does not consult the retirement record, leaving neither installation able to sign."
- **To `code-locations.md`**: `wallet/walletd/src/wallet_rpc_transfer.cpp: authenticate_transfer / retirehandoff / activatehandoff` (the code behind the listed RPCs; the line numbers in the existing `handoff_retirement.cpp` entries are stale: `retire_handoff` is at lines 61-84, not 348-371); `wallet/core/src/atomic_file.cpp: atomic_write / sync_directory` (the durability basis of retirement).
- **To `spec-statements.md`**: none.

## Missing from targets

Nothing.

## Ambiguities / uncertainties

- "Newer epoch" in item C: I read it as "an activation the receiver has never applied before". The code satisfies this with one-shot record states, not a counter. If the coordinator wants a literal stored epoch, treat that as a design divergence (already noted in the TLA issue), not a safety gap.
- Every verdict here is static. No build or test was possible in this container. The confirming tests are listed per item above.
