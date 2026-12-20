# Sub-property Audit Run: Band-3 recovery gates (coverage, operator console, destination) and sole whole-tree ownership

**Batch**: security-properties.md lines 63 (A), 66 (B), 70 (C), 72 (D). These are depth-2 children of "Disaster-recovery evacuation never reuses a leaf" (A–C) and "Single active ordinary signer per seed" (D). A's children (lines 64–65) and B's subtree (lines 67–69) were read as context for how they compose. They are not labeled here. Run `2026-12-20-1336` argued the parents and was read as research only; it had not read the console or review RPC code. I re-read every step below.

**Items audited**:
- A (Recovery coverage is continuous): the argument closes. Only two code paths ever write a non-empty coverage into the installation-held head: a non-blind local `sign_recovery_leaf` commit, and `materialize` for a retired recovery handoff. Every other write keeps or clears coverage, and any growth in leaves or bindings demotes `Resume` to `BlindRepeat` for good. A missing head means replay only. A data-directory rollback means `RECOVERY_JOURNAL_UNVERIFIED`. Residual risk: two cases are already filed or documented (joint rollback of head and data directory, and rollback of the record alone). No new issue.
- B (Recovery signing requires interactive operator authorization): the argument closes. `RecoveryApproval` can be built only through `RecoveryOperator::confirmed`, whose only production subclass is `RecoveryConsole`. The console reads `/dev/tty`, requires the foreground process group and canonical mode, and asks for a fresh 32-bit code typed after the input queue is flushed. The signer then re-derives the use under its lock. No RPC parameter carries the decision, and observer and delegate roles cannot reach the recovery methods. No issue.
- C (Recovery destination pinning): the argument closes. Every output is checked against the pinned destination on the signing path (`sign_recovery_leaf`) and the replay path (`permits_replay`). There is no change output; the residual goes to the fee and `conserves()` holds. Seed-derived destinations are rejected within the probe set (accounts 0, the requested account and inventoried accounts; both branches; gap limit plus at least 4 indices) and against every allocated root at quote, sign and handoff. Outside that set the spec leaves the check to the operator, as documented. No issue.
- D (Sole whole-tree ownership records and verification): the argument closes for the shipped walletd. One fragility was filed at Info: `unenrolled-bind-once-signer-defaults-to-whole-tree`. The verification holds only because walletd installs the range provider last and resets the signer on any failure; the library's own default is whole-tree. Known gaps upstream of this item are already filed (`sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation`, `absent-tree-cursor-and-highwater-read-as-first-use`).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `A missing recovery head is permanent replay-only`. `existing_recovery_head` returns an empty path, so `recovery_journal_` is null and `recovery_use()` returns `Unverified`. A head is initialized only for a new (placement, account) scope in `prepare_disaster_recovery`, or by `install_retired_handoff`, so a deleted head is never silently recreated. Holds.
- Inside A: `Coverage growth is sticky`. `persist()` commits with `new_coverage = nullopt` and keeps the old coverage, while leaves and bindings only grow (union). Once current ≠ stored, the state stays `BlindRepeat`. A blind commit clears coverage, and nothing sets it again except a handoff, which a blind source refuses. Holds.
- Inside B: `Terminal challenge cannot be answered without reading the terminal`. A random 4-byte code is shown on `/dev/tty` only, after `tcflush(TCIFLUSH)`. An exact line match is required, any other input cancels, and there is a 90 s timeout plus session, foreground and hangup checks. Holds against RPC callers and other OS users. It does not hold against a same-user process that drives the pty, which is outside the threat model.
- Inside B: `The signer re-derives the use after the unlocked wait`. `sign_recovery_leaf` recomputes `recovery_use()` under `mu_` and accepts only `approval.use_ == use` or `BlindRepeat`. Holds.
- Inside C: `The destination-independence probe is bounded`. The probe covers accounts {0, requested, inventory}, both branches, and indices up to max(first untouched past the gap, 4). That matches `#bx-sign-evac` ("finite discovered address set"). Holds as specified.
- Inside D: `Ownership is re-verified at every ordinary leaf selection, not only at unlock`. `next_leaf_for` → `usable_ranges` → `has_sole_whole_tree`. Holds.
- Inside D: `The ordinary signer fails closed when no range provider is installed`. **Gap (Info, filed)**: the library default is whole-tree.

**Context loaded**:
- Code (read in full unless noted): `wallet/core/src/recovery_sign.cpp`, `recovery_journal.cpp`, `recovery_approval.h`, `recovery_journal.h`, `recovery.cpp` (`recover`), `binding.cpp` (constructor, `set_device`, `next_leaf_for`, `permits_replay`, `regenerate_`, `require_unfrozen`), `binding_store.cpp` (`persist_records`, `load`); `wallet/walletd/src/wallet_recovery_console.cpp`, `wallet_recovery_review.hpp`, `wallet_rpc_recovery_review.cpp`, `wallet_rpc_recovery_preview.cpp` (lines 1–211), `wallet_disaster_restore.cpp`, `installation_recovery.cpp`, `handoff_activation.cpp` (lines 60–200), `handoff_state.cpp` (lines 15–40, 95–197), `wallet_signer_setup.cpp`, `wallet_unlock.cpp` (lines 100–290), `wallet_restore.cpp` (lines 200–300), `wallet_rpc_context.cpp` (global mutex, ticks), `wallet_rpc_session.cpp` (`walletunlock`), `wallet_spend.cpp` (`PreparedSpend::recovery`, `broadcast`), `wallet_server.cpp` (role allow-lists), `main.cpp` (flags, console construction, legacy boot), `installation_directory.cpp`.
- Spec statements: `#ws-wr-cursor-recovery-band-allocation`, `#ws-wr-cursor-verified-resumption`, `#ws-wr-restore-path2-disaster`, `#ws-single-signer-whole-tree`, `#ws-sole-ownership-verification`, `#ws-range-overlap-alarm`, `#bx-sign-evac`, `#bx-replay`, `#bx-verified-resumption-two-cases`, `#bx-blind-repeat-not-security-level`, `#rt-recovery-destination-check`, `#rt-recovery-console-first-repeat`, `#rt-sign-recovery-sweep`, `#rt-recovery-journal-unverified-blind-repeat`, `#ff-recovery-journal-publication`, the agent-operations "human-only" passage.
- Failure modes: lines 14–20 (rollback, including the recovery journal plus head), 42–56 (ownership records), 168 (permission flags), 185–200 (verified resumption, operator authorization, destination pinning), 448 (design assumptions).

## Argument summary

### A — Recovery coverage is continuous

Claim (strongest reading): a fresh Band-3 draw is classed `First` or `Resume` (machine-verified) only when the installation's local journal is the current, uncopied, unrolled-back write-ahead journal, or when its coverage came from the exact authenticated retirement of a prior recovery installation. In every other state the draw is either refused (`Unverified`: replay only) or requires `BlindRepeat`. The adversary can crash the process, roll back or copy the data directory, supply passive backups, report chain and mempool leaves, and run a second installation.

1. **The head is held outside the data directory.** `recovery_head_path(installation_dir, id)` is `~/.specie-wallet-installation/recovery-<id>.head` (`installation_recovery.cpp:50-56`, `installation_directory.cpp:9-14`). Here `id = sha256(placement || account)` (`recovery_ticket_bytes`), so each (data directory, account) has its own head. The head is seed-MAC'd with the prefix `SPCRECHD || destination || filename || 0` (`recovery_journal.cpp:44-51, 83-104`).
2. **The journal is bound to its head.** `RecoveryJournal::verify` requires the on-disk head to equal the cached state, and `sha256(bindings.dat)` to equal `head.file` (`:132-135`). `reconcile` (on open) accepts a mismatched store only if `.next` hashes to `head.file` (`:117-130`). A rolled-back, copied or deleted `bindings.dat` therefore throws `RECOVERY_JOURNAL_UNVERIFIED`. The signer constructor runs `reconcile` before `load` (`binding.cpp:19-25`), so the signer cannot even be built.
3. **Use classification.** `recovery_use()` (`recovery_sign.cpp:77-85`) returns:
   - `Unverified` if there is no destination, no journal, a storage failure or a pending freeze;
   - otherwise, after `verify`: `Resume` iff stored coverage equals `recovery_coverage(leaves, bindings)`;
   - `First` iff there is no coverage and no leaves;
   - else `BlindRepeat`.

   `recovery_coverage` hashes every leaf bitmap and every disaster-band binding's path and digest (`:51-64`). Both inputs come from the file `verify` just pinned.
4. **Who can write coverage?** `RecoveryJournal::commit` takes a coverage value from exactly two production callers:
   - (a) `sign_recovery_leaf` (`recovery_sign.cpp:207-211`). It stores `recovery_coverage(next_leaves, next_bindings)` only when neither the approval nor the current use is `BlindRepeat`; otherwise `clear_coverage = true`.
   - (b) `materialize` on a recovery handoff receiver (`handoff_activation.cpp:126-132`). It stores `transferred_coverage`, computed from the authenticated staged journal before chain observations are merged, and only when `state.recovery_started`. That flag is true only if the source's use was `Resume` with no unjournaled chain observations (`handoff_state.cpp:109-116`).

   Every other write is `persist()` (adopt, freeze, checkpoint), which keeps the stored coverage. Since leaves and bindings only grow by union, any new observation or import makes current ≠ stored, and that mismatch is permanent. So coverage is extended only by the installation's own draw or by the exact retirement. This matches `#bx-verified-resumption-two-cases`.
5. **Passive imports never extend coverage.** `vaultimport` on a recovery installation goes through `adopt_bindings`, which calls `persist()` with the coverage kept. If the import adds leaves, the next use is `BlindRepeat`. This matches `#ff-recovery-journal-publication` ("contributes exclusions and replay records without extending verified coverage").
6. **A missing journal permits replay only.** With no head, `open_disaster_recovery` returns an empty head path. The signer then has no journal, its use is `Unverified`, and `confirm_spend` and `sign_recovery_leaf` both refuse. `sign_bound_recovery` (replay) needs only `permits_replay`, the recovery bit and an unfrozen owner (`recovery_sign.cpp:87-120`). This matches `#ws-wr-cursor-verified-resumption`.
7. **Copies, second data directories and stale packages.**
   - A copied recovery directory has a placement mismatch, so the ticket check fails with `RECOVERY_INSTALLATION_MISMATCH` (`installation_recovery.cpp:159-163`).
   - A second data directory for the same account on the same installation is refused (`:125-129`).
   - A stale or superseded handoff package cannot activate. Authority is MAC'd only for the retired transfer id, and the receiver pins (source, id) on first install. This was argued in run 1336 and re-checked here against `activate_handoff`.
8. **Residual gaps, both already known.**
   - (i) Rolling back the installation record alone re-arms a retired recovery source: filed as `handoff-retirement-recorded-only-in-installation-record`.
   - (ii) Rolling back the head and the data directory together (for example a home-directory snapshot, since both live under `$HOME` by default) makes `verify` pass, and the use comes back `Resume` over history the installation can no longer see. This is the paper's "unrolled-back store" assumption. It is documented in `restore-trust-model.md:428-430` ("Restoring both … from an old snapshot also loses that evidence. Treat that situation as an interrupted recovery."). It is bounded: a lost post-snapshot batch that confirmed or reached the mempool is re-observed and demotes the use to `BlindRepeat`. Only unbroadcast or dropped post-snapshot batches remain, and they collide with probability about k/16384. Because it is documented and is the same class as the whole-state rollback issue `in-place-datadir-rollback-undetected-with-default-vault`, I did not file it. See Ambiguities.

Conclusion: the argument closes for every single-store fault. Joint rollback is a documented hazard.

### B — Recovery signing requires interactive operator authorization

Claim: a first draw, a resumed draw and a blind repeat each need a decision typed by a human on the daemon's foreground terminal for that exact batch. No RPC credential (operator, observer, delegate), parameter or replayed artifact can substitute for it.

1. **Approval construction is capability-gated.** The `RecoveryApproval` constructor is private, with friends `RecoveryOperator` and `BindOnceSigner` only (`recovery_approval.h:30-46`). `RecoveryOperator::confirmed` is a protected static. Its only production subclass is `RecoveryConsole` (grep: the only other one is `core/test/recovery_sign_test.cpp`). Approvals are move-only. `sign_recovery_leaf` consumes the approval with `std::exchange(approval.signer_, nullptr)` and requires it to name `this` (`recovery_sign.cpp:128-129`).
2. **The console is the controlling terminal in the foreground.** It is constructed only with `--recovery-console` at startup. It opens `/dev/tty` and requires `tcgetpgrp(fd) == getpgrp()` and `ICANON`, otherwise the daemon refuses to start (`wallet_recovery_console.cpp:26-54`, `main.cpp:318-325`). At prompt time it re-checks foreground state, session, timeout and hangup before every poll (`:74-90`).
3. **The decision requires reading the terminal.** The quote is displayed (UniValue escapes control characters, so no terminal escape sequences come from node-supplied data), then queued input is flushed, then a fresh random 4-byte code is displayed. Only `"<ACTION> <code>\n"` is accepted. Anything else is `RECOVERY_REVIEW_DECLINED` (`:103-141`). The code never appears in RPC results, logs or exceptions.
4. **The RPC surface.** `signrecoverysweep` has no parameter for the decision. It refuses without a console (`wallet_rpc_recovery_review.cpp:76-80`). It computes `use`, releases the wallet mutex only around `confirm_spend`, then requires the same session and signer, rechecks the quote id (which covers the tip, inputs, outputs, `account_recovery_observed` and the known leaf set), and signs (`:83-97`). The idempotent path returns an existing receipt without signing (`:65-75`). `reviewrecoverysweep` grants nothing. `prepare_recovery_wallet` (pinning the destination) needs a `PIN <code>` on the console (`wallet_disaster_restore.cpp:111-122`).
5. **Roles.** The observer allow-list is `getinfo,getbalance,gethistory,getpaymentstatus,listpending`; the delegate allow-list is `send,getpaymentstatus` (`wallet_server.cpp:49,142-143`). The batch and transport uniformity of these lists was argued in run 1359 D. The delegate's `send` on a recovery signer is refused, and `next_leaf_for` also throws `RECOVERY_ONLY`.
6. **The signer re-derives the use.** In `sign_recovery_leaf`, under `mu_`: `use = recovery_use()`. It refuses `Unverified`, and refuses unless `approval.use_ == use || approval.use_ == BlindRepeat` (`:132-136`). It rejects a terms change (`review_terms` binds the digest, tip, slots, amounts and commitments), and refuses a recorded request id. An observation added during the unlocked wait turns `First` or `Resume` into `BlindRepeat`, so the stale approval is refused. A `BlindRepeat` approval forces `clear_coverage`, so the unverified status is durable (sub-leaf of A).
7. **Exact replay needs no console.** This is by design (`#bx-replay` has no `auth_human`). Replay regenerates the deterministic signature for a recorded digest only, so it discloses nothing new and is not a decision. Noted for the child at line 68 ("every Band-3 signature"); see Ambiguities.

Conclusion: the argument closes. The residual is a same-user process that controls the pty (for example an agent driving tmux). That is outside the stated adversary, and the agent-operations document forbids it.

### C — Recovery destination pinning

1. **Pinning.**
   - `prepare_disaster_recovery` writes the destination into the installation record when it latches `RecoveryOnly`, and refuses a different destination later (`installation_recovery.cpp:119-124`).
   - `build_bind_signer` gives the signer `identity.recovery_destination` from the record (`wallet_signer_setup.cpp:176-181`).
   - The handoff receiver takes it from the authenticated package (see A.7).
   - `signrecoverysweep` and `current_recovery_quote` refuse any other destination.
2. **Every output.** `sign_recovery_leaf` requires `out.owner == *recovery_destination_` for every output, with canonical words, `amount ∈ [FLOOR, A_MAX]`, a fee field (not an output), `conserves()`, and `version == 1` with no bridge fields (`recovery_sign.cpp:139-157, 185`). The quote builds only destination outputs (`wallet_rpc_recovery_preview.cpp:192-209`). Replay requires `permits_replay`: all outputs to the destination, v1, in the disaster band (`binding.cpp:201-208`). Broadcast serializes the signed `tx` itself (`wallet_spend.cpp:183-211`). There is no change output on any path, and the residual goes to the fee.
3. **Rejecting seed-derived destinations.**
   - At prepare time, `recover(..., &destination)` probes every account in {0, requested, inventory}, both branches, up to max(first untouched past `GAP_LIMIT = 1`, `RECOVERY_DESTINATION_PROBE = 4`), and throws `RecoveryDestinationOwned` (`recovery.cpp:96-103`).
   - It also checks `km->locate_owner(destination)` after unlock (`wallet_disaster_restore.cpp:97`).
   - At quote and sign time, `locate_owner` runs over every allocated root (`wallet_rpc_recovery_preview.cpp:50`, `recovery_sign.cpp:137`), and `sign_bound_recovery` requires source ≠ destination.
   - At handoff, `collect_handoff_state` re-checks.

   The wallet itself never hands out an index beyond the first untouched one (receive rotation needs an on-chain receipt), so the probe covers every address the wallet has shown.
4. **The limit.** A destination at an unused account outside the inventory, or beyond the probe, derived from the same seed, passes. The spec scopes the check to "its finite discovered address set … for an external address, verifying seed independence rests with the operator" (`#bx-sign-evac`), and `#rt-recovery-destination-check` documents it. The console's `PIN` prompt asks the operator to verify on an independent wallet.

Conclusion: the argument closes as specified.

### D — Sole whole-tree ownership records and verification

1. **Recording.** A new wallet (`createwallet`, `--seed-hex` legacy boot) unlocks through `unlock_seed_wallet` → `build_bind_signer`. When there are no ranges, the wallet was not previously claimed, there is no frozen branch and every allocated tree cursor is 0, `ensure_sole_device_ranges` appends `(device_id, 0, [0, 2^16))` and `(device_id, 1, [0, 2^16))`. It then `store_ranges` (seed-MAC'd marker frame through an atomic write) and `autosave_vault(required = true)` (`wallet_signer_setup.cpp:94-138`). Both happen during unlock, before any RPC can sign. Any failure locks the wallet.
2. **The writer identity is local.** `w.device_id = identity.range_owner.empty() ? identity.id : identity.range_owner` (`:299`), from the installation ticket. A non-primary, non-reclaiming installation throws `DEVICE_TRANSFER_REQUIRED` (`:302-307`). Reclaim's adoption of `range_owner` belongs to Tier 2 (line 79).
3. **Verification at unlock.** `ensure_sole_device_ranges` returns `true` only if every record is a whole-tree claim of `w.device_id` and both branches are held. Foreign or partial records give `false` (no self-claim), and records are never trimmed or upgraded. Merged own and predecessor vault ranges (`load_own_vault`) are included before the check.
4. **Verification at every signature.** `set_device(w.device_id, usable_ranges)` (`:344`). `usable_ranges` returns `{}` unless `has_sole_whole_tree(w)` (`:35-59`). `next_leaf_for` throws on an empty candidate set (`binding.cpp:160-166`), and every fresh binding must equal `next_leaf_for` (`binding_sign.cpp:44, 84`). So ownership is re-verified against live `w.ranges`, including ranges merged by a later `vaultimport`, at each leaf selection. That is stronger than the spec's "at unlock".
5. **Before handoff.** `with_handoff_source` runs `require_source_ranges` on both live `w.ranges` and the own backup's ranges (writer equal, `change ≤ 1`, `[0, 2^16)`, both branches), plus `durable_ranges_match` and a writer check on the own vault (`handoff_state.cpp:18-27, 168-182`).
6. **Unlock paths.** The CLI and Tauri both reach walletd's `walletunlock` (Tauri passes a keychain passphrase), which calls `wallet_unlock` → `unlock_seed_wallet`. `createwallet`, `importmnemonic` (`restore_from_mnemonic` → `unlock_seed_wallet`) and `prepare_at_tip` use the same function. The legacy boot calls `build_bind_signer` directly and exits on failure. There is no other unlock path.
7. **Gap (Info, filed).** `next_leaf_for` defaults to the whole tree when `ranges_for_` is unset. walletd is safe because `set_device` is installed last, the global mutex covers unlock, and failures reset `w.signer`. That is construction order, not a signer invariant.

Conclusion: the argument closes for the shipped code, with one fragility filed. Gaps upstream of this item are already filed (seed-only copy bootstrap; absent tree files read as cursor 0).

**Issues filed**:
- `audits/wallet-onetime-key/issues/plausible/unenrolled-bind-once-signer-defaults-to-whole-tree.md` (Info)

**Unanchored findings**: none.

**Out-of-scope observations**:
- A fresh wallet whose required `autosave_vault` fails after `ranges.dat` was written cannot unlock afterwards. On the next unlock it is `previously_claimed` and has no own vault, so it throws "configured signing-range vault is missing". This is a liveness problem only and fails closed.

**Items to add to enumeration lists** (not applied, per the operator's instruction):
- To `security-properties.md`, under D: "The ordinary signer fails closed without an installed ownership provider: leaf selection refuses rather than defaulting to the whole tree when no device range provider is set."
- To `security-properties.md`, under B (line 66): "Exact Band-3 replay needs no operator decision and regenerates only the recorded signature." This makes explicit the exception to "every Band-3 signature" in the child at line 68.
- To `failure-modes.md`: "A library-level signing object defaults to the permissive authority state (whole tree, no ownership check) when its caller omits an enrollment step, so ownership enforcement depends on caller construction order and exception cleanup."
- To `failure-modes.md`: "Terminal-based human confirmation can be answered by terminal answer-back or escape-sequence injection from displayed untrusted data." Checked: UniValue escapes control characters and input is flushed before the code is shown.
- To `code-locations.md`: `wallet/walletd/src/installation_directory.cpp: installation_directory()` (`$HOME/.specie-wallet-installation`, which holds the recovery heads and records in the same home-directory snapshot domain as the default data directory); `wallet/walletd/src/wallet_rpc_context.cpp: wallet_sync_tick / wallet_idle_lock_tick` (`try_to_lock` on `g_wallet_mtx`, which is what keeps a half-built signer invisible).
- To `spec-statements.md`: `wallet/docs/restore-trust-model.md:428-430` "Restoring both the operating system's installation record and the wallet directory from an old snapshot also loses that evidence. Treat that situation as an interrupted recovery." This is the documented bound for joint rollback of a recovery installation.

**Missing from targets**: none.

**Ambiguities / uncertainties**:
- A, joint rollback of head and data directory: the code reports `Resume`, and the console labels it "this installation's verified reservation journal". The docs say to treat the situation as interrupted, which the wallet cannot detect. I treated it as a documented hazard (consistent with property line 101's "documented as a hazard") and did not file. If the operator considers the console wording misleading, an Info issue is warranted. Confirming test: snapshot `$HOME` (head plus data directory), sign one recovery batch without broadcasting, restore the snapshot, and check that `recovery_use()` returns `Resume`.
- C: the item says "destinations derived from the recovered seed are rejected" without qualification. The code and spec reject only within the probe set. I read the item with the spec's scope.
- B: "per-signature" was read as per batch. One console approval covers every input address of one batch, and exact replays need none.
- Static only. Tests that would confirm or rule out each risk:
  - (A) delete `recovery-<id>.head` and check that unlock gives replay only and `signrecoverysweep` fails `RECOVERY_JOURNAL_UNVERIFIED`; `vaultimport` a passive backup with one extra leaf on a `Resume` installation and check `BlindRepeat`.
  - (B) run walletd with `--recovery-console` under `setsid` or in the background and check that startup fails; pipe the code to stdin and check it is ignored because the console reads `/dev/tty` and flushes it; inject a mempool Band-3 leaf during the wait and check `RECOVERY_QUOTE_CHANGED` or `RECOVERY_BLIND_REPEAT_REQUIRED`.
  - (C) prepare with a destination at account 0, change 1, index 3 and check `RecoveryDestinationOwned`; at index `first_untouched + 2` the check passes, as documented.
  - (D) the unit test in the filed issue; `vaultimport` a foreign whole-tree claim and check `NoLeafRange` on `send`.
