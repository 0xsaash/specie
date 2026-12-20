# Sub-property Audit Run: delegated caps, role allow-lists, recovery/handoff confirmations, passphrase rate limit

**Batch**: `security-properties.md#walletd-local-api-authentication-and-authorization/lesser-credentials-are-confined-to-their-roles` (three leaves) plus `.../lock-unlock-and-idle-lock-state/passphrase-guessing-is-rate-limited`

**Items audited**:
- A (Delegated payment credential is restricted and capped): argument closes. Dispatch restriction comes from the framework allow-list (`send,getpaymentstatus`). Inside `send`, the delegated branch demands a payment ID, refuses risk arming and recovery installations, and does not touch the idle timer. Caps are checked and charged under the signer mutex in `BindOnceSigner::bind_inputs` → `check_delegated_budget`, then `reserve()` persists the charge inside the binding record (`binding_store.cpp` flag 0x40). A clock behind any recorded charge throws. The one open item, idle-lock starvation by polling, is already filed as `idle-lock-tick-starved-by-concurrent-rpc-holding-wallet-mutex.md`; nothing new filed.
- B (Role allow-lists are enforced uniformly): argument closes. Role users always have a whitelist entry, so `ExecuteHTTPRPC` enforces it whatever `g_rpc_whitelist_default` says. Every batch element is checked before any element runs. walletd parses no `-rpcwhitelist`, `-rpcauth` or config file into `gArgs`, and serves only the exact-match `/` handler.
- C (Recovery and handoff confirmations require the operator console): argument closes. A `RecoveryApproval` can be minted only by `RecoveryOperator::confirmed`, whose sole subclass is `RecoveryConsole`. That class reads a random per-prompt code from a foreground `/dev/tty`. The approval is single-use and bound to signer and terms. `retirehandoff` needs the passphrase (under the cooldown). Neither role allow-list includes any recovery or handoff method.
- D (Passphrase guessing is rate-limited): gap, issues filed. `importmnemonic prepare_handoff=true` re-entry on a prepared receiver is a passphrase oracle with no cooldown (`importmnemonic-handoff-reentry-is-uncooled-passphrase-oracle`, Low). The cooldown lives only in process memory (`passphrase-cooldown-held-only-in-process-memory`, Info).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Delegated charge equals the maximum value that can leave the wallet`: charge = `outputs[0].amount + tx.fee`, where `tx.fee` is `fee_max` (fee + security ceiling) and the node recomputes the floating last (change) output. Holds.
- Inside A: `Delegated failures burn no change address or leaf`: `commit_change` is deferred into `reservation.prepare_change`, which runs after the budget check under the signer lock. Holds.
- Inside B: `Batch pre-check and execution parse the same method field`: both use `find_value("method")` on the same UniValue object. Holds.
- Inside C: `Recovery approval is unforgeable outside the console`: private constructor, friend `RecoveryOperator`, a single subclass, consumed by `std::exchange(signer_, nullptr)`. Holds.
- Inside D: `Every API path that opens seed.enc with a caller passphrase is counted`. Gap at `prepare_receiver` (oracle) and at `restore_from_mnemonic` (not counted, but no oracle found).
- Inside D: `Cooldown survives restart and clock change`: survives clock change (steady_clock), does not survive restart.

**Context loaded**: spec statements `#ws-delegated-credentials`, `#ws-scenario-07-delegated-caps`, `#rt-observer-credential`, `#rt-delegated-allowance-rules`, `#rt-delegated-reserve-before-sign`, `#rt-recovery-console-first-repeat`, agent-operations entries (`#ao-*`), `#og-delegated-allowance`, `#walletd-passphrase-cooldown-comment`, `#ff-placement-and-payment-fields`, the handoff steps (`QuiesceRetire`), and the recovery-sign human-authorization statement. Failure modes from the walletd-auth section (lines 382-412 of `failure-modes.md`) and the recovery-confirmation-channel modes (193-194). Code: `node/src/bitcoin_shell/httprpc.cpp` (full), `rpc/request.cpp` `parse`, `rpc/server.cpp` `execute`/`stop`/command table, `httpserver.cpp` handler matching; walletd `wallet_server.cpp`, `wallet_rpc_payment.cpp`, `wallet_rpc_context.cpp`, `wallet_spend.cpp` (`PreparedSpend::sign`), `wallet_request.cpp`, `wallet_rpc_recovery_review.cpp`, `wallet_recovery_console.cpp`, `wallet_recovery_review.hpp`, `wallet_rpc_transfer.cpp`, `wallet_rpc_setup.cpp` (createwallet, prepare_receiver, importmnemonic, exportmnemonic), `wallet_restore.cpp` (restore_from_mnemonic), `wallet_unlock.cpp`, `wallet_disaster_restore.cpp`, `wallet_rpc_vault.cpp` (vaultsetlocation), `handoff_activation.cpp` (`require_empty_handoff_receiver`), `installation.cpp` (`prepare_wallet_handoff`), `wallet_recovery_markers.cpp` (`datadir_in_creation_state`), `main.cpp` (main loop); walletcore `binding_sign.cpp`, `delegated_budget.cpp`, `tx_sign.cpp`, `tx_builder.cpp`, `binding_store.cpp` (charge codec), `recovery_sign.cpp`, `recovery_approval.h`, `binding.h`.

## Argument summary

### A: Delegated payment credential is restricted and capped

Claim (strongest reading): a caller holding only `.delegate.cookie` can (i) invoke only `send` and `getpaymentstatus`, alone or in a batch; (ii) through `send`, sign only an ordinary 2-output, version-1, non-lock payment with wallet change, identified by a payment ID, with no recovery-risk arming and not on a recovery installation; (iii) never cause cumulative debit (recipient amount plus maximum signed fee) above `per_payment` per payment or `per_window` per rolling window, under any concurrency; (iv) leave each charge durably recorded with its binding, so restart, retry, reorg and handoff keep it; (v) be refused when the clock is behind any recorded charge; (vi) never refresh the operator's idle timer.

1. **Dispatch.** `StartWalletRpcServer` (`wallet_server.cpp:143`) registers user `wallet-delegate` with whitelist `send,getpaymentstatus` through `HTTPRPCUser`. `InitRPCAuthentication` (`httprpc.cpp:318-340`) puts it into `g_rpc_whitelist`, so `user_has_whitelist` is true, and `ExecuteHTTPRPC` rejects any other method, whether singleton or anywhere in a batch, with HTTP 403 (see B).
2. **Payment shape.** `send` (`wallet_rpc_payment.cpp:235-253`) sets `delegated = req.authUser == delegated_user`, calls `require_unlocked`, not `require_keys`, so the timer is untouched (vi), and refuses unless limits are configured, a payment ID is present (`payment_request`), `allow_recovery_risk` is not armed, the signer exists and the wallet is not a recovery installation. `sign_tx` (`tx_sign.cpp:67-73`) then requires `!allow_reserve`, version 1, no `a_lock`, exactly two outputs, and a last output that is a change-branch address of this wallet or the peeked change. `commit_change` (`wallet_spend.cpp:120-128`) narrows that further to the peeked change.
3. **Atomic cap.** `bind_inputs` (`binding_sign.cpp:61-112`) holds `mu_` (the signer's recursive mutex) across `find_request` (duplicate ID), `check_delegated_budget(map_, limits, outputs[0].amount + fee_max, now)`, `prepare_change`, and `reserve()`, which merges into `map_` and calls `persist()`. Separately, every RPC handler holds the global `g_wallet_mtx` through `RpcTrace`. Concurrent delegated sends, including two `send` elements in one batch, are therefore serialized, and each sees the previous charge in `map_`. `check_delegated_budget` (`delegated_budget.cpp`) counts each payment ID once, refuses inconsistent duplicates, and cannot underflow, because `valid()` requires `per_payment <= per_window` and `units <= per_payment` is checked first.
4. **What the charge is anchored to.** `rb.outputs = tx.outputs` and `rb.fee_max = tx.fee` (`tx_sign.cpp:43,50`) are copied from the same `Tx` whose digest is bound. `TxBuilder::build`/`build_from` set `tx.fee = fee + security_fee_ceiling` and fund a floating last output that the node recomputes (`tx_builder.cpp:44-46,82-97`). So the value leaving the wallet is at most `outputs[0].amount + fee_max`, which is exactly the charge. Both terms are bounded by `A_MAX`, so the sum does not overflow.
5. **Durability.** The charge is assigned into `binding.request->charge` before `reserve()`. `binding_store.cpp:210-289` serializes and deserializes `{units, reserved_at}` under flag `0x40`, rejecting zero fields. The same record codec is used for the vault and the handoff journal (a spec statement says these fields "travel with the binding"). No pruning path for bindings exists (no `erase` on `map_`). A retry returns through `recorded_payment` (`wallet_request.cpp:60-83`) without charging again or rebroadcasting. Mismatched terms raise `PAYMENT_ID_CONFLICT`.
6. **Clock.** `now` is `system_clock` floored to seconds. `now <= 0` refuses. Any charge with `reserved_at > now`, inside or outside the window, raises `DELEGATED_CLOCK_REGRESSED` (`delegated_budget.cpp:23-24`). The adversary does not control the wall clock (a node timestamp is never used).
7. **Failure modes checked.** FM 385 (non-atomic, not persisted, reset by restart, rotation or limit change, clock regression, bypass via other methods): all closed by steps 3-6. Limits are re-read from `ctx.delegated_limits` at each call and applied to the persisted charges. FM 386 (extend the idle lock, trigger rebroadcast, choose change, arm risk, reach recovery or handoff): the idle part is open through mutex starvation and already filed; the rest is closed.

Gap: idle-lock starvation (existing issue). Otherwise holds.

### B: Role allow-lists are enforced uniformly

1. **Configuration.** walletd never calls `ParseParameters`/`ReadConfigFiles`. It sets `gArgs` only through `ForceSetArg` (`wallet_server.cpp:112-121`), so `-rpcwhitelist`, `-rpcauth`, `-rpcpassword` and `-rpcwhitelistdefault` are all absent. `g_rpc_whitelist_default` is false, and the operator `__cookie__` user has no whitelist and is allowed everything, as intended. The role users get their whitelist from `extra_users` (`httprpc.cpp:320`), so `user_has_whitelist` is true for them regardless of the default flag (`httprpc.cpp:107-116,137-151`). Repeated entries for a user intersect, so they can only narrow the set. `InitRPCAuthentication` clears `g_rpcauth` and `g_rpc_whitelist` on each start, and cookies rotate.
2. **Authentication binds the user.** `RPCAuthorized` sets `authUser` from the Basic header, and `CheckUserAuthorized` requires both a username match and the HMAC of that entry, so a role password cannot be presented as `__cookie__`.
3. **Batches.** The array branch checks every element's `find_value("method").get_str()` against the whitelist before executing any element. A non-object, a missing method or a non-string method throws, and the whole batch is rejected. Execution then calls `jreq.parse`, which reads the same `find_value("method")`, so the checked and executed methods coincide even with duplicate keys.
4. **Transports.** Only `RegisterHTTPHandler("/", exactMatch=true, ...)` is registered (`httprpc.cpp:352`). `/wallet/` is compiled out, walletd registers no REST handler, and there are no Unix sockets. The CLI and the Tauri shell use the same HTTP endpoint with the operator cookie. Their allow-list behaviour is the front-end sub-property, already covered by filed issues.
5. **Framework default methods** (`help`, `stop`, `uptime`, `getrpcinfo`, `rpc.discover`, `getopenrpcinfo`) are not on either role list.

Holds.

### C: Recovery and handoff confirmations require the operator console

1. Neither role list contains `previewrecoverysweep`, `reviewrecoverysweep`, `signrecoverysweep`, `importmnemonic` (including `recovery_destination`), `previewhandoff`, `stagehandoff`, `retirehandoff` or `activatehandoff` (B).
2. Fresh recovery signing goes only through `PreparedSpend::recovery` → `BindOnceSigner::sign_recovery_leaf`, whose only caller is `signrecoverysweep`. It requires a `RecoveryApproval` whose constructor is private (friends `RecoveryOperator`, `BindOnceSigner`). The only `RecoveryOperator` subclass in non-test code is `RecoveryConsole`, which is created only with `--recovery-console` and only if `/dev/tty` is the foreground, canonical-mode terminal (`wallet_recovery_console.cpp:26-54`). Each prompt flushes queued input, shows a fresh 4-byte random code on the tty, and accepts only `<WORD> <code>\n` within 90 s while the session is current. The approval is consumed with `std::exchange(signer_, nullptr)` and bound to `review_terms(tx, digest, tip)` and the request hash. `use` must match `recovery_use()` unless the operator chose `BlindRepeat`, and `Unverified` is refused. FIRST, RESUME and REPEAT therefore all need tty input that no RPC credential carries. This covers FM 193 (RPC parameter, piped stdin, inherited terminal): an RPC caller cannot read the code from the tty. A local user with a PTY in the operator's session is outside the adversary model.
3. `reviewrecoverysweep` and the recovery-destination PIN use the same `prompt`. The review result grants no authority.
4. Handoff retirement: `retirehandoff` → `authenticate_transfer` requires the at-rest passphrase under the cooldown. The spec's "operator confirmation" for QuiesceRetire is that passphrase, which is not the console. Delegated and observer credentials can neither call the method nor hold the passphrase.

Holds for the delegated and observer adversaries the leaf names. Note: an operator-cookie holder who also has the passphrase can retire a handoff without the console. That is by design.

### D: Passphrase guessing is rate-limited

Claim: every API method that tests a caller-supplied passphrase against `seed.enc` goes through one shared attempt counter and backoff, under a lock, and the limit survives restart and clock change.

1. Passphrase checks reachable from the API (`grep at_rest_read|wallet_unlock`): `walletunlock` (counted), `exportmnemonic` (counted), `vaultsetlocation` custom directory (counted), `retirehandoff` and `activatehandoff` (counted through `authenticate_transfer`), `importmnemonic recovery_destination` → `check_directory` (counted), `createwallet` (unlocks with the passphrase it has just sealed; not an oracle), `importmnemonic` ordinary → `restore_from_mnemonic:126` (**not counted**), and `importmnemonic prepare_handoff` → `prepare_receiver:180` (**not counted**). The boot-time `--passphrase-file` is not API.
2. **Oracle analysis.** For `restore_from_mnemonic` with a phrase that is not the wallet's, a right and a wrong passphrase both end in the same refusal (`sealed_match` false vs nullopt leaves `need_overwrite`, `need_sole` and `replace_local_state` unchanged). The `R`/`H` branches are shadowed by the earlier ticket checks. No oracle. For `prepare_receiver` on a prepared receiver, the reply is `cannot authenticate the existing seed` versus `the existing seed differs` for any valid phrase. That is a clean, uncounted oracle → **filed** (Low). An earlier run dismissed it on the belief that the mnemonic was required; it is not.
3. **Concurrency.** All counted paths run inside `RpcTrace` (global mutex), so check-then-increment cannot race. There is one counter per daemon, not per connection or credential. FM 412 is closed.
4. **Durability.** The counter and deadline are `WalletContext` members using `steady_clock`. Clock changes do not reset them; restarts do. walletd's `stop` RPC is a no-op (`g_rpc_shutdown_request` is unset), and no auto-restart supervisor ships, so no API-only restart path was found → **filed** as Info (verification gap). FM 410 is partly open.
5. A successful check resets the counter (`note_passphrase_ok`). That is harmless, because it needs the real passphrase. A correct passphrase that an installation then refuses counts neither way, which is also harmless.

Gaps → two issues filed.

**Issues filed**:
- `issues/plausible/importmnemonic-handoff-reentry-is-uncooled-passphrase-oracle.md` (Low)
- `issues/plausible/passphrase-cooldown-held-only-in-process-memory.md` (Info)

**Unanchored findings**: none.

**Out-of-scope observations**:
- `walletunlock` counts "seed.enc malformed" (correct passphrase, corrupt payload) as a passphrase miss. This affects availability only.
- The `stop` RPC returns "stopping" in walletd but does nothing, which could mislead operators.

**Items to add to enumeration lists** (not applied):
- **To `failure-modes.md`**: "An idempotent re-entry or 'same seed already sealed?' check opens the sealed seed with a caller passphrase outside the shared cooldown, and its error distinguishes a wrong passphrase from a different seed (passphrase oracle that needs no mnemonic)."
- **To `failure-modes.md`**: "A role allow-list is checked on a different field or parse of the request than the one dispatched (duplicate JSON keys, method aliases, named-vs-positional transforms)." This was checked here and holds, but no list item names it.
- **To `code-locations.md`**: `wallet/walletd/src/wallet_rpc_setup.cpp` `prepare_receiver()` lines 173-194 (passphrase check outside the cooldown); `wallet/walletd/src/wallet_restore.cpp` `restore_from_mnemonic()` lines 125-140 (uncounted `at_rest_read`); `wallet/core/include/specie/wallet/recovery_approval.h` (`RecoveryApproval`/`RecoveryOperator` access control); `node/src/bitcoin_shell/rpc/server.cpp` `stop()` (no-op in walletd).
- **To `security-properties.md`**: under D, the child "Every API path that opens the sealed seed with a caller passphrase shares the counter, and its errors do not reveal correctness to an uncounted caller."

**Missing from targets**: none.

**Ambiguities / uncertainties**:
- The spec does not require the cooldown to be durable. "Durable" comes from the sub-property wording, so the Info issue rests on that reading.
- C names "the operator console" for handoff retirement, but the code (and the spec's QuiesceRetire) uses passphrase re-authentication instead. I read "operator confirmation that delegated/observer credentials cannot provide" as satisfied by the passphrase.
- Confirm on a build that a prepared receiver passes `require_empty_handoff_receiver` on re-entry (the static reading and the existence of the sealed branch both indicate it does).

Items audited:
- A (Delegated payment credential is restricted and capped): argument closes. Allow-list dispatch, payment-ID and shape restrictions, cap checked and charged under the signer lock and persisted in the binding record, fails closed on clock regression. The only gap is idle-lock starvation, already filed.
- B (Role allow-lists are enforced uniformly): argument closes. Role users always have whitelists, so the default flag does not matter. Every batch element is checked before any runs. There is one exact-match HTTP handler and no config parsing.
- C (Recovery and handoff confirmations require the operator console): argument closes. Approval can only be minted by the foreground-tty console with a random code, is single-use and terms-bound. Retirement needs the passphrase, and neither role can call it.
- D (Passphrase guessing is rate-limited): gap. The `prepare_receiver` re-entry is an uncooled passphrase oracle (Low), and the cooldown is not durable across restarts (Info).
Items deferred: none
Items skipped: none
Issues filed: issues/plausible/importmnemonic-handoff-reentry-is-uncooled-passphrase-oracle.md; issues/plausible/passphrase-cooldown-held-only-in-process-memory.md
Out-of-batch findings: walletunlock counts a corrupt seed.enc as a miss; walletd `stop` is a no-op (both not filed)
Unanchored findings: none
Missing from targets: none
Items to add to enumeration lists: see section above
