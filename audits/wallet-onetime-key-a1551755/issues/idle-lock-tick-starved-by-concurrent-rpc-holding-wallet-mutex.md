# Idle auto-lock is skipped whenever the wallet mutex is busy, so lesser-credential polling or a slow node can postpone it indefinitely

**Severity**: Low
**Impact**: A delegated-payment agent (or a slow node combined with routine status polling) can keep an `--idle-lock` wallet unlocked past its idle deadline for as long as it likes. Delegated payments keep signing and key material stays in memory, although the operator configured an automatic relock and the spec says delegated activity must not extend the session.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_rpc_context.cpp` (`RpcTrace`, `wallet_idle_lock_tick`, `require_unlocked`); `wallet/walletd/src/main.cpp:491-496`; `wallet/walletd/src/wallet_rpc_history.cpp` (`getpaymentstatus`); `wallet/walletd/src/wallet_payments.cpp:271-292` (`observe_payment`); `wallet/walletd/src/wallet_rpc_payment.cpp` (`send`, delegated branch)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#walletd-local-api-authentication-and-authorization/lock-unlock-and-idle-lock-state`
**Violates security property:** `security-properties.md#walletd-local-api-authentication-and-authorization/lock-unlock-and-idle-lock-state` (also bears on `.../lesser-credentials-are-confined-to-their-roles/delegated-payment-credential-is-restricted-and-capped`: "does not reset the idle lock")
**In scope of audit?** Yes

## Description

Two things enforce the idle lock: a tick on the main thread, and the in-memory `w.km` pointer that every signing path checks. The tick takes the global wallet mutex with `std::try_to_lock`. If the mutex is held at that moment, the tick returns without doing anything:

```cpp
// wallet/walletd/src/wallet_rpc_context.cpp:72-82
void wallet_idle_lock_tick(WalletContext& w, int64_t idle_ms) {
  std::unique_lock<std::mutex> lk(g_wallet_mtx, std::try_to_lock);
  if (!lk.owns_lock() || !w.km)
    return;
  const auto idle = ...(std::chrono::steady_clock::now() - g_last_activity).count();
  if (idle < idle_ms)
    return;
  wallet_lock(w);
  ...
}
```

Every RPC handler holds the same mutex for its whole duration, including node I/O (`RpcTrace` constructor, `wallet_rpc_context.cpp:24-26`). The signing gate checks only whether the wallet is currently unlocked, not whether the idle deadline has passed:

```cpp
// wallet_rpc_context.cpp:54-57
void require_unlocked(WalletContext& w) {
  if (!w.km)
    throw JSONRPCError(RPC_WALLET_UNLOCK_NEEDED, "wallet is locked; call walletunlock");
}
```

So the relock happens only when a 100 ms tick (`main.cpp:491-496`) finds the mutex free. A caller that keeps the mutex continuously held stops the relock without ever touching the idle timer.

The explicit `walletlock` RPC does not have this weakness. It constructs a `NodeIoAbortScope` (`wallet_rpc_session.cpp:84-88`), which aborts in-flight node I/O so it can win the mutex. The idle tick does not, and it skips instead of waiting.

## Attack Scenario and Steps

Setup: the operator runs `specie-walletd --delegated-payments=P,T,S --idle-lock=600` and gives an agent `.delegate.cookie`, as `docs/agent-operations.md` describes. The operator unlocks the wallet, then walks away and relies on the 10-minute relock to end the delegated session.

1. The agent opens k ≥ 2 connections (the server runs 16 RPC threads by default, `DEFAULT_HTTP_THREADS`). On each connection it calls `getpaymentstatus "<a known id>"` in a loop. That method is on the delegate allow-list.
2. Each call takes `g_wallet_mtx` for its whole run. Inside the lock, `observe_payment` (`wallet_payments.cpp:276-285`) makes at least five node RPCs, copies the coin tracker and runs `snapshot.sync(..., SYNC_WALL_BUDGET)` with a budget of up to 20 s. Because there are always waiters, the mutex goes straight from one holder to the next. The only free window is the microsecond hand-off gap.
3. The main thread's `try_to_lock` fails on almost every 100 ms sample. The sync tick also uses `try_to_lock`, so it is starved too. The live tracker therefore falls behind, and each `observe_payment` snapshot has more blocks to sync inside the lock, which lengthens each hold.
4. Interleaved with the polling, the agent calls `send` with fresh payment IDs. The delegated branch calls `require_unlocked`, which passes because `w.km` is still set. The payments are signed up to the per-payment and rolling caps, for as long as the agent keeps polling: hours or days after the operator's 10-minute idle deadline.

A variant needs no delegated credential. A malicious node holds every response close to the 15 s call deadline. A front end with the operator cookie, or an observer agent, polls `getinfo`, `getbalance` or `gethistory` every few seconds. Each poll holds the mutex for up to 15 s per node call, so polls overlap and the mutex stays held. The idle lock never fires, and the decrypted seed and signer stay resident. In this variant the only party that can sign is the operator's own front end (or a delegated agent, if configured).

**Attack Requirements and Assumptions:**
- Primary variant: the delegated-payment credential, an in-scope "lesser credential" adversary. It needs only methods that are on its allow-list.
- Variant: control of the node (in scope) plus routine status polling by any credential.
- The operator must have enabled `--idle-lock` and be relying on it to bound unattended unlocked time.

## Impact on Users

The spec (`specie-wallet-spec.tex:577`) requires that the delegated credential "MUST NOT reset the operator's idle-lock timer". The code honours this literally: delegated calls never call `note_wallet_activity`. But the agent gets the same effect, and more, by holding the lock the timer needs. Every spend still respects the delegated caps and the bind-once gate, so this does not cause leaf reuse. What fails is the operator's time bound on the delegated session and on how long secrets stay resident. The relock, and with it the wipe of `km_store`, the signer and `vault_key` in `wallet_lock`, is postponed for as long as the adversary chooses. The parent property says a locked wallet holds no usable cleartext secret, and the idle lock is the mechanism that is supposed to put the wallet into that state.

## Technical Details / Code Analysis

- `wallet/walletd/src/main.cpp:491-496`: the main loop calls `wallet_idle_lock_tick(ctx, idle_lock_s * 1000)`, then `wallet_sync_tick`, every 100 ms.
- `wallet/walletd/src/wallet_rpc_context.cpp:24-26`: `RpcTrace::RpcTrace` locks `g_wallet_mtx` (a plain `std::mutex`) for the lifetime of every handler.
- `wallet/walletd/src/wallet_rpc_context.cpp:72-82`: the idle tick quietly skips when `try_to_lock` fails. Nothing records a missed deadline, and no later check enforces it.
- `wallet/walletd/src/wallet_rpc_history.cpp:138-149`: `getpaymentstatus` takes `RpcTrace` and calls `observe_payment`.
- `wallet/walletd/src/wallet_payments.cpp:271-292`: `observe_payment` calls `node_status()` and `node_network_synced()` (two node RPCs each), runs `snapshot.sync(*w.chain, SYNC_CHUNK_BLOCKS, now + SYNC_WALL_BUDGET)` (`SYNC_WALL_BUDGET = 20 s`, `wallet_scan.hpp:20`), and calls `mempool_ids`, `get_block_count` and `get_block_hash`, all while holding the wallet mutex.
- `wallet/walletd/src/node_rpc_transport.cpp:44,145-182`: each node call may legitimately take up to the 15 s deadline.
- `wallet/walletd/src/wallet_rpc_payment.cpp` (`send`): delegated callers pass `require_unlocked(w)` (no deadline check) and go on to `PreparedSpend::sign`.
- Compare `wallet/walletd/src/wallet_rpc_session.cpp:84-88`: `walletlock` builds a `NodeIoAbortScope` so a busy node cannot hold it off. The idle path has no equivalent.

## Reproduction

None (static reading only; no build tools available). To confirm:
1. Start a regtest walletd with `--delegated-payments=1000000,10000000,3600 --idle-lock=5 --passphrase=...` against a node stub that delays every response by 2 s.
2. Run four concurrent loops of `getpaymentstatus <id>` using `.delegate.cookie`.
3. After 30 s, call `send` with a new payment ID using the delegate cookie. Expected (bug): it signs, and the log never shows "auto-locked after idle". Expected after a fix: `RPC_WALLET_UNLOCK_NEEDED`.
4. Unit-level alternative: hold `g_wallet_mtx` from a second thread across many `wallet_idle_lock_tick` calls whose deadline has passed, and assert the wallet is still unlocked afterwards.

## Recommendations

Enforce the idle deadline where it matters, not only in a best-effort tick. Two options:
- Have `require_unlocked` / `require_keys` (and `sweep_ready_twins`) compare `now - g_last_activity` with the configured idle limit. If it is exceeded, call `wallet_lock(w)` under the mutex the caller already holds, and refuse.
- Or make the tick blocking with priority: request a node-I/O abort as `walletlock` does, then take the mutex with `lock()` rather than `try_to_lock`.

Either way, the idle deadline should hold no matter how busy the RPC load or the node is.

## Validation Information
