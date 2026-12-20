# Passphrase attempt cooldown lives only in process memory and resets on every daemon start

**Severity**: Info
**Impact**: The brute-force limit on the at-rest passphrase is not durable. Every walletd start gets a fresh budget of three free guesses and the backoff starts over. With today's code an API-only attacker cannot trigger a restart, so this is a verification gap, not a working attack.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_rpc.hpp:94-95` (`WalletContext::unlock_fails`, `unlock_cooldown_until`); `wallet/walletd/src/wallet_unlock.cpp:288-308` (`throw_if_passphrase_cooldown`, `note_passphrase_miss`, `note_passphrase_ok`)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#walletd-local-api-authentication-and-authorization/lock-unlock-and-idle-lock-state/passphrase-guessing-is-rate-limited`
**Violates security property:** `security-properties.md#walletd-local-api-authentication-and-authorization/lock-unlock-and-idle-lock-state/passphrase-guessing-is-rate-limited` (the "durable" part of "a durable attempt cooldown")
**In scope of audit?** Yes

## Description

Two fields of the in-memory `WalletContext` hold the attempt counter and the deadline:

```cpp
// wallet/walletd/src/wallet_rpc.hpp:94-95
  unsigned unlock_fails = 0;
  std::chrono::steady_clock::time_point unlock_cooldown_until{};
```

```cpp
// wallet/walletd/src/wallet_unlock.cpp:288-308
void throw_if_passphrase_cooldown(const WalletContext& w) {
  const auto now = std::chrono::steady_clock::now();
  if (now < w.unlock_cooldown_until) { ... throw ... }
}
void note_passphrase_miss(WalletContext& w) {
  w.unlock_fails++;
  if (w.unlock_fails >= 3) {
    const long secs = std::min<long>(300, 1L << std::min<unsigned>(w.unlock_fails - 2, 9));
    w.unlock_cooldown_until = std::chrono::steady_clock::now() + std::chrono::seconds(secs);
  }
}
```

Nothing writes these fields to disk. Because `steady_clock` drives them, wall-clock changes cannot shorten the wait, which is good. A process restart, however, discards both fields. The sub-property and the failure mode `failure-modes.md` "The cooldown is reset by daemon restart, relock, credential rotation or clock change" both ask for a durable limit. The header comment in `wallet_rpc.hpp` calls it a "brute-force cooldown". The wallet spec does not state a durability requirement.

What keeps this from being exploitable today:
- The JSON-RPC `stop` method is in the table, but it does nothing in walletd. `g_rpc_shutdown_request` is set only by the node (`node/src/rpc/rpc_server_init.cpp:102`), never by walletd, so an API caller cannot stop the daemon.
- No supervisor (systemd unit or launchd plist) that restarts walletd automatically ships in the tree. The Tauri shell does not spawn walletd.
- The operator cookie rotates on every start, so after a restart the attacker needs a fresh credential.

Under the audit's threat model, the attacker "can induce crashes … at any point". Any crash an API caller can trigger (an assertion compiled live with `-UNDEBUG`, or an uncaught exception outside a handler), combined with a deployment that restarts walletd automatically, turns the 300 s cap into "three free guesses per restart". The cap is also short in absolute terms: about 288 guesses a day at steady state.

## Attack Scenario and Steps

Hypothetical. It needs a restart trigger the audit did not find.
1. The attacker holds an operator credential that survives cookie rotation (for example, script running inside the desktop webview, whose shell re-reads the cookie file on every call).
2. It makes three passphrase guesses (`walletunlock`), triggers a daemon crash, waits for the supervisor to restart walletd, and repeats.

**Attack Requirements and Assumptions:**
- An operator credential that is renewed transparently after restart.
- An API-reachable crash and an automatic restart policy. Neither was established in this run.

## Impact on Users

None demonstrated. This is hardening and a verification gap for a property the audit states as durable.

## Technical Details / Code Analysis

See the excerpts above. Every API passphrase check that does use the cooldown reads and writes these two fields under the global wallet mutex (`RpcTrace`), so there is no in-process race. The only gap is persistence across restarts.

## Reproduction

None. To confirm: make three wrong `walletunlock` calls, then a fourth (cooldown message), then restart walletd and call `walletunlock` again. The wrong-passphrase error returns at once, with no cooldown.

## Recommendations

Persist the miss count and the cooldown deadline in an owner-only file in the datadir, using a monotonic-safe encoding (for example, wall-clock deadline plus a boot-time check that refuses if the clock is behind the last recorded miss). Load it before the RPC server starts. Alternatively, document that the limit is per-process and rely on the Argon2id cost alone.

## Validation Information
[This section is to be filled in only by the issue-validator agent]
