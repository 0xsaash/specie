# Desktop shell and CLI send the operator cookie, passphrases and mnemonics to whatever process holds the walletd loopback port

**Severity**: Medium
**Impact**: Another unprivileged local user who binds the walletd port while walletd is down (after a crash or power loss) gets the at-rest passphrase on every unlock and the recovery phrase on any restore. It can also feed the user forged receive addresses, previews and "generated" mnemonics.
**Validation Status**: Plausible
**Location**: `wallet/ui/src-tauri/src/main.rs` (`walletd_rpc_blocking`, `biometric_unlock`, `endpoint_is_loopback`, `main`); `wallet/walletd/src/wallet_cli.cpp` (`HttpPost`, `ReadCookie`, `main`); `wallet/walletd/src/wallet_server.cpp` (`StartWalletRpcServer`); `node/src/bitcoin_shell/httpserver.cpp` (`InitHTTPServer`, `GetBindAddresses`); `node/src/bitcoin_shell/rpc/request.cpp` (`GenerateAuthCookie`)
**Found by agent:** sub-property-auditor, batch = security-properties.md "walletd local API authentication and authorization" (D) with "Secret key material never leaves the wallet process except as specified" (C)
**Violates security property:** `security-properties.md#walletd-local-api-authentication-and-authorization/the-local-api-channel-connects-only-the-genuine-daemon-and-local-callers/clients-authenticate-the-daemon-they-talk-to` (also `#secret-key-material-never-leaves-the-wallet-process-except-as-specified`)
**In scope of audit?** Yes. The adversary is explicitly allowed to "run as another unprivileged user or process on the same host (binding free loopback ports ...)" and to "induce crashes and power loss at any point".

## Description
The cookie scheme authenticates the client to walletd. Nothing authenticates walletd to the client. Both secret-carrying clients connect to a fixed loopback TCP port and send a Basic-auth operator cookie plus the secret request body to whichever socket answers:

- Tauri shell: `walletd_rpc_blocking` POSTs `http://{endpoint}/` with `basic_auth(user, pass)` and the JSON body. Its only checks are that the endpoint host is literally `127.0.0.1`, `::1` or `localhost`, and that the cookie path ends in `.cookie`. `biometric_unlock` reads the passphrase from the OS keychain and sends it with no user input beyond the biometric prompt.
- CLI: `HttpPost` connects to `127.0.0.1:<port>` and sends the cookie and the prompted passphrase or mnemonic.

Neither client checks that the walletd holding the cookie's datadir is running. Neither checks that the peer is walletd: no server credential, no unix-socket peer credential, no check of the datadir `flock`.

The only thing standing in the way is the cookie file itself. If it is missing, both clients fail before connecting. It is only missing after a clean shutdown, though: `StopWalletRpcServer` deletes `.cookie`, but a crash, `SIGKILL`, OOM kill or power loss leaves the stale file in place. On the next start, walletd binds the port in `InitHTTPServer` before it regenerates the cookie in `StartHTTPRPC`. If another user already holds `127.0.0.1:18645`, the bind fails, `StartWalletRpcServer` returns false, walletd exits with "FATAL: wallet RPC server failed to start", and the stale cookie stays on disk. From then on, the shell and the CLI read the stale cookie and send it, with secrets, to the squatter.

A second variant needs no crash. walletd binds only `127.0.0.1` (`-rpcbind=127.0.0.1`, `-rpcallowip=127.0.0.1` in `StartWalletRpcServer`), so `[::1]:18645` is always free. The shell accepts `localhost` as an endpoint. reqwest/hyper resolve `localhost` and normally try `::1` first, so a process listening on `[::1]:18645` receives the shell's traffic even while the real walletd is running.

## Attack Scenario and Steps
1. The victim runs walletd and the desktop shell. walletd exits uncleanly (power loss, crash or OOM kill), leaving `<datadir>/.cookie` behind.
2. Attacker M, another local account, runs a listener on `127.0.0.1:18645`, for example a login or `@reboot` job that starts after boot. It answers JSON-RPC like walletd, e.g. `getinfo` reports a locked wallet.
3. The victim starts walletd again. The bind fails and walletd exits, which is easy to miss if a service or launcher started it. The victim opens the desktop app.
4. The shell reads the stale cookie and sends every call to M. When the user unlocks (typed passphrase, or `biometric_unlock` with the keychain passphrase), M receives `{"method":"walletunlock","params":{"passphrase":...}}`. If the user restores (`importmnemonic`), or prepares a handoff receiver or a disaster-recovery wallet, M receives the recovery phrase. With the phrase, M can sign for every address of the seed.
5. M can also return its own address from `getnewaddress`/`getaddress`/`createinvoice`, so payers fund M. It can return a mnemonic of its choosing from `createwallet`, which the user writes down and later imports into the real walletd.

`localhost` variant: if `VITE_WALLETD_ENDPOINT=localhost:18645`, M just listens on `[::1]:18645` and steps 1 and 3 are unnecessary.

**Attack Requirements and Assumptions:**
- Unprivileged local account on the same host (in the threat model).
- For the default endpoint: a stale cookie from an unclean walletd exit (crash and power loss are in the threat model), and M must bind the port before walletd restarts.
- The user then interacts through the shell or CLI. Recovering the seed itself needs a restore, handoff-prepare or disaster-recovery flow. Every unlock leaks the passphrase.

## Impact on Users
- The at-rest passphrase (property paragraph: "get the same protection") leaks on every unlock.
- The BIP39 mnemonic leaks during restore and receiver preparation. With it, M can sweep the funds and sign with one-time leaves the wallet is also using, so the leaf-reuse guarantees no longer hold.
- Forged receive addresses and forged "generated" mnemonics divert funds without any secret being disclosed.

## Technical Details / Code Analysis
`wallet/ui/src-tauri/src/main.rs:156-205`: the only peer checks are on the endpoint string and the cookie path:
```rust
if !endpoint_is_loopback(&endpoint) { return Err(...) }
if !cookie_path_ok(&cookie_path) { return Err(...) }
let cookie = fs::read_to_string(&cookie_path)...;
...
let resp = client.post(format!("http://{endpoint}/")).basic_auth(user, Some(pass)).json(&body).send()
```
`main.rs:130-132`: `localhost` is accepted:
```rust
fn endpoint_is_loopback(endpoint: &str) -> bool {
    matches!(endpoint_host(endpoint), "127.0.0.1" | "::1" | "localhost")
}
```
`main.rs:90-101`: `biometric_unlock` sends the keychain passphrase as `walletunlock` params.

`wallet/walletd/src/wallet_cli.cpp:241-259, 370-408`: fixed `127.0.0.1`, cookie from `<datadir>/.cookie`, body with passphrase or mnemonic, and no server check.

`wallet/walletd/src/wallet_server.cpp:112-125, 172-187`: bind is `127.0.0.1` only. `InitHTTPServer()` runs before cookie generation, and only `StopWalletRpcServer` (clean shutdown) removes `.cookie`.

`node/src/bitcoin_shell/httpserver.cpp:1351-1387`: if no endpoint binds, `InitHTTPServer` returns false, so walletd exits without replacing the stale cookie.

## Reproduction
None (no toolchain in this container). To confirm:
1. Start walletd (`--chain=regtest --datadir=D`) and `kill -9` it, then check that `D/.cookie` remains.
2. As a second OS user, run `nc -lk 127.0.0.1 18645` (or a small HTTP echo server).
3. Start walletd again and confirm it exits with "wallet RPC server failed to start".
4. Run `specie-wallet-cli --datadir=D walletunlock` and type a passphrase. The listener prints the `Authorization` header and the JSON body with the passphrase.
5. `localhost` variant: with the real walletd running, listen on `[::1]:18645` as the other user, launch the shell with `VITE_WALLETD_ENDPOINT=localhost:18645`, and observe the traffic.

## Recommendations
- Authenticate the daemon before sending secrets. Options: a unix-domain socket in the 0700 datadir (checked with `SO_PEERCRED`/`getpeereid`); a per-run server proof written next to the cookie that the client verifies (HMAC over a client nonce under a second secret from the cookie file); or a client check that the datadir `flock` is held and that the cookie is newer than the daemon's start.
- Refuse `localhost` and use literal addresses, or make walletd also bind `::1`.
- Make walletd delete a stale `.cookie` and role cookies at startup, before binding, so a failed start never leaves a usable credential behind.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
