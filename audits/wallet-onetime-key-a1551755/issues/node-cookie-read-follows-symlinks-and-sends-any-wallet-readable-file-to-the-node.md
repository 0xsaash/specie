# walletd reads the node cookie through any symlink, so a node that owns its cookie directory can make walletd send walletd's operator cookie or passphrase file to the node

**Severity**: Medium
**Impact**: In a deployment where the node runs under its own OS account, a compromised node points its `.cookie` at walletd's operator cookie or `--passphrase-file`. Within one sync tick (10 s) walletd sends that file's contents to the node in the `Authorization` header. The node account can then use the operator cookie on walletd's loopback port to sign payments to itself, or open the sealed seed it also pulled.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/node_rpc_transport.cpp:37-40` (`read_file`), `wallet/walletd/src/node_rpc_transport.cpp:147-183` (`RealChainClient::rpc_call`, cookie read at line 158, sent at line 162), `wallet/walletd/src/node_rpc_transport.cpp:87-121` (`http_post`, `Authorization` header), `wallet/walletd/src/main.cpp:168-169` (`--node-cookie`), `wallet/walletd/src/wallet_rpc_context.cpp:84-120` (`wallet_sync_tick`, which runs while locked)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 186 (walletd local API authentication and authorization / Operator cookie authentication cannot be bypassed / Credential files cannot be pre-created or substituted)
**Violates security property:** `security-properties.md#walletd-local-api-authentication-and-authorization/operator-cookie-authentication-cannot-be-bypassed/credential-files-cannot-be-pre-created-or-substituted` ("clients read credentials only from the intended file"); through it `#secret-key-material-never-leaves-the-wallet-process-except-as-specified` and `#walletd-local-api-authentication-and-authorization`
**In scope of audit?** Yes. The adversary "controls ... every node the wallet talks to" and can "run as another unprivileged user or process on the same host". The node ships `-rpccookieperms=group|all` (`node/src/bitcoin_shell/httprpc.cpp:258-266`) so that another account can read its cookie. That is the separate-account deployment this attack needs.

## Description
walletd is a client of the node's cookie-authenticated RPC. On **every** node call, `RealChainClient::rpc_call` re-reads the file named by `--node-cookie`, base64-encodes the **entire contents** and sends them as `Authorization: Basic <...>` to the node endpoint:

- `read_file` is `std::ifstream` + `istreambuf_iterator`. It follows symlinks at every component. It does not check file type, owner, size or format. Only "non-empty" is checked.
- The format the node writes (`__cookie__:<64 hex>`) is never checked, so any file is accepted as a credential.
- The node's cookie normally lives in the **node's** data directory. When the node runs as a separate account, which the node's `-rpccookieperms=group` option exists to support, the node account owns that directory and can swap `.cookie` for a symlink to any path.
- walletd runs as the wallet user, so it can read the wallet user's own private files. The paths of the interesting ones are visible to every local user in walletd's argv (`--datadir=...`, `--passphrase-file=...`, via `ps` / `/proc/<pid>/cmdline`).
- `wallet_sync_tick` calls the node every `SYNC_TICK_INTERVAL_MS = 10000` ms whether the wallet is locked or not. The node therefore gets a fresh read of whatever its symlink points at every 10 s, and it can change the target between calls to collect several files.

So the node, which this audit's adversary controls, can read any file the wallet user can read.

## Attack Scenario and Steps
1. Deployment: `specied` runs as account `specie` with datadir `/var/lib/specie` and `-rpccookieperms=group`. The wallet user is in group `specie` and runs `specie-walletd --chain=main --datadir=/home/alice/.specie-walletd --node-cookie=/var/lib/specie/.cookie [--passphrase-file=/home/alice/.walletpass]`.
2. The adversary controls the node process (and so the `specie` account). It reads walletd's argv with `ps` to learn the datadir and passphrase-file paths.
3. It runs `ln -sf /home/alice/.specie-walletd/.cookie /var/lib/specie/.cookie`.
4. Within 10 s, walletd's sync tick calls `rpc_call("getblockcount")`. That reads `/home/alice/.specie-walletd/.cookie` (walletd's **operator** cookie, `__cookie__:<hex>`) and sends it base64-encoded to the node, which logs the header.
5. The adversary connects to `127.0.0.1:18645` (walletd's loopback port, reachable by every local account) with that operator cookie. While the wallet is unlocked (immediately for a headless `--passphrase-file` daemon, otherwise as soon as the user unlocks), it calls `send <attacker address> <balance>`. The operator `send` takes no passphrase (`wallet_rpc_payment.cpp:188-210`), so it is signed and broadcast. Funds are stolen.
6. Alternative: re-point the symlink at `/home/alice/.walletpass`, then at `/home/alice/.specie-walletd/seed.enc`. This gets the cleartext at-rest passphrase and the sealed seed. `seed.enc` is opened offline, which gives the BIP39 seed and every key. Without a passphrase file, `seed.enc` alone still allows an offline guessing attack, because the daemon accepts any non-empty passphrase (`vet_new_passphrase`).

**Attack Requirements and Assumptions:**
- The node runs under a different local account from walletd, and walletd's `--node-cookie` path is in a directory that account can write (its own datadir). This is the standard way to share a cookie across accounts, and the node supports it with `-rpccookieperms`. The documented single-account setup (`docs/agent-operations.md`, `--node-cookie=$HOME/.specie/testnet/.cookie`) is not affected, because there the "node" and the wallet are the same principal.
- The adversary controls that node account, which matches "controls every node the wallet talks to", or any local account that can write the cookie's directory.
- Theft through the operator cookie also needs the wallet to be unlocked at some point while the daemon runs.

## Impact on Users
Full loss of funds held by the wallet (step 5) and disclosure of the at-rest passphrase and the sealed seed (step 6), all from a node compromise. The wallet's design assumes a compromised node can only lie about chain data. Here it gets operator authority and key material instead.

## Technical Details / Code Analysis
`wallet/walletd/src/node_rpc_transport.cpp:37-40`:
```cpp
std::string read_file(const std::string& p) {
  std::ifstream f(p, std::ios::binary);
  return std::string((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}
```
`wallet/walletd/src/node_rpc_transport.cpp:156-162`:
```cpp
  if (node_io_stop_requested())
    throw fail("node I/O aborted (walletlock or shutdown requested) before " + method);
  const std::string cookie = read_file(cookie_path_);
  if (cookie.empty())
    throw fail("cookie not found at " + cookie_path_);
  const std::string body = R"({"jsonrpc":"2.0","id":1,"method":")" + method + R"(","params":)" + params_json + "}";
  const Resp r = http_post(host_, port_, base64(cookie), body, timeout_s);
```
`http_post` (`node_rpc_transport.cpp:109`) adds `evhttp_add_header(oh, "Authorization", ("Basic " + auth_b64).c_str())`. libevent rejects only CR/LF in header values (`http.c:1989-1999`), and base64 output contains neither, so any file content passes through.

`wallet/walletd/src/wallet_rpc_context.cpp:84-96`: `wallet_sync_tick` checks only `w.chain && w.tracker` and calls `sync_logged`, which makes node calls whether or not the wallet is locked. `main.cpp:491-496` runs the tick in a loop.

Compare the sibling reader for the other boot-time file input, `read_passphrase_file` (`wallet_boot_secrets.cpp:32-56`). It opens with `O_NOFOLLOW`, then checks `S_ISREG`, `st_uid == geteuid()` and no group or other bits on the fd. The node-cookie reader has none of these checks. The CLI's `ReadCookie` (`wallet_cli.cpp:261-271`) and the Tauri shell (`main.rs:168`) have the same shape, but there the operator picks the path inside their own datadir.

Secondary effect (bounded-input sub-property): because the read has no type or size check, the same node account can point `.cookie` at a FIFO, so `ifstream` blocks forever inside `rpc_call`. That happens while `g_wallet_mtx` is held by an RPC handler or the sync tick, and `walletlock` then cannot take the mutex. A symlink to a very large file has a similar effect.

## Reproduction
None (static review only; no build tools in this container). To confirm: start `specied` as user A with `-rpccookieperms=group` and walletd as user B (in A's group) with `--node-cookie=<A's datadir>/.cookie`. As A, replace `.cookie` with a symlink to `<B's walletd datadir>/.cookie` and capture the next request with `specied -debug=http` or `tcpdump -i lo -A port 29591`. The `Authorization` header decodes to `__cookie__:<walletd operator password>`. Then `curl --user __cookie__:<hex> --data-binary '{"method":"getbalance"}' http://127.0.0.1:18645/` succeeds as operator.

## Recommendations
- Open the node cookie with `O_NOFOLLOW|O_NONBLOCK`, `fstat` the fd, require a regular file of bounded size (for example ≤ 256 bytes), and require the exact `user:hex` format of a node cookie before using it.
- Better, read the node cookie once at startup, after these checks, and do not re-read the path on every call. Re-read only after an explicit 401, applying the same checks.
- Consider refusing a cookie path whose directory is writable by anyone other than root or the wallet user, unless an explicit flag is given, and document that cross-account node setups must place the cookie where the node cannot redirect it.

## Validation Information
[This section is to be filled in only by the issue-validator agent]
