# Sub-property Audit Run: daemon argv/env secrets, untrusted-input size bounds, credential-file substitution, observer read-only

**Batch**: `security-properties.md` lines 178, 183, 186, 188 (four leaves, each argued on its own terms)

**Items audited**:
- A (Daemon setup inputs carry no secrets in process-visible channels): argument closes on every value-bearing network. `--seed-hex`/`--passphrase` are refused when `net != Regtest` (`main.cpp:224-230`). walletd reads no secret from the environment. Setup secrets arrive only over cookie-authenticated RPC (`createwallet`, `importmnemonic`, `walletunlock`, transfer/receiver re-auth). `--passphrase-file` is opened `O_NOFOLLOW`, and the fd is checked for regular file, owner == euid and mode `0600`-or-less. Regtest (the default chain) still accepts argv secrets: recorded as an ambiguity, not filed.
- B (Untrusted input is size-bounded before buffering): gap filed as `node-response-headers-and-backup-file-reads-buffered-without-size-cap` (Low). Local requests are capped: 8 KiB headers, 32 MiB body, depth 512, 16 connections. Node response headers are uncapped (libevent client default `EV_SIZE_MAX`). JSON within the 128 MiB body cap can inflate to several GB. Backup-replica and node-cookie file reads have no size or type cap. Truncation is handled correctly: a short response always fails as unknown.
- C (Credential files cannot be pre-created or substituted): two gaps filed. `node-cookie-read-follows-symlinks-and-sends-any-wallet-readable-file-to-the-node` (Medium): walletd, as a client, reads the node cookie through any symlink and sends the whole file to the node. `operator-cookie-temp-file-follows-planted-symlink-in-precreatable-datadir` (Low): the operator cookie is written through a non-exclusive, symlink-following `.cookie.tmp`. Role cookies (`atomic_write`, `O_EXCL|O_NOFOLLOW`, 0600) hold.
- D (Observer credential is strictly read-only): argument closes. The five allow-listed methods can neither sign, unlock, allocate, import nor export. The only persistent effects are those of `sync_logged` (via `getbalance`/`gethistory`), and the daemon's own 10 s `wallet_sync_tick` already performs exactly those. `getpaymentstatus` works on a tracker snapshot. `listpending` returns txids and sizes only.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Argv secrets are refused on every value-bearing network`. Holds (`main.cpp:224-230`, evaluated after the full parse, so flag order does not matter).
- Inside A: `No wallet component reads secrets from the environment`. Holds. walletd `getenv` covers only `HOME` (cloud-dir detection, `~` expansion) and the two test switches. The installation dir comes from `getpwuid(geteuid())`, not `$HOME`.
- Inside A: `Setup and restore flows take secrets only over the authenticated channel`. Holds. Every `passphrase`/`mnemonic` `RPCArg` is on an operator-only method. The recovery console reads only confirmations from `/dev/tty`.
- Inside A: `Boot passphrase file is owner-private and read TOCTOU-free`. Holds (fd-based `fstat`).
- Inside B: `Local API requests are bounded per request and in aggregate`. Holds (≤ 16 × (8 KiB + 32 MiB) pre-auth).
- Inside B: `Node response headers are bounded`. **Gap** (filed).
- Inside B: `Node response JSON expansion is bounded`. **Gap** (filed, same issue).
- Inside B: `Files read from outside the private datadir are bounded and type-checked on the fd`. **Gap** (filed, same issue).
- Inside B: `Truncated or failed inputs are classified unknown, never complete`. Holds. libevent calls `cb(NULL)` on early EOF with Content-Length, giving `code=-1` and a throw. A close-delimited truncation fails JSON parsing. Every `catch(...)` around node calls returns the fail-closed value. AEAD rejects a truncated replica.
- Inside C: `Cookie files walletd writes are created exclusively`. Holds for role cookies. **Gap** for the operator cookie (filed).
- Inside C: `Cookie paths cannot be pre-created by other users`. Depends on datadir ownership, which is not checked (existing `walletd-accepts-datadir-owned-by-another-user`).
- Inside C: `Clients read only the intended credential file and only its credential`. **Gap** for walletd-as-node-client (filed, Medium). The CLI and shell read operator-chosen paths. A substituted cookie there leads only to a 401, because the secrets go to the same port either way (port squatting is an existing issue).
- Inside D: `Observer-triggered side effects are a subset of the autonomous sync tick's effects`. Holds.
- Inside D: `Observer polling neither resets the idle-lock timer nor holds off locking`. The timer holds (`require_unlocked` does not call `note_wallet_activity`). Locking can be held off: existing `idle-lock-tick-starved-by-concurrent-rpc-holding-wallet-mutex`.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (first part), SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`, the property paragraph and the sub-tree at lines 150-232. `missing.md`.
- Prior runs: `2026-12-20-walletd-input-parsing-auth-roles-lock.md`, whose out-of-batch notes for B and D I used as leads and re-derived from code. I also grepped `secret-entry-keys-wipe-mnemonic-export.md` and `secret-egress-rpc-exports-frontend-cli.md` for the argv/env arguments at the parent level.
- Existing issues read: `walletd-accepts-datadir-owned-by-another-user`, `predictable-atomic-write-temporaries-and-nonexclusive-scratch-dir`, `clients-send-operator-cookie-and-secrets-to-loopback-port-squatter` (headers and scope only).
- Code: `walletd/src/{main,wallet_boot_secrets,seed_boot_policy.hpp,installation_directory,node_rpc_transport,real_chain_client (status/prune/broadcast),wallet_server,wallet_rpc_context,wallet_rpc_balances,wallet_rpc_history,wallet_payments (observe_payment, outbound_payment_statuses),wallet_replay (load_pending_wires),wallet_request,wallet_scan (sync_logged),wallet_vault_store (read_own_vault, select/autosave),wallet_rpc_vault (vaultsetlocation),handoff_stage (read_stage),wallet_restore (check_record),wallet_cli (ReadCookie, HomeDatadir)}.cpp`; `core/src/atomic_file.cpp`; `node/src/bitcoin_shell/{rpc/request.cpp (GenerateAuthCookie), httprpc.cpp (cookie error path), httpserver.{h,cpp} (limits, connection cap, backpressure)}`; `node/third_party/libevent/http.c` (limits, EOF handling, `evhttp_connection_fail_`, header validation); `wallet/ui/src-tauri/src/main.rs` (cookie read, path check).
- I did not pull separate code-locations, spec-statements or failure-modes slices beyond what the prior run log summarised. The failure-mode cross-check below uses the patterns named in the dispatch and the prior run (memory-unsafe parsing, unbounded buffering, credential pre-creation and substitution, lesser-credential reach).

**Argument summary**:

*A: daemon setup inputs.* Claim (strongest reading): no walletd startup or setup path takes a seed, mnemonic or passphrase from argv or the environment. Allowed channels: sealed `seed.enc`, the owner-private `--passphrase-file`, and cookie-authenticated RPC.
1. Argv: the full option table is `main.cpp:106-221`. Only `--seed-hex=` and `--passphrase=` carry secrets. `--passphrase-file=` carries a path, and `--node-cookie=` carries a path to a non-wallet credential. After the loop, `if (net != Regtest && (seed_from_cli || passphrase_from_cli))` wipes both buffers and exits (`:224-230`). `ParseNet` has only three outcomes, so testnet and mainnet always reach the refusal. The refusal cannot stop the user from typing the secret (it is in `/proc/<pid>/cmdline` until exit), but the daemon never acts on it.
2. Environment: walletd `getenv` calls are `HOME` (`wallet_rpc_vault.cpp:30,274`) and the two test switches (`main.cpp:294-301`, `at_rest.cpp:29`, `xmss_tree.cpp`). None is a secret.
3. Setup flows: `--await-setup` boots with no wallet and waits for `createwallet`/`importmnemonic`. Their `passphrase`/`mnemonic` `RPCArg`s (`wallet_rpc_setup.cpp:121,215-216,302`, `wallet_rpc_session.cpp:50`, `wallet_rpc_transfer.cpp:43,86`, `wallet_rpc_vault.cpp:257`) are on no role allow-list (`wallet_server.cpp:49,143`). The recovery console uses `/dev/tty` only for FIRST/REPEAT confirmations.
4. `--passphrase-file`: `read_passphrase_file` (`wallet_boot_secrets.cpp:32-56`) checks are anchored to the process's own euid on the opened fd. An empty result is fatal.
Failure-mode cross-check: "secret on argv/env" does not fire off regtest. "Secret in a cleartext file" is the documented `--passphrase-file` (see Ambiguities). Holds.

*B: size bounds.* Claim: every adversary-influenced input is capped in size and nesting before allocation, and an over-limit or truncated input fails as unknown.
1. Local requests: `LineReader(MAX_HEADERS_SIZE=8192)`, cumulative headers ≤ 8 KiB, body ≤ `MAX_BODY_SIZE=32 MiB` with overflow-safe chunk arithmetic (`httpserver.cpp:455-456,521`), connections ≤ `DEFAULT_MAX_HTTP_CONNECTIONS=16` (`httpserver.cpp:994,1012`, `httpserver.h:47`, not overridden by walletd). The recv buffer is not refilled while a parsed request is pending (`httpserver.cpp:1018-1048`), and JSON depth is ≤ 512. Bounded.
2. Node responses: body ≤ 128 MiB (`evhttp_connection_set_max_body_size`). **Headers are unbounded** (`http.c:2560`). **JSON expansion is unbounded within the body cap.** Gap.
3. Imported packages: vault and handoff imports arrive as RPC hex (≤ 32 MiB). Handoff stage and markers live in the private datadir. **The backup-folder replica** (`read_own_vault`) and **the node cookie** are read with no cap and with path-based type checks. Gap.
4. Truncation: libevent `evhttp_error_cb` treats EOF in `READING_BODY` as completion only when there is no Content-Length and no chunking (`http.c:1508-1514`). Otherwise `evhttp_connection_fail_` calls `cb(NULL)` (`http.c:803-806`), so `on_resp` sets `code=-1` and `rpc_call` throws. A close-delimited truncation leaves invalid JSON, so `resp.read` fails and throws. Callers: `node_status` returns `known=false`, `node_network_synced` returns false, `node_prune_height` returns `UINT64_MAX`, `current_tip` returns -1, `observe_payment` returns "recorded", and the divergence check leaves `chain_check_pending` set, which blocks `advanced`. `broadcast` throws (the leaf is already bound, so a retry is bind-once-safe). Holds.
5. "Inside a reservation": `bad_alloc` is a `std::exception` and takes the same unwind as any other node failure, and an OOM kill is a crash, which is already in the threat model. No leaf consequence found. Filed at Low for the missing bound.

*C: credential files.*
1. Role cookies: `issue_role_cookie` → `atomic_write` (`unlink(tmp)`, then `open(O_CREAT|O_EXCL|O_NOFOLLOW, 0600)`, fsync, rename). Under a default ACL the 0600 mode clears the mask, so they are unreadable even in a hostile directory. Disabled roles have stale files unlinked (`wallet_server.cpp:130-133`). Holds, except for DoS through a planted name (existing Info issue).
2. Operator cookie: `GenerateAuthCookie` uses `ofstream` (`O_CREAT|O_TRUNC`, follows symlinks), then `rename`, then `fs::permissions` (follows symlinks). It is safe only while the datadir is private, and walletd neither enforces nor checks that (`main.cpp:90,275-280`). **Gap**, filed (Low). This differs from the existing datadir issue in consequence and in fix.
3. Clients: the CLI reads `--rpccookiefile` or `$HOME/.specie-walletd/.cookie`. The shell reads an env-specified path ending in `.cookie`. Both are operator-chosen. A substituted cookie only produces 401 against the genuine daemon. walletd-as-client of the node: `read_file(cookie_path_)` on every call, following symlinks, with no type, size or format check, and the entire content goes into the `Authorization` header sent to the node. **Gap**, filed (Medium). A node account that owns its cookie directory (the cross-account deployment `-rpccookieperms=group` exists for) exfiltrates walletd's operator cookie, `--passphrase-file` or `seed.enc`.

*D: observer read-only.* `observer_methods = "getinfo,getbalance,gethistory,getpaymentstatus,listpending"` is enforced per singleton and per batch element (prior run, re-checked: one transport, salted-HMAC identity).
- `getinfo`: reads context, `get_block_count`, `node_status`. No writes.
- `getbalance`/`gethistory`: `require_unlocked` (no activity note), `sync_logged`, then reads. `sync_logged` writes tracker state, `pending_spends` pruning, recovery-pending marking, conflict reconciliation, expired-freeze release, `adopt_bindings({}, observed)` (raises floors only) and `checkpoint_highwater`/`persist_origin_fresh`. `wallet_sync_tick` runs the same function every 10 s (`wallet_rpc_context.cpp:84-96`), so the observer only changes timing. It never reaches `sweep_ready_twins` (tick-only, and it signs).
- `getpaymentstatus`: `payment_id_hash` (≤ 128 bytes), `find_request`, `observe_payment(const WalletContext&)` on a copied tracker ("must not release inputs or persist any signing state").
- `listpending`: `load_pending_wires`, returning txid and `wire_bytes` only.
No path signs, unlocks, allocates a leaf, imports, exports or changes custody. Holds.

**Issues filed**:
- `issues/plausible/node-cookie-read-follows-symlinks-and-sends-any-wallet-readable-file-to-the-node.md` (Medium)
- `issues/plausible/operator-cookie-temp-file-follows-planted-symlink-in-precreatable-datadir.md` (Low)
- `issues/plausible/node-response-headers-and-backup-file-reads-buffered-without-size-cap.md` (Low)

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- The CLI (`wallet_cli.cpp:244`) and Tauri shell (`reqwest` `resp.json()`) read walletd responses without a size cap. This only matters against a port squatter, which is an existing issue, and affects only the client process.
- A local user can hold all 16 walletd connections (slowloris) and deny the local API. Availability only.
- walletd's default datadir (`./specie-walletd-data`) differs from the CLI's (`~/.specie-walletd`). This is usability; the security consequence is covered by the existing datadir issue.

**Items to add to enumeration lists**:
- **To `security-properties.md`**: under "Credential files cannot be pre-created or substituted": `Outbound credentials walletd reads (node cookie) are taken only from a regular, size-bounded file of the expected format that the node cannot redirect, and are never re-read through a path another account controls.`
- **To `failure-modes.md`**: `A client credential file read follows symlinks and sends the whole file as the credential, so whoever controls the credential's directory (e.g. a node under a separate account) exfiltrates arbitrary files the wallet user can read.` Also: `An HTTP client caps the response body but not headers, or caps bytes but not parsed-JSON node count.`
- **To `code-locations.md`**: `wallet/walletd/src/node_rpc_transport.cpp` `read_file()` / `rpc_call()` (node cookie read and Authorization header); `node/src/bitcoin_shell/rpc/request.cpp` `GenerateAuthCookie()` (walletd operator cookie creation); `wallet/walletd/src/wallet_server.cpp` `issue_role_cookie()`; `wallet/core/src/atomic_file.cpp` `read_file_status()` (unbounded read used for backup-folder replica).
- **To `spec-statements.md`**: none.

**Missing from targets**: none new. libsodium and upstream Bitcoin Core were already recorded. Confirming the Linux `fs.protected_symlinks` exception for directory-owner symlinks needs kernel docs (`Documentation/admin-guide/sysctl/fs.rst`), but that behaviour is well known and does not block the issues.

**Ambiguities / uncertainties**:
- A on regtest: walletd accepts `--seed-hex`/`--passphrase` on regtest, which is also the **default** chain. Read literally ("never through command-line arguments"), that violates A. I read it as "value-bearing networks", following the earlier parent run's choice. If the user wants the literal reading, an Info issue is warranted: the installation record is per-OS-account and network-independent, so a real seed used once on regtest is exposed in `ps` for the daemon's lifetime.
- A and `--passphrase-file`: this is a cleartext at-rest passphrase on disk, chosen by the operator. It is not a process-visible channel, so I did not file it. Note that the node-cookie issue makes it exfiltrable.
- Severity of the node-cookie issue depends on whether cross-account node deployments are expected. The node's `-rpccookieperms` suggests they are. With the documented same-account setup it is not reachable.
