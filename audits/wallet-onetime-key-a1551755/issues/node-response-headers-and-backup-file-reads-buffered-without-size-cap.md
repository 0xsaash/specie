# Node response headers and adversary-influenced files are buffered with no size cap, so a node or a backup-folder writer can exhaust walletd's memory

**Severity**: Low
**Impact**: A malicious node can make walletd buffer response headers until memory is exhausted within one call's deadline. A 128 MiB body can also be inflated into a multi-gigabyte JSON tree, and a backup-folder replica of any size is read whole. walletd crashes, or throws `bad_alloc` while holding the wallet mutex. No leaf reuse follows, because every path fails closed or behaves like a crash. The sub-property's "capped before allocation" guarantee does not hold.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/node_rpc_transport.cpp:87-121` (`http_post`: only `evhttp_connection_set_max_body_size` is set); `node/third_party/libevent/http.c:2560` (client `max_headers_size = EV_SIZE_MAX`), `http.c:2068-2074,2147,2183` (header checks against that limit); `wallet/walletd/src/real_chain_client.hpp:68` (`NODE_RESPONSE_MAX_BYTES = 128 MiB`); `wallet/walletd/src/node_rpc_transport.cpp:173` (`resp.read(r.body)`); `wallet/core/src/atomic_file.cpp:117-142` (`read_file_status`, no size cap, no `O_NONBLOCK`); `wallet/walletd/src/wallet_vault_store.cpp:90-102` (`read_own_vault` of the backup-folder replica); `wallet/walletd/src/node_rpc_transport.cpp:37-40,158` (node cookie read)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 183 (Untrusted-input parsing cannot corrupt or disclose process memory / Untrusted input is size-bounded before buffering)
**Violates security property:** `security-properties.md#secret-key-material-never-leaves-the-wallet-process-except-as-specified/untrusted-input-parsing-cannot-corrupt-or-disclose-process-memory/untrusted-input-is-size-bounded-before-buffering`
**In scope of audit?** Yes. The adversary controls every node the wallet talks to, can supply an altered backup, and can create files in shared locations. Memory exhaustion it causes through inputs it controls is named in scope.

## Description
The sub-property requires node responses, local requests and imported files to be "capped in size and nesting before allocation". The local request side holds: `MAX_HEADERS_SIZE` is 8 KiB, `MAX_BODY_SIZE` is 32 MiB, JSON depth is capped at 512, there are at most 16 connections (`DEFAULT_MAX_HTTP_CONNECTIONS`), and TCP backpressure applies to pipelined data. Three inputs are not capped:

1. **Node response headers.** `http_post` creates the client connection with `evhttp_connection_base_new`, which sets `max_headers_size = EV_SIZE_MAX` (`http.c:2560`). walletd only lowers `max_body_size`. libevent compares the header buffer and each header line against `max_headers_size` (`http.c:2068-2074,2147,2183`), so neither check ever fires. A node that streams an unterminated header line, or endless headers, makes the input `evbuffer` grow until the call's deadline (`g_call_timeout_s`, 15 s by default; 45 s for `generateblock`). Over loopback that is many gigabytes.
2. **JSON amplification inside the body cap.** The 128 MiB body is parsed with `UniValue::read`. A body such as `[[],[],[],...]` produces about 44 million `UniValue` nodes of roughly 88 bytes each, plus vector growth. That is several gigabytes from one response, well past any legitimate response.
3. **File inputs from locations outside the private datadir.** `read_file_status` reads the whole file with no size limit, and opens without `O_NONBLOCK` (so a FIFO blocks). The `symlink_status` regular-file check in `read_own_vault` is done by path before `open`. The vault replica in the user-selected backup folder (a cloud-synced folder, or a custom folder that others can write) is read this way on every autosave (`seal_vault_merged` → `read_own_vault`) and at unlock. An adversary who "can supply an altered backup" can make that file arbitrarily large. Where the folder is writable by another local user, that user can also swap it for a FIFO between the `symlink_status` check and `open`, which blocks walletd forever while it holds `g_wallet_mtx`. The node cookie (see `node-cookie-read-follows-symlinks-and-sends-any-wallet-readable-file-to-the-node`) is likewise read with no type or size check.

In each case the failure is a crash, an `std::bad_alloc`, or a hang. `bad_alloc` derives from `std::exception`, and every node-call site I traced catches `std::exception` or `...` and treats it as "unknown", never as a complete or empty answer: `node_status` returns `known=false`, `node_network_synced` returns false, `node_prune_height` returns `UINT64_MAX`, `observe_payment` returns `recorded`, and a failed divergence check leaves `chain_check_pending` set. A crash is equivalent to the crash the adversary can already cause. So I found no leaf-reuse or secret-disclosure consequence. The finding is that the stated bound is missing, which leaves availability, and the absence of a stuck mutex, dependent on the OOM killer.

## Attack Scenario and Steps
1. The adversary controls the node at `--node-endpoint`.
2. For any walletd call (the 10 s sync tick is enough), it answers `HTTP/1.1 200 OK\r\nX: ` and then streams `A` bytes without a newline for 15 s.
3. walletd's libevent client keeps appending to the input buffer and rescans it for a line ending on each read. Memory grows at link speed until the OOM killer ends walletd (or another process on the host) or allocation fails.
4. It repeats this on every restart. Alternatively it returns a 128 MiB `[[],[],...]` body to get a multi-gigabyte allocation inside `UniValue::read`.

**Attack Requirements and Assumptions:**
- Node control (in the threat model). For vector 3, write access to the backup replica, through an altered cloud backup or a shared custom folder.
- No leaf safety impact found. The node can already deny service by not answering. Crashing the daemon, and possibly co-located processes, through the OOM killer is a stronger form of that.

## Impact on Users
Denial of service of the wallet daemon, and possibly of other processes on the host via the OOM killer. A hang inside `read_file_status` while holding the wallet mutex prevents `walletlock` from taking effect, so an unlocked wallet cannot be locked until the process is killed.

## Technical Details / Code Analysis
`wallet/walletd/src/node_rpc_transport.cpp:87-93`:
```cpp
Resp http_post(const std::string& host, int port, const std::string& auth_b64, const std::string& body, int timeout_s) {
  Resp r;
  event_base* base = event_base_new();
  LoopCtl ctl{base, &r};
  evhttp_connection* conn = evhttp_connection_base_new(base, nullptr, host.c_str(), static_cast<uint16_t>(port));
  evhttp_connection_set_timeout(conn, timeout_s);
  evhttp_connection_set_max_body_size(conn, NODE_RESPONSE_MAX_BYTES);
```
`node/third_party/libevent/http.c:2560-2561`:
```c
	evcon->max_headers_size = EV_SIZE_MAX;
	evcon->max_body_size = EV_SIZE_MAX;
```
`wallet/core/src/atomic_file.cpp:120-136`:
```cpp
  int fd = ::open(path.c_str(), O_RDONLY | O_NOFOLLOW);
  ...
  for (;;) {
    ssize_t n = ::read(fd, buf, sizeof(buf));
    ...
    out.insert(out.end(), buf, buf + n);
  }
```
`wallet/walletd/src/wallet_vault_store.cpp:90-98` checks `symlink_status(own).type()` and then calls `read_file_status(own)` by path.

Truncation is handled correctly. A body cut short against `Content-Length` fails with `cb(NULL)`, giving `code = -1` and a throw (`http.c:803-806`, `node_rpc_transport.cpp:59-73`). A close-delimited body cut short fails JSON parsing. Vault replicas are AEAD-authenticated, so a truncated replica fails to open. This part of the sub-property holds.

## Reproduction
None (static review only). To confirm vector 1: point walletd's `--node-endpoint` at `python3 -c` running a socket server that sends `HTTP/1.1 200 OK\r\nX: ` followed by an endless stream of `A`, and watch walletd's RSS (`/proc/<pid>/status`). Vector 2: serve `{"result":[` + `[],`*44M + `[]]}` with a correct `Content-Length`. Vector 3: `truncate -s 64G <backup folder>/<replica>` and call `vaultstatus`/send to trigger autosave.

## Recommendations
- Call `evhttp_connection_set_max_headers_size(conn, 64 * 1024)` in `http_post` (and in the CLI client).
- Lower `NODE_RESPONSE_MAX_BYTES` per method to what the largest legitimate response needs, and/or count JSON nodes in a bounded reader.
- Give `read_file_status` a per-file-type size limit, open with `O_NONBLOCK`, and check `S_ISREG` with `fstat` on the descriptor instead of `symlink_status` by path.

## Validation Information
[This section is to be filled in only by the issue-validator agent]
