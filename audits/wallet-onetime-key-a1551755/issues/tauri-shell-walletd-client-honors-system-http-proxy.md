# Desktop shell's walletd HTTP client uses the system/environment HTTP proxy, so the operator cookie, passphrase and mnemonic can be sent in cleartext to a proxy host

**Severity**: Low
**Impact**: The shell's walletd client keeps reqwest's default system-proxy support. On a host with an HTTP proxy set (`HTTP_PROXY`/`ALL_PROXY`, or the macOS/Windows system proxy) and no loopback exemption, every walletd call goes in plaintext HTTP to the proxy instead of to `127.0.0.1`. That includes the Basic-auth operator cookie, the at-rest passphrase on every unlock (also the keychain-released passphrase in `biometric_unlock`) and the recovery phrase on `createwallet`/`importmnemonic`/`exportmnemonic`. The proxy and anyone on the network path to it can read them.
**Validation Status**: Plausible
**Location**: `wallet/ui/src-tauri/src/main.rs:156-205` (`walletd_rpc_blocking`, specifically `reqwest::blocking::Client::new()` at line 176), `:89-101` (`biometric_unlock`), `:207-236` (`main`); `wallet/ui/src-tauri/Cargo.toml` (`reqwest = { version = "0.12", features = ["blocking", "json"] }`); `wallet/ui/src-tauri/Cargo.lock` (`reqwest` 0.12.28, `hyper-util` 0.1.22 with `system-configuration` and `windows-registry` dependencies)
**Found by agent:** sub-property-auditor, batch = `security-properties.md` "Secret key material never leaves the wallet process except as specified" children (A–D: RPC responses/errors, exported artifacts, front-end/proxy logging, CLI and desktop shell secret handling)
**Violates security property:** `security-properties.md#walletd-local-api-authentication-and-authorization/the-local-api-channel-connects-only-the-genuine-daemon-and-local-callers/local-api-traffic-stays-local` (also `#secret-key-material-never-leaves-the-wallet-process-except-as-specified/nothing-the-wallet-emits-carries-cleartext-secrets` and `#.../secrets-enter-the-wallet-only-through-prompts-sealed-files-or-the-authenticated-channel/cli-and-desktop-shell-secret-handling`)
**In scope of audit?** Yes. The adversary controls the network, and the property paragraph requires that the passphrase and mnemonic never leave the process except as specified. The specified path is the cookie-authenticated loopback channel to walletd. This finding is about the client's transport, not about walletd.

## Description
The shell checks the endpoint string carefully. `endpoint_is_loopback` accepts only `127.0.0.1`, `::1` or `localhost` (`main.rs:117-132`), and `main` exits on anything else. The aim is that the cookie and secret bodies only ever reach a loopback socket (header comment, lines 1-7; `main.rs:162-164`).

The HTTP client is built with defaults:

```rust
// wallet/ui/src-tauri/src/main.rs:174-185
    eprintln!("[walletd_rpc] -> {method} @ {endpoint}");
    let body = serde_json::json!({ "jsonrpc": "2.0", "id": 1, "method": method, "params": params });
    let client = reqwest::blocking::Client::new();
    let resp = client
        .post(format!("http://{endpoint}/"))
        .basic_auth(user, Some(pass))
        .json(&body)
        .send()
```

`reqwest::blocking::Client::new()` is `ClientBuilder::new().build()`. reqwest documents that system proxies are on by default: `HTTP_PROXY`/`http_proxy`, `ALL_PROXY`, and, where the platform features are compiled in, the macOS SystemConfiguration and Windows registry proxy settings. `NO_PROXY` gives the only exemption. Only `ClientBuilder::no_proxy()` turns all of this off. The lockfile shows the system-proxy machinery is compiled in. reqwest 0.12.28 depends on `hyper-util` 0.1.22, and that entry pulls `system-configuration` (macOS) and `windows-registry` (Windows), the dependencies of hyper-util's proxy matcher.

So the loopback check applies to the *URL*, not to the socket the bytes go to. If a proxy applies to `http://127.0.0.1:18645/`, reqwest opens a TCP connection to the proxy host and sends an absolute-form request:

```
POST http://127.0.0.1:18645/ HTTP/1.1
Authorization: Basic <base64(__cookie__:<hex>)>
content-type: application/json

{"jsonrpc":"2.0","id":1,"method":"walletunlock","params":{"passphrase":"..."}}
```

The body is plaintext, because the walletd URL is `http://`. Secret-bearing calls that go through this function:
- `walletunlock {passphrase}`, from the Unlock screen and from `biometric_unlock` (`main.rs:94-97`), which takes the passphrase from the keychain with no typing;
- `createwallet {passphrase}`, whose response contains the new mnemonic;
- `importmnemonic {mnemonic, passphrase}`;
- `exportmnemonic {passphrase}`, whose response contains the mnemonic;
- `retirehandoff`/`activatehandoff {passphrase}` and `vaultsetlocation {passphrase}`;
- every call, which carries the operator cookie (full operator authority while walletd keeps that cookie).

Nothing else in the client path stops this. walletd binds `127.0.0.1` only. That is irrelevant here, because the proxy is the one that connects to walletd if it can, and a remote proxy cannot. Either way the secrets have already been sent to the proxy.

The other clients do not have this problem. `specie-wallet-cli` uses libevent `evhttp_connection_base_new(base, nullptr, "127.0.0.1", port)` directly (`wallet/walletd/src/wallet_cli.cpp` `HttpPost`), and the Vite dev proxy (node `http-proxy`) does not read proxy environment variables.

**Uncertainty.** I could not read the reqwest 0.12.28 / hyper-util 0.1.22 sources (not in `targets/`; see Missing from targets). From the documented behaviour, there is no automatic bypass for loopback destinations when `NO_PROXY` is unset. If the pinned hyper-util matcher does special-case `127.0.0.1`/`::1`/`localhost`, this issue is invalid for the environment-variable path. That would still leave the macOS/Windows system-proxy readers to check separately.

## Attack Scenario and Steps
1. The user's machine has an HTTP proxy configured. This is common on managed or corporate machines: `http_proxy=http://proxy.corp:3128` exported in a shell profile, or the macOS "Web Proxy (HTTP)" / Windows "Use a proxy server" system setting. `NO_PROXY` either does not exist or does not list `127.0.0.1`. For example, Windows' "Bypass proxy server for local addresses" maps to `<local>`, which means dot-less hostnames, not `127.0.0.1`.
2. The user launches the Specie desktop wallet. With the environment-variable form, this means launching from a terminal or a launcher that inherits the profile. With the system-setting form, any launch works.
3. The user unlocks. Either they type the passphrase, or `biometric_unlock` releases it from the keychain. The shell sends the request to the proxy. Its body contains the passphrase and its header contains the cookie.
4. The proxy operator, or a network adversary between the host and the proxy, now has the at-rest passphrase and the operator cookie. If the user ever restores, creates or reveals the recovery phrase, the mnemonic crosses the same path. With the mnemonic, the attacker can sign for every address of the seed.

A local variant: the proxy is loopback, but it is run by someone else, such as a shared `squid`/`tinyproxy` on a multi-user host or a debugging proxy left configured. That proxy's owner, a different OS user, receives the same plaintext.

**Attack Requirements and Assumptions:**
- An HTTP proxy is configured for the shell process, with no loopback exemption.
- The attacker controls or observes the proxy or the path to it. The threat model gives the adversary control of the network.
- No walletd compromise or local code execution in the victim's account is needed.
- Not realistic on hosts with no proxy configured, which is the default consumer setup.

## Impact on Users
On affected hosts, the at-rest passphrase, the recovery phrase and the operator credential leave the machine in cleartext without the user knowing. The UI keeps working normally if the proxy can reach the endpoint (a loopback proxy) or fails with a transport error (a remote proxy). In the second case the secret has still been sent, and the user may retry several times. The recovery phrase gives full and permanent control of the wallet's funds.

## Technical Details / Code Analysis
- `wallet/ui/src-tauri/src/main.rs:117-132`: `endpoint_host` / `endpoint_is_loopback` validate the host *string* of the URL only.
- `wallet/ui/src-tauri/src/main.rs:156-205`: `walletd_rpc_blocking` creates `reqwest::blocking::Client::new()` per call, with no `.no_proxy()` and no `.proxy(...)` override, then `post("http://{endpoint}/").basic_auth(user, Some(pass)).json(&body)`.
- `wallet/ui/src-tauri/src/main.rs:89-101`: `biometric_unlock` calls the same function with `{"passphrase": pw}`.
- `wallet/ui/src-tauri/Cargo.toml`: `reqwest` 0.12 with default features plus `blocking` and `json`. The defaults keep system-proxy support.
- `wallet/ui/src-tauri/Cargo.lock` lines 1393-1415 and 2662-2700: `hyper-util` 0.1.22 depends on `system-configuration` and `windows-registry`, which reqwest's system-proxy discovery uses.
- For contrast, `wallet/walletd/src/wallet_cli.cpp` `HttpPost` connects straight to `127.0.0.1:<port>` through libevent, which has no proxy support.

## Reproduction
None yet. No Rust toolchain is available in this container. To confirm:
1. Build the shell. Start `nc -l 127.0.0.1 8888 | tee captured.txt`.
2. Launch the shell with `HTTP_PROXY=http://127.0.0.1:8888 VITE_WALLETD_COOKIE=<datadir>/.cookie` and walletd running on 18645.
3. Unlock in the UI. If the bug exists, `captured.txt` contains `POST http://127.0.0.1:18645/`, an `Authorization: Basic ...` header and the `walletunlock` body with the passphrase.
4. Repeat with `NO_PROXY=127.0.0.1,localhost,::1` set. The request should then go to walletd directly, which confirms the env-var path is the cause.
5. On macOS, set a Web Proxy (HTTP) in System Settings with the default bypass list and repeat without any environment variables.

## Recommendations
Build the walletd client with `reqwest::blocking::Client::builder().no_proxy().build()` (and build it once, not per call). The client should only ever talk to a validated loopback socket. Optionally, resolve `localhost` explicitly to `127.0.0.1` (see the related loopback-squatter issue), so that the address actually connected to is the one validated.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
