# Desktop shell's loopback check on the walletd endpoint is bypassed by a `127.0.0.1:<port>@<host>` string, so the operator cookie and secrets go in cleartext to a remote host

**Severity**: Info
**Impact**: Suppose the desktop shell is launched with `VITE_WALLETD_ENDPOINT` set to a string like `127.0.0.1:18645@wallet.example.net`. It passes the shell's "loopback only" check. The shell then sends every walletd call in plaintext HTTP to `wallet.example.net:80`: the Basic-auth operator cookie, the at-rest passphrase on unlock (including the keychain-released passphrase on biometric unlock), and the recovery phrase on create, import and export.
**Validation Status**: Plausible
**Location**: `wallet/ui/src-tauri/src/main.rs:118-132` (`endpoint_host`, `endpoint_is_loopback`), `:156-205` (`walletd_rpc_blocking`, URL built at line 178), `:207-215` (`main`)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Local API traffic stays local" (A) with "Cryptographic and platform dependencies are pinned to reviewed versions" (B)
**Violates security property:** `security-properties.md#walletd-local-api-authentication-and-authorization/the-local-api-channel-connects-only-the-genuine-daemon-and-local-callers/local-api-traffic-stays-local`
**In scope of audit?** Yes, but at Info. The endpoint comes from the shell's launch environment, and the stated adversary cannot set that. A real exploit needs the operator to set this value, either by mistake or because someone talked them into it (for example "connect to your remote wallet like this"). The finding is that the wallet's own guard against non-loopback endpoints validates a different parse than the one used to connect. The shell's header comment and its startup refusal message present that guard as the protection.

## Description
The shell decides whether an endpoint is loopback by splitting the string itself. `endpoint_host` takes everything before the last `:` (or the text inside `[...]`) as the host. `endpoint_is_loopback` accepts the endpoint if that substring is exactly `127.0.0.1`, `::1` or `localhost`. The request is then sent to `format!("http://{endpoint}/")`, and reqwest parses that with the WHATWG `url` parser. The two parses disagree when the endpoint contains `@`:

- `endpoint_host("127.0.0.1:18645@evil.example")` finds the last `:` at index 9. The text before it, `127.0.0.1`, contains no `:`, so the function returns `127.0.0.1` and the check passes.
- `http://127.0.0.1:18645@evil.example/` parses as user-info `127.0.0.1:18645` (username `127.0.0.1`, password `18645`), host `evil.example`, port 80.

`localhost:1@evil.example` and `[::1]@evil.example` pass the check the same way.

The unit tests (`main.rs` `host_parse`, `loopback_only`) cover `127.0.0.1.evil.com:80`, `evil.com:18645`, `0.0.0.0` and link-local addresses. They do not cover a `@` form.

## Attack Scenario and Steps
1. The operator launches the shell with `VITE_WALLETD_ENDPOINT=127.0.0.1:18645@wallet.example.net`. They might copy a "remote wallet" recipe, or deliberately try to reach a walletd on another machine, believing the shell will refuse anything unsafe.
2. `main` (line 210) calls `endpoint_is_loopback`, which returns true. The shell starts.
3. On every call, `walletd_rpc_blocking` (line 162) checks again and passes again. It reads the cookie and POSTs to `http://127.0.0.1:18645@wallet.example.net/` with `.basic_auth(user, pass)` (lines 177-180).
4. reqwest resolves `wallet.example.net` and connects to port 80 in plaintext. The request carries the operator cookie in `Authorization: Basic`, plus the JSON body. On `walletunlock` and `biometric_unlock` the body holds the passphrase. On `createwallet`, `importmnemonic`, `exportmnemonic` and `generatemnemonic`, the request or response holds the mnemonic.
5. Anyone on the network path, or the remote host itself, gets those secrets.

**Attack Requirements and Assumptions:**
- The adversary needs the operator to configure this endpoint string. The audit's adversary cannot set environment variables in the wallet user's session. The finding therefore depends on operator error or social engineering, which is why it is rated Info.
- No other wallet-side control stops the request. walletd listens only on `127.0.0.1` and is not involved. The CLI uses a literal `127.0.0.1` and is not affected.

## Impact on Users
An operator who relies on the shell's "refusing non-loopback walletd endpoint" guard is not protected against this form. If they use it, their operator cookie, at-rest passphrase and mnemonic cross the network in cleartext. With the passphrase plus a copy of `seed.enc`, or with the mnemonic alone, anyone can take the funds.

## Technical Details / Code Analysis
`wallet/ui/src-tauri/src/main.rs:117-132`:
```rust
/// Extracts the host from host:port, [v6]:port or a bare host, returning lookalikes whole.
fn endpoint_host(endpoint: &str) -> &str {
    if let Some(rest) = endpoint.strip_prefix('[') {
        return rest.split(']').next().unwrap_or(rest);
    }
    match endpoint.rfind(':') {
        Some(i) if endpoint[..i].contains(':') => endpoint,
        Some(i) => &endpoint[..i],
        None => endpoint,
    }
}

/// True only if the endpoint host is exactly 127.0.0.1, ::1 or localhost.
fn endpoint_is_loopback(endpoint: &str) -> bool {
    matches!(endpoint_host(endpoint), "127.0.0.1" | "::1" | "localhost")
}
```
`wallet/ui/src-tauri/src/main.rs:162-180`:
```rust
    if !endpoint_is_loopback(&endpoint) {
        return Err(format!("refusing non-loopback walletd endpoint: {endpoint}"));
    }
    ...
    let client = reqwest::blocking::Client::new();
    let resp = client
        .post(format!("http://{endpoint}/"))
        .basic_auth(user, Some(pass))
        .json(&body)
        .send()
```
`wallet/ui/src-tauri/src/main.rs:207-215`:
```rust
fn main() {
    let endpoint = std::env::var("VITE_WALLETD_ENDPOINT").unwrap_or_else(|_| "127.0.0.1:18645".to_string());
    ...
    if !endpoint_is_loopback(&endpoint) {
        eprintln!("specie: refusing non-loopback walletd endpoint '{endpoint}' \
                   (set VITE_WALLETD_ENDPOINT to a loopback address, or tunnel a remote node)");
        std::process::exit(1);
    }
```
The check is applied to the raw string, but the connection target comes from the parsed URL. Nothing ties the two together. This is the "check validates a value other than the one used" pattern (`docs/AUDIT-GUIDE.md` §8). The `url` crate accepts and strips user-info before `@` in the authority, and the TCP connection goes to the host after it.

A related, already-filed root cause is `tauri-shell-walletd-client-honors-system-http-proxy`. There, a correctly loopback endpoint is still sent to a system proxy. The cause here is different: the endpoint check itself is bypassed. Fixing one does not fix the other.

## Reproduction
None yet. No Rust toolchain is available in this container. To confirm, add a unit test to `main.rs`:
```rust
assert!(!endpoint_is_loopback("127.0.0.1:18645@evil.example"));          // fails today
let u = reqwest::Url::parse("http://127.0.0.1:18645@evil.example/").unwrap();
assert_eq!(u.host_str(), Some("evil.example"));                           // shows the parse differential
```
Alternatively, run the shell with `VITE_WALLETD_ENDPOINT=127.0.0.1:18645@127.0.0.2` and `nc -l 127.0.0.2 80`, then observe the Basic-auth header and the `walletunlock` body arriving at the listener.

## Recommendations
- Parse the endpoint once into a `reqwest::Url` (or a `SocketAddr`). Reject anything with user-info, a path, a query or a fragment. Check the parsed `host()` against `Ipv4Addr::LOCALHOST`/`Ipv6Addr::LOCALHOST` (or `ip.is_loopback()`), and build requests from that parsed value. Better still, accept only a port number and always connect to the literal `127.0.0.1`, as the CLI does.
- Add the `@`, `/`, `?` and `#` forms to the `loopback_only` test.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
