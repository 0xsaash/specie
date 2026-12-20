# Tauri `walletd_rpc` forwards every walletd method under the operator cookie, with no method allow-list and no capability or ACL scoping

**Severity**: Info
**Impact**: Today there is no attack path: the webview loads only bundled content under a strict script CSP. But if script ever runs in the webview (an injection bug, a new window, a navigation), it gets the full operator method set, including methods the UI never uses (`sweepowner`, `signrecoverysweep`, `generatetoaddress`). The sub-property asks for an allow-listed set and explicit per-window capabilities, and neither exists.
**Validation Status**: Plausible
**Location**: `wallet/ui/src-tauri/src/main.rs:103-115, 156-205, 224-235` (`walletd_rpc`, `walletd_rpc_blocking`, `main`); `wallet/ui/src-tauri/build.rs`; `wallet/ui/src-tauri/` (no `capabilities/` directory); `wallet/ui/src-tauri/tauri.conf.json`
**Found by agent:** sub-property-auditor, batch = security-properties.md "Front-end and proxy layers do not widen the operator credential" (A)
**Violates security property:** `security-properties.md#walletd-local-api-authentication-and-authorization/front-end-and-proxy-layers-do-not-widen-the-operator-credential` (and its child `shell-commands-are-capability-scoped-to-their-window`)
**In scope of audit?** Yes (hint-quality / defence-in-depth; no current exploit)

## Description
The shell's `walletd_rpc` command takes an arbitrary `method: String` and `params` from the webview. It POSTs them to walletd with the operator cookie (`basic_auth(user, Some(pass))`) and checks nothing beyond the endpoint and cookie path. walletd registers 49 methods. The UI's `WalletClient` (`wallet/ui/src/rpc/client.ts`) calls about 40 of them. These remain reachable through `walletd_rpc` but are never used by the UI: `sweepowner` (signs an owner sweep), `signrecoverysweep`, `reviewrecoverysweep`, `generatetoaddress`, `startkeygen`, `keygenstatus`, `walletreconcile`, `getpaymentstatus` and `bumpfee`.

On scoping, `build.rs` runs plain `tauri_build::build()`. There is no `capabilities/` directory and no app ACL manifest (`tauri_build::Attributes::app_manifest`). In Tauri v2, app commands registered with `invoke_handler` are then allowed for every window and webview of the app. So the six commands (`walletd_rpc`, `biometric_unlock`, `biometric_remember`, ...) have no explicit binding to the `main` window or to the bundled origin.

What makes this safe today:
- `tauri.conf.json` CSP: `script-src 'self'`, with no `'unsafe-inline'` or `'unsafe-eval'`. `frontendDist` is the bundled `../dist`.
- The UI source has no `dangerouslySetInnerHTML`, `innerHTML`, `eval`, `new Function`, `href=` or `window.open` (grep over `wallet/ui/src`). React escapes all node-supplied strings.
- There is one window, and the UI creates no other windows or webviews.

So the operator credential is not widened beyond "script running in the bundled UI", which is the operator. The protection rests entirely on the webview never running foreign script. No shell-side check backs it up.

## Attack Scenario and Steps
No concrete attack today. Hypothetical chain: a future UI change renders node-supplied text as markup, or adds an external link that navigates the main webview. Script then running in that context calls `invoke("walletd_rpc", {method: "sweepowner", ...})` or `send` and signs. With an allow-list, this would reach only methods the UI actually uses, and with a capability file only the bundled origin.

**Attack Requirements and Assumptions:**
- Script execution in the privileged webview. This is currently prevented by the CSP and by the absence of injection sinks.

## Impact on Users
None today. It removes a defence layer that the property explicitly requires.

## Technical Details / Code Analysis
`wallet/ui/src-tauri/src/main.rs:103-115`:
```rust
#[tauri::command]
async fn walletd_rpc(state: tauri::State<'_, WalletdConfig>, method: String, params: serde_json::Value)
    -> Result<serde_json::Value, String> {
    ...spawn_blocking(move || walletd_rpc_blocking(endpoint, cookie_path, method, params))
```
`main.rs:156-181`: `walletd_rpc_blocking` checks only `endpoint_is_loopback` and `cookie_path_ok`, then posts `{"method": method, "params": params}` with `.basic_auth(user, Some(pass))`.
`main.rs:224-235`: `tauri::Builder::default().manage(...).invoke_handler(generate_handler![walletd_rpc, biometric_supported, biometric_has_secret, biometric_remember, biometric_forget, biometric_unlock])`.
`build.rs`: `fn main() { tauri_build::build() }`, with no app manifest and no `capabilities/`.
`is_secret_method` (`main.rs:139-154`) is a redaction list for logging, not an authorization list.

## Reproduction
None. To confirm the method surface, launch the shell against a regtest walletd and run `window.__TAURI_INTERNALS__.invoke("walletd_rpc", {method: "sweepowner", params: {...}})` from devtools in a debug build. The call reaches walletd.

## Recommendations
Restrict `walletd_rpc` to the set of methods `WalletClient` uses, and reject everything else in Rust. Add `src-tauri/capabilities/main.json` binding the commands to the `main` window and local origin, and declare an app manifest in `build.rs` (`tauri_build::try_build(Attributes::new().app_manifest(AppManifest::new().commands(&[...])))`) so that commands are denied unless a capability grants them.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
