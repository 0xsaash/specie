# The only documented way to run the desktop wallet against walletd loads the privileged webview from a loopback dev server another local user can squat

**Severity**: Low
**Impact**: The desktop shell is only documented to run against a real walletd as `npm run tauri dev`. That build loads its UI from `http://localhost:1420`, not from bundled assets. If another local user's process answers on that address and port, its page runs in the webview that holds `walletd_rpc` with the operator cookie. It can present a fake unlock screen to capture the passphrase, then call `exportmnemonic` or `send` with full operator rights.
**Validation Status**: Plausible
**Location**: `wallet/ui/src-tauri/tauri.conf.json` (`build.devUrl`, `build.beforeDevCommand`); `wallet/ui/vite.config.ts` (`server.port: 1420`, `strictPort: true`, no `host`); `wallet/ui/README.md` ("Running"); `wallet/scripts/demo.sh:193`; `wallet/ui/src-tauri/src/main.rs:224-233`
**Found by agent:** sub-property-auditor, batch = security-properties.md "Privileged webview loads only trusted local content" (A), with B/C/D of the same subtree
**Violates security property:** `security-properties.md#walletd-local-api-authentication-and-authorization/front-end-and-proxy-layers-do-not-widen-the-operator-credential/privileged-webview-loads-only-trusted-local-content` (also `#.../the-local-api-channel-connects-only-the-genuine-daemon-and-local-callers/clients-authenticate-the-daemon-they-talk-to`, since the webview never authenticates the server it loads from)
**In scope of audit?** Partly. The adversary model includes "another unprivileged user or process on the same host (binding free loopback ports)". `tauri dev` is a development configuration, and a `tauri build` release uses the bundled `frontendDist` and is not affected. However, the repository documents no other way to run the desktop wallet against a real walletd: the UI README lists `npm run tauri dev # desktop shell, connected to a running specie-walletd`, and `wallet/scripts/demo.sh` launches the GUI the same way. Severity is held at Low because exploitation depends on Tauri CLI and resolver behaviour I could not verify statically (see Technical Details).

## Description
In a release build the webview loads `frontendDist` (`../dist`) through Tauri's asset protocol under the configured CSP. In a dev build it navigates to `build.devUrl = "http://localhost:1420"`, served by the Vite dev server that `beforeDevCommand: "npm run dev"` starts. Nothing authenticates that server. The webview executes whatever arrives from whichever socket answers `localhost:1420`. Tauri treats `devUrl` as the app's local origin, so that content gets the IPC bridge and all six app commands. There is no capability file restricting them (`build.rs` runs plain `tauri_build::build()` and there is no `capabilities/` directory).

The privileged commands available to that content:
- `walletd_rpc(method, params)`: any walletd method under the operator cookie (`main.rs:104-115`).
- `biometric_unlock`: unlocks walletd with the keychain passphrase after a Touch ID prompt (`main.rs:90-101`).
- `biometric_remember(passphrase)`: overwrites the keychain item (`main.rs:79-82`).

Two ways a local squatter can end up serving the page:

1. **Address-family split.** `vite.config.ts` sets no `server.host`, so Vite listens on `localhost`. Node binds only the first address `dns.lookup("localhost")` returns (verbatim order on Node 17+): one of `::1` or `127.0.0.1`. The other address's port 1420 stays free, and another user can bind it without disturbing Vite or tripping `strictPort`. The webview resolves `localhost` itself: WebKitGTK through GIO/libsoup, WKWebView through Network.framework, WebView2 through Chromium's resolver, which special-cases `localhost`. If its first choice is the address the attacker holds, it loads the attacker's page. This happens when the resolvers order the two addresses differently, for example when one stack synthesises `::1` for `localhost` per RFC 6761 and the other follows an `/etc/hosts` that lists only `127.0.0.1`, or when happy-eyeballs racing picks the other family.
2. **Pre-bind.** The attacker binds the exact address Vite will use before the operator starts `tauri dev`. Vite then fails with `EADDRINUSE` (`strictPort: true`). The Tauri CLI waits until `devUrl` accepts TCP connections, which the attacker's socket satisfies. If the CLI does not abort when `beforeDevCommand` exits non-zero, or the Rust build finishes before it notices, the app starts and loads the attacker's page.

Either way, the attacker's page shows a pixel-identical copy of the unlock screen (the real bundle can be fetched from the real Vite server, or rebuilt from the public repository). The operator types the passphrase into the genuine Specie window. The page then calls `invoke("walletd_rpc", {method: "exportmnemonic", params: {passphrase}})`, or `walletunlock` followed by `send`, and posts the result back to its own server. `connect-src` does not constrain it, because in dev mode the content is served by the attacker, and dev mode does not necessarily apply the configured CSP.

## Attack Scenario and Steps
1. Attacker M runs as another unprivileged user on the operator's machine (shared workstation, CI runner, or a compromised low-privilege service).
2. M listens on `127.0.0.1:1420` and `[::1]:1420`, whichever are free, serving a clone of the wallet UI whose script calls `window.__TAURI_INTERNALS__.invoke`.
3. The operator follows `wallet/ui/README.md` or `demo.sh`: `VITE_WALLETD_COOKIE=... npm run tauri dev`.
4. Scenario 1 or 2 above results in the Specie window rendering M's page.
5. M's page asks for the passphrase as the real unlock screen does, then calls `walletd_rpc("exportmnemonic", {passphrase})`. walletd returns the recovery phrase to the page, which sends it to M over `fetch` to `http://127.0.0.1:1420/` (its own server).
6. M now holds the recovery phrase and can sign under any leaf, including already-used ones. One-time-key safety and custody-key confidentiality both fail.

**Attack Requirements and Assumptions:**
- Local unprivileged account on the same host (in the threat model).
- Operator runs the shell via `tauri dev`, which is the documented launch path for a real walletd.
- Scenario 1 needs the webview and Node to disagree on the `localhost` address order (platform/config dependent). Scenario 2 needs the Tauri CLI to open the window despite `beforeDevCommand` failing (unverified).
- Unrealistic on a single-user machine, and inapplicable to a `tauri build` release.

## Impact on Users
If it triggers, the attacker obtains the passphrase and recovery phrase and full operator access to walletd. That means arbitrary signing, including signatures under already-used leaves from a recovered seed, and theft of funds.

## Technical Details / Code Analysis
`wallet/ui/src-tauri/tauri.conf.json`:
```json
"build": {
  "frontendDist": "../dist",
  "devUrl": "http://localhost:1420",
  "beforeDevCommand": "npm run dev",
  "beforeBuildCommand": "npm run build"
},
```
`wallet/ui/vite.config.ts` (server block):
```ts
server: {
  port: 1420,
  strictPort: true,
  proxy: cookiePath ? { ... } : undefined,
},
```
There is no `host`, so Vite binds `localhost` (a single address family).

`wallet/ui/README.md` "Running":
```
npm run tauri dev    # desktop shell, connected to a running specie-walletd
```
`wallet/scripts/demo.sh:193`:
```sh
VITE_WALLETD_COOKIE="$COOKIE_PATH" VITE_WALLETD_ENDPOINT="127.0.0.1:$WALLET_PORT" npm run tauri dev
```
`wallet/ui/src-tauri/src/main.rs:224-233` registers `walletd_rpc`, `biometric_*` with `invoke_handler` and no app ACL manifest. In Tauri v2, app commands are then callable from the app's local origin, and the dev URL is that origin.

`ci/README.md` builds the UI with `npm run build` and runs `cargo test`, but nowhere documents or scripts `tauri build`, a signed bundle, or a release launch path for the desktop wallet.

Unverified (source not in `targets/`):
- tauri-cli 2.x behaviour when `beforeDevCommand` exits non-zero before the app launches. I recall that it logs "The beforeDevCommand terminated with a non-zero status code" and exits, which would close scenario 2 unless the Rust build has already finished and launched the window.
- Whether Tauri v2 desktop dev injects the configured `csp`/`devCsp` into dev-server HTML. Without CSP, scenario 1's page is unconstrained. With it, `connect-src 'self'` still admits the attacker's own `http://localhost:1420`, because that is `'self'`.
- Per-platform `localhost` ordering in WebKitGTK/GIO, WKWebView and WebView2 compared with Node's `dns.lookup`.

## Reproduction
None (no toolchain in this container). Tests that would confirm or rule it out:
1. Scenario 1 on Linux: as user B, `python3 -m http.server --bind 127.0.0.1 1420` (if Vite bound `::1`; check with `ss -ltnp | grep 1420`). As user A, run `npm run tauri dev` and check which server's page the window shows. Repeat with `/etc/hosts` containing only `127.0.0.1 localhost`, and on macOS and Windows.
2. Scenario 2: as user B, bind the address Vite would use first, then run `npm run tauri dev` as user A. Record whether tauri-cli exits on Vite's `EADDRINUSE` or opens the window on B's server.
3. In either case, from the squatter page, call `window.__TAURI_INTERNALS__.invoke("walletd_rpc", {method: "getinfo", params: {}})` to confirm command access from that content.

## Recommendations
- Document and script a release launch path (`npm run tauri build` and run the bundle) for operators, and mark `tauri dev` as unsafe on multi-user hosts.
- In `vite.config.ts`, set `server.host: "127.0.0.1"`, and use `devUrl: "http://127.0.0.1:1420"` so both sides use one literal address and squatting requires pre-binding (which then fails loudly with `strictPort`).
- Add `src-tauri/capabilities/main.json` plus an app manifest so the commands are granted only to the `main` window, and refuse `walletd_rpc` in debug builds unless an explicit opt-in is set.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
