# Sub-property Audit Run: privileged webview, shell capabilities, browser-originated requests, daemon authentication

**Batch**: security-properties.md, walletd local API authentication and authorization → "Front-end and proxy layers do not widen the operator credential" (children A, B) and "The local API channel connects only the genuine daemon and local callers" (children C, D)

**Items audited**:
- A (Privileged webview loads only trusted local content): **gap**. The release build loads only bundled content and admits no remote script, but its CSP and `index.html` admit and load third-party Google Fonts origins. Filed `privileged-webview-csp-admits-third-party-font-origins` (Info). The only documented way to run the desktop wallet against walletd is `tauri dev`, which loads the webview from an unauthenticated loopback dev server. Filed `documented-desktop-launch-loads-privileged-webview-from-squattable-dev-server` (Low).
- B (Shell commands are capability-scoped to their window): **gap, already filed**. There is no `capabilities/` directory and no app ACL manifest, so all six commands are reachable from every window/webview of the app. This is already filed as `tauri-walletd-rpc-forwards-every-method-without-allowlist-or-capability-acl` (Info), and my fresh reading confirms it. Today the exposure is limited by a single window, no navigation sinks and `script-src 'self'`. In dev mode it combines with the A Low issue.
- C (Loopback endpoints resist browser-originated requests): **argument closes for walletd**, citing `httprpc.cpp:HTTPReq_JSONRPC` (auth before any body parse, only route is `POST /`, no CORS headers) and Basic auth, which is not an ambient credential. It also closes for the Vite dev proxy against browsers (session-token guard plus Vite 5.4.21 host and CORS defaults). **Gap remains** for `vite preview`, already filed as `vite-preview-inherits-unguarded-operator-cookie-proxy` (Info). No new filing.
- D (Clients authenticate the daemon they talk to): **gap, already filed**. No client authenticates walletd. Filed earlier as `clients-send-operator-cookie-and-secrets-to-loopback-port-squatter` (Medium), and my fresh argument reconfirms its preconditions: walletd crash leaves a stale cookie, and `localhost` maps to a free `::1`. Added here: the dev-proxy variant and the precise startup/shutdown ordering that confines the race to crashes.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Release webview content is bundled and script-restricted` (frontendDist, `script-src 'self'`, no injection sinks in `src/`). Argument closes.
- Inside A: `Release webview admits no third-party origin for any resource type`. Gap (Google Fonts), Info filed.
- Inside A: `Every documented launch path of the privileged webview loads bundled content (no dev-server URL)`. Gap, Low filed.
- Inside C: `walletd rejects unauthenticated requests before any parsing or side effect, emits no CORS headers, and has no unauthenticated route`. Closes.
- Inside C: `Each local proxy (vite dev, vite preview, any future proxy) enforces its CSRF/rebinding guard in every serving mode`. Closes for dev, fails for preview (existing issue).
- Inside D: `Clients connect only to literal loopback addresses the daemon actually binds` (no `localhost` → `::1` split). Fails for shell/dev proxy when configured with `localhost` (existing issue).
- Inside D: `Clients detect a non-genuine responder (server authentication)`. Fails for all three clients (existing issue).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`.
- Code: `wallet/ui/src-tauri/{tauri.conf.json,Cargo.toml,build.rs,src/main.rs}`, the absence of `src-tauri/capabilities/`, `wallet/ui/{index.html,vite.config.ts,package.json,README.md}`, `wallet/ui/src/rpc/{tauriTransport,httpTransport}.ts`, `wallet/ui/src/app/{wallet,biometric}.ts`, grep of `wallet/ui/src` for markup/navigation sinks, `wallet/walletd/src/{wallet_server.hpp,wallet_server.cpp}`, `wallet/walletd/src/main.cpp` (port, no config file), `wallet/walletd/src/wallet_cli.cpp` (`HttpPost`, `ReadCookie`, usage), `wallet_rpc_setup.cpp` (`exportmnemonic` params), `node/src/bitcoin_shell/httprpc.cpp` (`HTTPReq_JSONRPC`, `InitRPCAuthentication`, `StartHTTPRPC`), `node/src/bitcoin_shell/httpserver.cpp` (`GetBindAddresses`, `BindAndStartListening`, allow-list), `wallet/scripts/demo.sh:160-193`, top-level `README.md` wallet section, `package-lock.json` (vite 5.4.21, @tauri-apps/api 2.11.0), `Cargo.lock` (tauri 2.13.0, tauri-utils 2.11.0).
- failure-modes.md lines 387-401 (privileged webview, capabilities, dev-server devUrl, CSP/inline, browser-originated requests, Host/Origin defaults, client-authenticates-server, build-time env inlining).
- spec-statements.md: `#rm-walletd-cookie-loopback`, `#ui-backends-*`, `#tauri-shell-cookie-endpoint-webview-comment`, `#tauri-endpoint-loopback-check-comment`, `#ao-role-cookies`.
- code-locations.md lines 154-163 (httprpc/httpserver), 1095-1134 (Tauri shell, conf, build.rs, vite.config).
- Prior issues read only to avoid duplicates: the five issues named above plus `tauri-shell-walletd-client-honors-system-http-proxy`.

## Argument summary

### A (Privileged webview loads only trusted local content)
Claim, read in the strongest way: every webview that can invoke the operator-credential commands renders only content shipped inside the app, under a CSP that admits no remote or third-party origin for any resource type, on every launch path an operator is told to use.

1. *Which webview is privileged.* `main.rs:224-233` registers `walletd_rpc`, `biometric_unlock`, `biometric_remember`, `biometric_forget`, `biometric_has_secret` and `biometric_supported` on the app. `tauri.conf.json` declares one window (default label `main`) with no `url`, so it loads the app entry.
2. *Release content source.* `build.frontendDist = "../dist"` is produced by `beforeBuildCommand = npm run build` (`tsc && vite build`) and embedded by `tauri_build`/`generate_context!`. The release window therefore loads bundled assets. ✓
3. *Script restriction.* The CSP has `script-src 'self'` with no `'unsafe-inline'`/`'unsafe-eval'`. `default-src 'self'` covers frames and workers, and there is `object-src 'none'`, `base-uri 'self'` and `form-action 'none'`. `index.html` has only `<script type="module" src="/src/main.tsx">`. A grep of `wallet/ui/src` (excluding tests) finds no `dangerouslySetInnerHTML`, `innerHTML`, `eval`, `new Function`, `window.open`, `location.*` assignment or `href=`, so node-supplied strings are rendered as React text and there are no external navigations. ✓
4. *No third-party origin.* ✗ `style-src ... https://fonts.googleapis.com` and `font-src ... https://fonts.gstatic.com`, and `index.html:7-12` loads the Google Fonts CSS. CSS cannot run script, and `img-src 'self' data:` / `connect-src 'self' ipc: http://ipc.localhost` keep exfiltration sinks to Google's font host, so this stays Info. Filed **privileged-webview-csp-admits-third-party-font-origins**.
5. *Every documented launch path.* ✗ `wallet/ui/README.md` and `wallet/scripts/demo.sh:193` run the shell against a real walletd only via `npm run tauri dev`. In that mode the window loads `devUrl http://localhost:1420` from Vite. Nothing authenticates that server, Vite binds a single family of `localhost` (no `server.host`), and the configured CSP may not apply. A local squatter on the other family, or one that pre-binds before Vite (if tauri-cli does not abort), serves script with full command access. Filed **documented-desktop-launch-loads-privileged-webview-from-squattable-dev-server** (Low, with the unverified Tauri CLI and resolver steps named).
6. Failure modes 393 (remote content/CSP third-party): hit. 395 (dev devUrl squattable): hit, with the nuance that the dev configuration does not reach `tauri build`, but it is the documented operator path. 396 (inline script/markup): not present.

### B (Shell commands are capability-scoped to their window)
Claim: each command reaching walletd, the keychain or secrets is granted only to the intended window and origin by explicit capability entries, and is denied elsewhere.

1. `build.rs` runs `tauri_build::build()` with no `Attributes::app_manifest`. `src-tauri/` has no `capabilities/` directory. `tauri.conf.json` has no `app.security.capabilities`.
2. In Tauri v2, without an app manifest, app commands registered via `invoke_handler` bypass the ACL check: only plugin commands, or app commands when a manifest exists, need a capability. So the commands are allowed for every window/webview at a local origin. Whether remote origins are also allowed is unverified (Tauri 2.13 source not in targets).
3. So the "explicit capabilities" step does not exist. ✗ What limits exposure today is A's single window, the lack of navigation sinks and the CSP, not B. In dev mode (A, item 5) the missing per-origin scoping does nothing to stop a squatter page.
4. `walletd_rpc` also takes any method string (no allow-list). `biometric_remember` lets any webview content overwrite the keychain passphrase with an arbitrary value. That is a DoS or confusion of the remembered unlock, not disclosure, because `biometric_unlock` returns only walletd's `walletunlock` result, never the passphrase.
5. Already filed as **tauri-walletd-rpc-forwards-every-method-without-allowlist-or-capability-acl** (Info), which names this child. No duplicate filed.

### C (Loopback endpoints resist browser-originated requests)
Claim: no request a web page can make, cross-origin or after DNS rebinding, reaches an authenticated walletd method through walletd or any local proxy, because no ambient credential is attached.

**walletd.**
1. Route surface: `StartHTTPRPC` registers only `"/"` (exact). The `/wallet/` handler is compiled out (`#if 0`). `HTTPReq_JSONRPC` rejects non-POST (405). With no `Authorization` header it returns 401 before reading the body. With a bad header it sleeps 250 ms and returns 401. The body is parsed only after `RPCAuthorized` succeeds.
2. Credential: Basic auth with the per-run random cookie (`GenerateAuthCookie`, `-rpccookieperms=owner`) and role cookies (`issue_role_cookie`). Browsers attach Basic credentials only for an origin where the user typed them into an auth prompt. Nothing in the product directs a user to do that (demo.sh and CLI use curl/libevent). No cookies or client certificates are used, so there is no ambient credential.
3. Cross-origin: walletd emits no `Access-Control-*` headers, so responses are opaque to other origins. A simple cross-origin POST without credentials gets 401.
4. DNS rebinding: walletd does no Host-header check, but a rebound page is still a credential-less browser and gets 401. The check is therefore not load-bearing. ✓
5. Network ACL: `-rpcbind=127.0.0.1` and `-rpcallowip=127.0.0.1` (`wallet_server.cpp:113-114`). `GetBindAddresses` binds only that address. walletd reads no config file that could add `-rpcpassword`/`-rpcauth` (`main.cpp` has no `ReadConfigFiles`). ✓

**Vite dev proxy** (`WALLETD_COOKIE_PATH` set). The `rpcGuard` `configureServer` middleware runs before Vite's internal proxy and requires `X-Specie-Session` equal to the per-run random token. A cross-origin page must preflight the custom header, and Vite 5.4.21's default CORS admits only `localhost`/`127.0.0.1`/`[::1]` origins. Vite 5.4.21 (≥5.4.12) rejects non-local `Host` headers, which blocks rebinding into the dev server to read the token from the module. ✓ against browsers. Residual: any page served from another localhost origin passes CORS and can read the token. That attacker is a local process, already covered by `dev-proxy-session-token-readable-by-any-local-process`.

**vite preview.** `preview.proxy` defaults to `server.proxy`, while `configureServer` (the guard) does not run, so `/rpc` is forwarded with the operator cookie and no token. A text/plain simple POST from any page reaches walletd. ✗ Already filed **vite-preview-inherits-unguarded-operator-cookie-proxy**.

**Tauri shell.** It runs no HTTP listener. IPC is the custom `ipc:` protocol, reachable only from the webview. ✓

Failure mode 398: walletd does not depend on Host validation. The dev proxy does depend on Vite's defaults, pinned by `package-lock.json` at 5.4.21, while `package.json` says `^5.4.2`. A `npm install` that ignores the lockfile could resolve an older 5.4.x without the host check only if the lockfile is deleted. Noted as fragility, not filed.

### D (Clients authenticate the daemon they talk to)
Claim: the shell, CLI and dev proxy send credentials and secrets to, and accept mnemonics, addresses and previews from, only the genuine walletd.

1. Server authentication: none on any client. The cookie authenticates client to server only. Shell `walletd_rpc_blocking` (`main.rs:156-205`), CLI `HttpPost` (`wallet_cli.cpp`, fixed `127.0.0.1`, port default 18645) and the Vite proxy (`walletdTarget`, default `http://127.0.0.1:18645`) all send Basic auth plus the JSON body to whatever accepts the TCP connection, and trust any 200 reply. ✗
2. What makes the port genuine while walletd runs: `BindAndStartListening` uses `SO_REUSEADDR` (no `SO_REUSEPORT`) on POSIX, and Linux refuses a second listener on the same address and port. walletd binds 127.0.0.1 before it writes `.cookie` (`InitHTTPServer` → `StartHTTPRPC`/`GenerateAuthCookie`). On orderly shutdown it removes `.cookie` after `StopHTTPServer` (`wallet_server.cpp:172-187`), and clients fail at `ReadCookie`/`fs::read_to_string` without connecting. So for 127.0.0.1 the race is confined to (a) a crash or power loss that leaves a stale `.cookie` while the port is free and (b) the sub-millisecond window between unbind and cookie removal. In case (a) the stale cookie is worthless, but the passphrase (`walletunlock`, including the silent `biometric_unlock`), the mnemonic (`createwallet`/`importmnemonic`) and forged `generatemnemonic`/`getaddress`/preview replies are not.
3. `localhost` split: the shell accepts `localhost` (`endpoint_is_loopback`). walletd binds only 127.0.0.1, so `[::1]:18645` is always free, and hyper tries the first resolved family (usually `::1`). A squatter then receives traffic even with walletd up, but only if the operator configured `localhost`. The CLI is immune (literal 127.0.0.1). The dev proxy has the same exposure if `WALLETD_TARGET` names `localhost` (Node ≥20 `autoSelectFamily`).
4. All of the above is the root cause of **clients-send-operator-cookie-and-secrets-to-loopback-port-squatter** (Medium), which my independent reading confirms. New for that issue: the dev-proxy variant (`vite.config.ts:18, 51-70`) and the cookie write/remove ordering in (2). No duplicate filed. The webview-to-dev-server leg in A item 5 is a further instance of the same "no server authentication" pattern and is filed separately because it lands on A's mechanism.

## Issues filed
- `privileged-webview-csp-admits-third-party-font-origins` (Info)
- `documented-desktop-launch-loads-privileged-webview-from-squattable-dev-server` (Low)

Existing issues confirmed (not re-filed): `tauri-walletd-rpc-forwards-every-method-without-allowlist-or-capability-acl` (B), `vite-preview-inherits-unguarded-operator-cookie-proxy` (C), `clients-send-operator-cookie-and-secrets-to-loopback-port-squatter` (D), `dev-proxy-session-token-readable-by-any-local-process` (C/D-adjacent), `tauri-shell-walletd-client-honors-system-http-proxy` (sibling "Local API traffic stays local").

## Unanchored findings
None.

## Out-of-scope observations
- Every launch of the release shell contacts Google (fonts). This is a privacy disclosure of wallet use and is noted inside the Info issue, not separately.
- `biometric_remember` accepts any string from the webview and does not check it against walletd, so a wrong remembered passphrase is possible. That is a usability issue, not a leak.

## Items to add to enumeration lists
- **To `security-properties.md`**: under A, `Every documented operator launch path of the desktop shell loads bundled content (no dev-server devUrl)`. Under C, `Each local proxy enforces its CSRF/rebinding guard in every serving mode (dev, preview, build)`. Under D, `Clients connect only to literal loopback addresses that the daemon itself binds`.
- **To `failure-modes.md`**: `Documentation or scripts direct operators to a development launch mode (tauri dev, vite dev) whose security posture differs from the release build`. `A guard implemented as a dev-server-only hook (configureServer) does not apply to a sibling serving mode (preview) that inherits the guarded feature`. `Client and server resolve "localhost" to different address families, so the client's first-choice address is a free port another user can bind`. `Vite client auto-reload after losing its HMR connection reloads from whoever now holds the dev port` (unverified variant of the devUrl squat).
- **To `code-locations.md`**: `wallet/scripts/demo.sh:193` (launches the GUI via `tauri dev` with the real cookie); `wallet/ui/index.html:7-12` (remote font stylesheet); `node/src/bitcoin_shell/httpserver.cpp:708-760` `BindAndStartListening` (socket options that decide port-hijack resistance); `wallet/walletd/src/wallet_cli.cpp` `HttpPost`/`ReadCookie` (already listed by file, sub-items useful).
- **To `spec-statements.md`**: `wallet/ui/README.md` "Running" ("`npm run tauri dev` # desktop shell, connected to a running specie-walletd"), which is the documented operator launch path.

## Missing from targets
- Tauri 2.13.0 runtime and tauri-cli 2.x source, needed to confirm (a) whether app commands without an app manifest are callable from remote origins and additional webviews, (b) whether `tauri dev` aborts when `beforeDevCommand` exits non-zero before the app launches, and (c) whether the configured CSP/`devCsp` is applied to `devUrl` content on desktop. These would come from crates.io `tauri-2.13.0` and `tauri-cli`.
- Vite 5.4.21 source (`node_modules/vite`), to confirm the default `allowedHosts`/CORS and the middleware ordering of `configureServer` hooks relative to the proxy and host-check middlewares.
- reqwest 0.12.28 / hyper-util 0.1.22, for the happy-eyeballs family order used for `localhost`.

## Ambiguities / uncertainties
- The A claim "admits no remote or third-party origin" is literally false because of Google Fonts. I filed it at Info rather than treating it as below threshold, since the sub-property states it as a requirement.
- Whether `tauri dev` counts as production: I treated it as in scope because it is the only documented way to run the desktop wallet against walletd. If the coordinator rules dev mode out of scope, the Low issue should drop to Info or be invalidated.
- The exploitability of the dev-server squat depends on platform resolver ordering and tauri-cli behaviour. The confirming tests are listed in the issue's Reproduction section.
