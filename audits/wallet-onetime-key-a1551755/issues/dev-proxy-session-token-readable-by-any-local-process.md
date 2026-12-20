# Vite development RPC proxy hands the operator credential to any local process that fetches the session token from the dev server

**Severity**: Info
**Impact**: While the browser end-to-end proxy runs, any local process (including another OS user's) can read the session token from the served bundle and drive walletd with full operator rights. That includes `send` on an unlocked wallet and `exportmnemonic` if it knows the passphrase.
**Validation Status**: Plausible
**Location**: `wallet/ui/vite.config.ts:17-72`; `wallet/ui/src/rpc/httpTransport.ts`
**Found by agent:** sub-property-auditor, batch = security-properties.md "walletd local API authentication and authorization" (D)
**Violates security property:** `security-properties.md#walletd-local-api-authentication-and-authorization/front-end-and-proxy-layers-do-not-widen-the-operator-credential`
**In scope of audit?** Partly. The sub-property names the "development proxy" explicitly, but the proxy is development and test tooling that only exists when `WALLETD_COOKIE_PATH` is set. It is filed at Info for that reason.

## Description
When `WALLETD_COOKIE_PATH` is set, the dev server forwards every `/rpc` POST to walletd with the operator cookie attached (`proxyReq.setHeader("Authorization", "Basic ...")`). It forwards any method. The only guard is the `X-Specie-Session` token. That token is compiled into the client bundle (`define: { "import.meta.env.VITE_WALLETD_HTTP_TOKEN": ... }`), and the bundle is served unauthenticated to anyone who can connect to `localhost:1420`. The design comment's argument ("a cross-origin page can neither read this token nor set the custom header") covers browsers only. A local non-browser client is not subject to CORS and can simply `GET` the transformed module and then `POST /rpc` with the header.

## Attack Scenario and Steps
1. A developer or tester runs the e2e UI runner (or `WALLETD_COOKIE_PATH=... npm run dev`) against a running, unlocked walletd.
2. Another local user runs `curl http://localhost:1420/src/rpc/...` (or fetches the module that references `import.meta.env.VITE_WALLETD_HTTP_TOKEN`) and extracts the token.
3. It runs `curl -H 'x-specie-session: <tok>' -d '{"method":"send","params":["<addr>",N]}' http://localhost:1420/rpc`. The proxy adds the operator cookie and walletd signs.

**Attack Requirements and Assumptions:**
- The dev proxy is running (test and development only), and walletd is unlocked.
- Local account on the same host.

## Impact on Users
In practice this hits development and test setups, typically on regtest. Anyone who points the dev proxy at a real-value wallet exposes full operator rights to every local user.

## Technical Details / Code Analysis
`vite.config.ts:22`: `const sessionToken = cookiePath ? randomBytes(24).toString("hex") : "";`
`vite.config.ts:43`: `define: { "import.meta.env.VITE_WALLETD_HTTP_TOKEN": JSON.stringify(sessionToken) },`
`vite.config.ts:54-69`: the proxy attaches `Authorization: Basic <cookie>` for every `/rpc` request and has no method allow-list.
Vite 5.4.21's host and CORS defaults block browsers, which matches the stated design. They do not restrict non-browser loopback clients.

## Reproduction
None. Confirm with the two `curl` commands above against a regtest walletd while `npm run test:e2e` (or `dev` with `WALLETD_COOKIE_PATH`) is running.

## Recommendations
Do not inline the token into served code. Hand it to the test browser out of band (e.g. a launch argument or a cookie set by the runner), add a method allow-list to the proxy, and/or bind the dev server to a unix socket. At minimum, document the proxy as unsafe for any wallet holding value.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
