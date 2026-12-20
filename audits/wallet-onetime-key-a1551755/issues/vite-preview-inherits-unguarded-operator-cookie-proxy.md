# `vite preview` inherits the operator-cookie `/rpc` proxy but not its session-token guard, so any web page can make walletd sign

**Severity**: Info
**Impact**: If `vite preview` runs while `WALLETD_COOKIE_PATH` is set, any web page the user visits can send a cross-origin "simple" POST to `http://localhost:4173/rpc`. The proxy forwards it to walletd with the operator cookie attached, so the page can call `send` on an unlocked wallet. It cannot read the response. Any local process can do the same and can also read the response.
**Validation Status**: Plausible
**Location**: `wallet/ui/vite.config.ts:17-72` (`rpcGuard`, `server.proxy`); `wallet/ui/package.json` (`"preview": "vite preview"`)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Front-end and proxy layers do not widen the operator credential" (A)
**Violates security property:** `security-properties.md#walletd-local-api-authentication-and-authorization/front-end-and-proxy-layers-do-not-widen-the-operator-credential` (also `#.../the-local-api-channel-connects-only-the-genuine-daemon-and-local-callers/loopback-endpoints-resist-browser-originated-requests`)
**In scope of audit?** Partly. The development proxy is named in the sub-property, but it is development and test tooling. Reaching this needs a configuration that no checked-in script uses (`npm run preview` with `WALLETD_COOKIE_PATH` exported). Filed at Info for that reason.

## Description
`vite.config.ts` builds the CSRF defence of the walletd dev proxy from two parts:
- the proxy itself, configured under `server.proxy["/rpc"]`, which attaches `Authorization: Basic <operator cookie>` to every forwarded request;
- a guard plugin, `rpcGuard`, that returns 403 for `/rpc` requests that lack the per-run `x-specie-session` token. The guard is installed only through the plugin's `configureServer` hook.

Vite's preview server (`vite preview`, which is `npm run preview`) loads the same config file. Two things follow from Vite's documented behaviour:
1. `preview.proxy` defaults to `server.proxy`, so the preview server also forwards `/rpc` to walletd with the operator cookie attached.
2. The preview server runs `configurePreviewServer` hooks, not `configureServer` hooks, so `rpcGuard` is never installed there.

So under preview the proxy forwards `/rpc` with no token check. The design comment says "the custom header forces a CORS preflight, so other origins cannot drive /rpc". That argument depends on the guard. Without it, a cross-origin page needs no custom header. A `fetch(..., {method: "POST", mode: "no-cors", body: '{"method":"send",...}'})` with a `text/plain` body is a CORS "simple request" and triggers no preflight. Vite's CORS middleware only decides which response headers to add. It does not reject the request. The `Host` header is `localhost:4173`, which passes Vite's host check. walletd ignores `Content-Type` and parses the body as JSON-RPC (`node/src/bitcoin_shell/httprpc.cpp:232`).

## Attack Scenario and Steps
1. A developer or tester has `WALLETD_COOKIE_PATH` exported in their shell (the e2e runners use it) and runs `npm run preview` in `wallet/ui` to check a production build. walletd is running and unlocked.
2. The developer visits an attacker's page in an ordinary browser. The page runs:
   `fetch("http://localhost:4173/rpc", {method:"POST", mode:"no-cors", body:'{"jsonrpc":"2.0","id":1,"method":"send","params":{"address":"<attacker>","amount":N}}'})`
3. The preview proxy adds the operator cookie and forwards the request. walletd signs and broadcasts a payment to the attacker.
4. Separately, any local process (including another OS user's) can `curl -X POST http://localhost:4173/rpc` and get full operator access with readable responses. That includes `exportmnemonic` if it knows the passphrase.

**Attack Requirements and Assumptions:**
- `vite preview` running with `WALLETD_COOKIE_PATH` set. This is development tooling and an undocumented combination.
- An unlocked walletd at `WALLETD_TARGET` (default `127.0.0.1:18645`).
- For the browser variant: a browser that does not block public-to-loopback requests. Chrome's Local Network Access prompt mitigates this where it is deployed.

## Impact on Users
The impact falls on developers and testers. A walletd holding real value, if reachable this way, can be drained by any web page. It does not affect the shipped desktop app, which uses the Tauri transport.

## Technical Details / Code Analysis
`wallet/ui/vite.config.ts:24-39`: the guard is registered only in the dev server:
```ts
const rpcGuard = (): PluginOption => ({
  name: "specie-rpc-csrf-guard",
  configureServer(server) {
    if (!sessionToken) return;
    const guard: Connect.NextHandleFunction = (req, res, next) => { ... 403 unless x-specie-session matches ... };
    server.middlewares.use(guard);
  },
});
```
`wallet/ui/vite.config.ts:51-71`: the proxy sits in `server.proxy`, which `preview.proxy` inherits by default:
```ts
  server: {
    port: 1420,
    strictPort: true,
    proxy: cookiePath ? { "/rpc": { target: walletdTarget, changeOrigin: true, rewrite: () => "/",
        configure: (proxy) => { proxy.on("proxyReq", (proxyReq) => {
            const cookie = readFileSync(cookiePath, "utf8").trim();
            proxyReq.setHeader("Authorization", "Basic " + Buffer.from(cookie).toString("base64")); ... }); } } }
      : undefined,
  },
```
There is no `preview` block and no `configurePreviewServer` hook. The two Vite behaviours above (`preview.proxy` defaulting to `server.proxy`, and preview using `configurePreviewServer` only) come from Vite 5 documentation. `node_modules` is not vendored here, so they were not checked against the `vite` 5.4.21 source pinned in `package-lock.json`.

## Reproduction
None (no Node toolchain in this container). To confirm, with a regtest walletd unlocked:
`WALLETD_COOKIE_PATH=<datadir>/.cookie npm run build && WALLETD_COOKIE_PATH=<datadir>/.cookie npx vite preview`, then
`curl -s -X POST -H 'content-type: text/plain' -d '{"jsonrpc":"2.0","id":1,"method":"getinfo","params":{}}' http://localhost:4173/rpc`.
A JSON result, rather than a 403 or 404, confirms that the guard is missing under preview.

## Recommendations
Install the guard in preview as well (`configurePreviewServer`), or set `preview: { proxy: undefined }` explicitly. Better still, make the proxy refuse to start unless the dev server is running (`command === "serve"` in a `defineConfig(({command}) => ...)` factory). Also consider a method allow-list on the proxy.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
