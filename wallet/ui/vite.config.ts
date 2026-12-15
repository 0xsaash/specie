import { defineConfig } from "vitest/config";
import react from "@vitejs/plugin-react";
import { readFileSync } from "node:fs";
import { randomBytes } from "node:crypto";
import type { Connect, PluginOption } from "vite";

// Vite and Vitest configuration for the wallet UI.
// `npm run dev` serves the fixture-driven demo in a browser with no Tauri needed; `npm run tauri dev`
// wraps the same build in the desktop shell.
//
// When WALLETD_COOKIE_PATH is set (the end-to-end UI runner), the dev server exposes a same-origin
// /rpc endpoint that forwards JSON-RPC to the real specie-walletd using cookie (Basic) auth, so a
// browser can drive the UI against a real walletd and node. Without it there is no proxy.
//
// The proxy is guarded by a per-run session token, injected into the client bundle and required in
// the X-Specie-Session header, so a cross-origin page cannot drive walletd through it.
const cookiePath = process.env.WALLETD_COOKIE_PATH;
const walletdTarget = process.env.WALLETD_TARGET ?? "http://127.0.0.1:18645";

// Minted only when the proxy is active. A cross-origin page can neither read this token nor
// set the custom header (the preflight is refused), which is what blocks CSRF.
const sessionToken = cookiePath ? randomBytes(24).toString("hex") : "";

const rpcGuard = (): PluginOption => ({
  name: "specie-rpc-csrf-guard",
  configureServer(server) {
    if (!sessionToken) return;
    const guard: Connect.NextHandleFunction = (req, res, next) => {
      if (!req.url || !req.url.startsWith("/rpc")) return next();
      if (req.headers["x-specie-session"] !== sessionToken) {
        res.statusCode = 403;
        res.end('{"error":{"code":-32001,"message":"bad or missing session token"}}');
        return;
      }
      next();
    };
    server.middlewares.use(guard);
  },
});

export default defineConfig({
  plugins: [react(), rpcGuard()],
  define: { "import.meta.env.VITE_WALLETD_HTTP_TOKEN": JSON.stringify(sessionToken) },
  clearScreen: false,
  test: {
    environment: "jsdom",
    globals: true,
    include: ["src/**/*.test.{ts,tsx}"],
    setupFiles: ["test/vitest.setup.ts"],
  },
  server: {
    port: 1420,
    strictPort: true,
    proxy: cookiePath
      ? {
          "/rpc": {
            target: walletdTarget,
            changeOrigin: true,
            rewrite: () => "/",
            configure: (proxy) => {
              proxy.on("proxyReq", (proxyReq) => {
                try {
                  const cookie = readFileSync(cookiePath, "utf8").trim();
                  proxyReq.setHeader("Authorization", "Basic " + Buffer.from(cookie).toString("base64"));
                } catch {
                }
              });
            },
          },
        }
      : undefined,
  },
});
