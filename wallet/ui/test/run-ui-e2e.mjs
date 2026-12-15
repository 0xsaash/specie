// Runner for the wallet UI end-to-end test against the real stack (`npm run test:e2e`).
// Starts a vite dev server wired to the real walletd (VITE_WALLETD_HTTP=/rpc plus a
// cookie-injecting proxy), runs test/ui-e2e.mjs against it, then stops the server.
// Requires the demo stack (node and walletd, unlocked and funded) to be running.
// Environment: UI_PORT, WALLETD_COOKIE_PATH, WALLETD_TARGET (defaults point at the demo wallet).
import { spawn } from "node:child_process";
import net from "node:net";
import { existsSync } from "node:fs";

const PORT = Number(process.env.UI_PORT || 1422);
const BASE = `http://localhost:${PORT}`;
const COOKIE = process.env.WALLETD_COOKIE_PATH || "/tmp/specie-demo-wallet/.cookie";
const TARGET = process.env.WALLETD_TARGET || "http://127.0.0.1:18645";
const wait = (ms) => new Promise((r) => setTimeout(r, ms));
const portUp = (p) => new Promise((res) => { const s = net.createConnection(p, "localhost"); s.on("connect", () => { s.destroy(); res(true); }); s.on("error", () => res(false)); });

if (!existsSync(COOKIE)) { console.error(`walletd cookie not found at ${COOKIE} — is the demo stack running?`); process.exit(2); }

const env = { ...process.env, VITE_WALLETD_HTTP: "/rpc", WALLETD_COOKIE_PATH: COOKIE, WALLETD_TARGET: TARGET };
const vite = spawn("npx", ["vite", "--port", String(PORT), "--strictPort"], { stdio: "ignore", env });
let up = false;
for (let i = 0; i < 60 && !up; i++) { up = await portUp(PORT); if (!up) await wait(250); }
if (!up) { console.error("vite failed to start"); vite.kill("SIGKILL"); process.exit(1); }

const smoke = spawn("node", ["test/ui-e2e.mjs"], { stdio: "inherit", env: { ...env, BASE } });
const code = await new Promise((r) => smoke.on("exit", r));
vite.kill("SIGKILL");
process.exit(code ?? 1);
