// Self-contained runner for the wallet UI smoke test (`npm run test:ui`).
// Starts a dedicated vite dev server, runs test/ui-smoke.mjs against it in fixture mode
// (no walletd or node needed), then stops the server.
import { spawn } from "node:child_process";
import net from "node:net";

const PORT = 1421;
const BASE = `http://localhost:${PORT}`;
const wait = (ms) => new Promise((r) => setTimeout(r, ms));
const portUp = () => new Promise((res) => {
  const s = net.createConnection(PORT, "localhost");
  s.on("connect", () => { s.destroy(); res(true); });
  s.on("error", () => res(false));
});

// Own process group, so stopping it also stops the vite server npx starts.
const vite = spawn("npx", ["vite", "--port", String(PORT), "--strictPort"], { stdio: "ignore", detached: true });
const stopVite = () => { try { process.kill(-vite.pid, "SIGKILL"); } catch {} };
let up = false;
for (let i = 0; i < 60 && !up; i++) { up = await portUp(); if (!up) await wait(250); }
if (!up) { console.error("vite failed to start"); stopVite(); process.exit(1); }

const smoke = spawn("node", ["test/ui-smoke.mjs"], { stdio: "inherit", env: { ...process.env, BASE } });
const code = await new Promise((r) => smoke.on("exit", r));
stopVite();
process.exit(code ?? 1);
