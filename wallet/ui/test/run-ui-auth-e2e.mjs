// Runs the wallet UI authentication-flow end-to-end test (`npm run test:e2e-auth`).
// Covers three gates: onboarding (create a wallet), restore (import a recovery phrase) and unlock.
// Each gate needs a distinct wallet-daemon state, so for each one it starts a fresh specie-walletd
// (own datadir and port) against the already-running demo node, fronts it with a vite /rpc proxy,
// drives the flow with Puppeteer, then tears everything down.
// Requires the demo node running on 127.0.0.1:29591 with its cookie file. Uses walletd ports
// 18646-18648 and vite ports 1423-1425, so it can run alongside the funded-wallet e2e run.
// Environment: SPECIE_BUILD_DIR, NODE_ENDPOINT, NODE_COOKIE.
import { spawn, execSync } from "node:child_process";
import { rmSync, mkdirSync, existsSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { dirname, resolve } from "node:path";
import net from "node:net";
import puppeteer from "puppeteer";

const __dir = dirname(fileURLToPath(import.meta.url));
const UI_DIR = resolve(__dir, "..");
const ROOT = resolve(__dir, "../../..");
const BUILD_DIR = process.env.SPECIE_BUILD_DIR || `${ROOT}/build`;
const WALLETD = `${BUILD_DIR}/wallet/walletd/specie-walletd`;
const NODE_ENDPOINT = process.env.NODE_ENDPOINT || "127.0.0.1:29591";
const NODE_COOKIE = process.env.NODE_COOKIE || "/tmp/specie-demo-node/regtest/.cookie";
const DEMO_PASS = "specie-demo";
const RESTORE_PHRASE = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";

let fails = 0;
const ok = (m) => console.log(`  \x1b[32m✓\x1b[0m ${m}`);
import { mkdirSync as _mk } from "node:fs";
const ART = "/tmp/specie-e2e-artifacts"; _mk(ART, { recursive: true });
let dumpN = 0;
const dumpFail = (pg) => { if (!pg) return; const n = ++dumpN;
  pg.evaluate(() => document.body.innerText).then((t) => console.log(`    [body#${n}] ` + t.replace(/\s+/g, " ").slice(0, 700))).catch(() => {});
  pg.screenshot({ path: `${ART}/fail-${n}.png`, fullPage: true }).catch(() => {}); };
let curPage = null;
const bad = (m) => { console.log(`  \x1b[31m✗ ${m}\x1b[0m`); fails++; dumpFail(curPage); };
const wait = (ms) => new Promise((r) => setTimeout(r, ms));

const portUp = (p, host = "127.0.0.1") => new Promise((res) => {
  const s = net.createConnection(p, host);
  s.on("connect", () => { s.destroy(); res(true); });
  s.on("error", () => res(false));
});
async function waitPort(p, host = "127.0.0.1", tries = 160) { for (let i = 0; i < tries; i++) { if (await portUp(p, host)) return true; await wait(250); } return false; }
function freePort(p) { try { const pids = execSync(`lsof -nP -ti :${p} -sTCP:LISTEN 2>/dev/null || true`).toString().trim(); if (pids) execSync(`kill -9 ${pids.replace(/\n/g, " ")} 2>/dev/null || true`); } catch { } }

const bodyOf = (page) => page.evaluate(() => document.body.innerText);
const clickText = (page, t) => page.evaluate((x) => {
  const el = [...document.querySelectorAll("button")].find((e) => e.textContent.trim().toLowerCase().includes(x));
  if (el && !el.disabled) { el.click(); return true; } return false;
}, t.toLowerCase());
const setVal = (page, sel, val, idx = 0) => page.evaluate((s, v, i) => {
  const el = [...document.querySelectorAll(s)][i];
  if (!el) return false;
  const proto = el.tagName === "TEXTAREA" ? window.HTMLTextAreaElement.prototype : window.HTMLInputElement.prototype;
  Object.getOwnPropertyDescriptor(proto, "value").set.call(el, v);
  el.dispatchEvent(new Event("input", { bubbles: true }));
  return true;
}, sel, val, idx);

async function spawnWalletd({ datadir, port, locked }) {
  freePort(port);
  rmSync(datadir, { recursive: true, force: true });
  mkdirSync(`${datadir}/keys`, { recursive: true });
  const base = ["--chain=regtest", `--datadir=${datadir}`, `--rpcport=${port}`, `--node-endpoint=${NODE_ENDPOINT}`, `--node-cookie=${NODE_COOKIE}`];
  if (locked) {
    const pv = spawn(WALLETD, [...base, `--passphrase=${DEMO_PASS}`], { stdio: "ignore" });
    if (!(await waitPort(port))) throw new Error("provision walletd never listened");
    await wait(1500);
    pv.kill("SIGKILL"); await wait(600); freePort(port);
    rmSync(`${datadir}/.cookie`, { force: true });
    const wd = spawn(WALLETD, base, { stdio: "ignore" });
    if (!(await waitPort(port))) throw new Error("locked walletd never listened");
    return wd;
  }
  const wd = spawn(WALLETD, [...base, "--await-setup"], { stdio: "ignore" });
  if (!(await waitPort(port))) throw new Error("setup walletd never listened");
  return wd;
}

function spawnVite({ port, target, cookie }) {
  freePort(port);
  const env = { ...process.env, VITE_WALLETD_HTTP: "/rpc", WALLETD_COOKIE_PATH: cookie, WALLETD_TARGET: `http://${target}` };
  return spawn("npx", ["vite", "--port", String(port), "--strictPort"], { stdio: "ignore", env, cwd: UI_DIR });
}

const browser = await puppeteer.launch({ headless: true, args: ["--no-sandbox"] });

async function withState(label, opts, fn) {
  console.log(`\n[${label}]`);
  let wd, vite;
  const page = await browser.newPage();
  curPage = page;
  const errs = [];
  const logs = [];
  const appErr = (t) => !/404|favicon|Failed to load resource/i.test(t);
  page.on("pageerror", (e) => { if (appErr(e.message)) errs.push(e.message); });
  page.on("console", (m) => {
    logs.push(m.text());
    if (m.type() === "error" && appErr(m.text())) errs.push(m.text());
  });
  try {
    wd = await spawnWalletd(opts.walletd);
    vite = spawnVite({ port: opts.vitePort, target: `127.0.0.1:${opts.walletd.port}`, cookie: `${opts.walletd.datadir}/.cookie` });
    if (!(await waitPort(opts.vitePort, "localhost"))) throw new Error("vite never listened");
    await page.goto(`http://localhost:${opts.vitePort}`, { waitUntil: "networkidle0", timeout: 30000 });
    await wait(2000);
    await fn(page, errs, () => bodyOf(page), logs);
  } catch (e) {
    bad(`${label}: harness ${e.message}`);
  } finally {
    await page.close().catch(() => {});
    vite?.kill("SIGKILL"); wd?.kill("SIGKILL");
    freePort(opts.vitePort); freePort(opts.walletd.port);
    await wait(600);
  }
}

if (!existsSync(WALLETD)) { console.error(`walletd not built at ${WALLETD}`); process.exit(2); }
if (!existsSync(NODE_COOKIE)) { console.error(`demo node cookie not found at ${NODE_COOKIE} — is the node running?`); process.exit(2); }
if (!(await portUp(29591))) { console.error("demo node not listening on :18443 — start the demo stack first"); process.exit(2); }

console.log("UI AUTH e2e — fresh walletd per gate (real backend), node :18443");

await withState("Onboarding — create a new wallet", { walletd: { datadir: "/tmp/specie-e2e-setup", port: 18646 }, vitePort: 1423 }, async (page, errs, body, logs) => {
  if (!/welcome|create a new wallet/i.test(await body())) return bad("onboarding: not on the first-run screen (needs_setup)");
  ok("boots into first-run onboarding (needs_setup)");
  await clickText(page, "create a new wallet");
  await wait(700);
  await setVal(page, 'input[type="password"]', "e2e-passphrase", 0);
  await setVal(page, 'input[type="password"]', "e2e-passphrase", 1);
  await wait(300);
  await clickText(page, "create wallet");
  for (let i = 0; i < 30 && !/shown once|written it down/i.test(await body()) && !errs.length; i++) await wait(1000);
  if (errs.length) return bad(`onboarding: ${errs[0]}`);
  if (!/shown once|written it down/i.test(await body())) return bad("onboarding: no recovery phrase after create");
  ok("createwallet -> recovery phrase shown");

  const wordAt = await page.evaluate(() => {
    const m = {};
    for (const el of document.querySelectorAll(".word")) {
      const b = el.querySelector("b");
      m[parseInt(b.textContent.trim(), 10)] = el.textContent.replace(b.textContent, "").trim();
    }
    return m;
  });

  {
    const phrase = Object.keys(wordAt).map(Number).sort((a, b) => a - b).map((k) => wordAt[k]).join(" ");
    const leak = logs.find((l) => l.includes("e2e-passphrase") || (phrase.length > 40 && l.includes(phrase)));
    if (leak) bad(`SECRET LEAK: passphrase/mnemonic found in console -> ${leak.slice(0, 90)}…`);
    else ok("no passphrase or recovery phrase in the console (redaction holds end-to-end)");
  }

  await clickText(page, "written it down");
  await wait(500);
  if (!/confirm your backup/i.test(await body())) return bad("onboarding: no backup-confirmation step after the phrase");
  ok("phrase -> backup-confirmation step (can't skip past the phrase)");

  const positions = await page.evaluate(() =>
    [...document.querySelectorAll("label .k")]
      .map((s) => s.textContent.trim()).filter((t) => /^word #\d+/i.test(t))
      .map((t) => parseInt(t.replace(/\D+/g, ""), 10)));
  if (positions.length !== 3) return bad(`onboarding: expected 3 challenge words, got ${positions.length}`);

  for (let i = 0; i < positions.length; i++) await setVal(page, "label input", "wrongword", i);
  await wait(250);
  const gateOpenOnWrong = await page.evaluate(() =>
    [...document.querySelectorAll("button")].some((b) => /confirm.*open wallet/i.test(b.textContent) && !b.disabled));
  if (gateOpenOnWrong) return bad("verify: gate OPEN with wrong words (backup confirmation not enforced)");
  ok("verify: wrong words keep the open-wallet gate closed");

  for (let i = 0; i < positions.length; i++) await setVal(page, "label input", wordAt[positions[i]], i);
  await wait(250);
  await clickText(page, "confirm");
  for (let i = 0; i < 10 && !/set up your vault/i.test(await body()) && !errs.length; i++) await wait(1000);
  if (!/set up your vault/i.test(await body())) return bad("onboarding: backup confirmation did not reach the vault-setup step");
  ok("correct words -> vault-setup step");
  const vack = await page.$('input[type="checkbox"]'); if (vack) await vack.click();
  await wait(200);
  if (!(await clickText(page, "continue"))) return bad("onboarding: vault-setup Continue stayed disabled");
  await wait(600);
  if (!(await clickText(page, "open wallet"))) return bad("onboarding: learn card has no Open wallet button");
  for (let i = 0; i < 15 && !/spendable reserve|recent activity/i.test(await body()) && !errs.length; i++) await wait(1000);
  if (/spendable reserve|recent activity/i.test(await body())) ok("vault-setup + learn -> opened into the wallet (unlocked)");
  else bad("onboarding: did not open the wallet after the learn step");
});

await withState("Restore — import a recovery phrase", { walletd: { datadir: "/tmp/specie-e2e-restore", port: 18647 }, vitePort: 1424 }, async (page, errs, body) => {
  await clickText(page, "restore from backup");
  await wait(800);
  if (!/restore from backup/i.test(await body())) return bad("restore: did not reach the restore screen");
  ok("reached the restore screen");
  await setVal(page, "textarea", RESTORE_PHRASE);
  await setVal(page, 'input[type="password"]', "e2e-passphrase", 0);
  await setVal(page, 'input[type="password"]', "e2e-passphrase", 1);
  await wait(300);
  if (!(await clickText(page, "restore wallet"))) return bad("restore: the Restore button stayed disabled");
  for (let i = 0; i < 20 && !/only device/i.test(await body()) && !errs.length; i++) await wait(500);
  if (!/only device/i.test(await body())) return bad("restore: the sole-device acknowledgement was not revealed after the first refusal");
  ok("first attempt refused -> sole-device acknowledgement revealed");
  for (const cb of await page.$$('input[type="checkbox"]')) await cb.click();
  await wait(300);
  if (!(await clickText(page, "confirm & restore"))) return bad("restore: Confirm & restore stayed disabled (ack not registered)");
  for (let i = 0; i < 300 && !/wallet restored/i.test(await body()) && !errs.length; i++) await wait(1000);
  if (errs.length) return bad(`restore: ${errs[0]}`);
  if (!/wallet restored/i.test(await body())) return bad("restore: did not reach the restored state");
  ok("importmnemonic + rescan -> wallet restored");
  await clickText(page, "open wallet");
  await wait(1500);
  if (/spendable reserve|recent activity/i.test(await body())) ok("opened into the wallet");
});

await withState("Unlock — locked wallet", { walletd: { datadir: "/tmp/specie-e2e-lock", port: 18648, locked: true }, vitePort: 1425 }, async (page, errs, body) => {
  if (!/wallet locked|enter your passphrase/i.test(await body())) return bad("unlock: not on the lock screen (getinfo.locked)");
  ok("boots LOCKED (getinfo.locked)");
  await setVal(page, 'input[type="password"]', DEMO_PASS, 0);
  await wait(200);
  await clickText(page, "unlock");
  for (let i = 0; i < 15 && !/spendable reserve|recent activity/i.test(await body()) && !errs.length; i++) await wait(1000);
  if (errs.length) return bad(`unlock: ${errs[0]}`);
  if (/spendable reserve|recent activity/i.test(await body())) ok("walletunlock -> opened the wallet");
  else bad("unlock: did not unlock");
});

await browser.close();
console.log(`\n${fails === 0 ? "\x1b[32mUI AUTH E2E PASSED\x1b[0m" : `\x1b[31mUI AUTH E2E: ${fails} failure(s)\x1b[0m`}`);
process.exit(fails === 0 ? 0 : 1);
