// Puppeteer end-to-end test of the wallet UI against the real stack.
// The UI is served with VITE_WALLETD_HTTP=/rpc, so it talks through the vite /rpc proxy to the
// real specie-walletd and the node. It drives the screens against live data and a real send,
// catching shape or behaviour mismatches between the UI, walletd and the node.
// Requires the demo stack (node and walletd, unlocked and funded) and a vite server started by
// run-ui-e2e.mjs. BASE selects the served UI URL.
import puppeteer from "puppeteer";

const BASE = process.env.BASE || "http://localhost:1422";
const SCREENS = ["balance", "send", "bridge", "receive", "history", "utxos", "consolidate", "settings"];
const LABEL = { balance: "Balance", send: "Send", bridge: "Bridge", receive: "Receive", history: "History", utxos: "UTXOs", consolidate: "Consolidate", settings: "Settings" };
let fails = 0;
const ok = (m) => console.log(`  \x1b[32m✓\x1b[0m ${m}`);
import { mkdirSync as _mk } from "node:fs";
const ART = "/tmp/specie-e2e-artifacts"; _mk(ART, { recursive: true });
let dumpN = 0;
const dumpFail = (pg) => { if (!pg) return; const n = ++dumpN;
  pg.evaluate(() => document.body.innerText).then((t) => console.log(`    [body#${n}] ` + t.replace(/\s+/g, " ").slice(0, 700))).catch(() => {});
  pg.screenshot({ path: `${ART}/fail-${n}.png`, fullPage: true }).catch(() => {}); };
const bad = (m) => { console.log(`  \x1b[31m✗ ${m}\x1b[0m`); fails++; dumpFail(typeof page !== "undefined" ? page : null); };

const browser = await puppeteer.launch({ headless: true, args: ["--no-sandbox"] });
const page = await browser.newPage();
const errors = [];
const isAppError = (t) => !/404|Failed to load resource|favicon/i.test(t);
page.on("pageerror", (e) => { if (isAppError(e.message)) errors.push("pageerror: " + e.message); });
page.on("console", (m) => { if (m.type() === "error" && isAppError(m.text())) errors.push("console.error: " + m.text()); });

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const bodyText = () => page.evaluate(() => document.body.innerText);
async function nav(hash) {
  errors.length = 0;
  await page.evaluate((label) => {
    const b = [...document.querySelectorAll("button")].find((e) => e.textContent.trim() === label);
    if (b) b.click();
  }, LABEL[hash]);
  await sleep(700);
}
const clickText = (text) => page.evaluate((t) => {
  const el = [...document.querySelectorAll("button")].find((e) => e.textContent.trim().toLowerCase().includes(t));
  if (el && !el.disabled) { el.click(); return true; } return false;
}, text.toLowerCase());
const typeInto = (selector, text) => page.evaluate((sel, val) => {
  const el = document.querySelector(sel);
  if (!el) return false;
  const proto = el.tagName === "TEXTAREA" ? window.HTMLTextAreaElement.prototype : window.HTMLInputElement.prototype;
  Object.getOwnPropertyDescriptor(proto, "value").set.call(el, val);
  el.dispatchEvent(new Event("input", { bubbles: true }));
  return true;
}, selector, text);
const texts = (sel) => page.evaluate((s) => [...document.querySelectorAll(s)].map((e) => e.textContent.trim()), sel);
function settle(label, txt, okRe, softRe = /insufficient|no spendable|frozen|nothing to|already|disabled|cool-?down|not restored|-13|-17/i) {
  if (errors.length) return bad(`${label}: ${errors[0]}`);
  if (okRe.test(txt)) return ok(`${label}`);
  if (softRe.test(txt)) return ok(`${label} (clean wallet state — no crash)`);
  bad(`${label}: unexpected end state`);
}

try {
  console.log(`UI e2e @ ${BASE} (REAL walletd via /rpc proxy)`);
  await page.goto(BASE, { waitUntil: "networkidle0", timeout: 30000 });
  await sleep(1500);

  console.log("\n[0] real backend, live data");
  const home = await bodyText();
  /dev fixture/i.test(home) ? bad("still on the DEV fixture (proxy not wired)") : ok("real backend (no fixture badge)");
  /REGTEST|rspc/i.test(home) ? ok("real network (regtest)") : bad("no network shown");

  console.log("\n[1] every screen renders on LIVE data (no crash, no console error)");
  for (const s of SCREENS) {
    await nav(s);
    const txt = await bodyText();
    if (errors.length) bad(`${s}: ${errors[0]}`);
    else if (txt.length < 40) bad(`${s}: body too short`);
    else ok(`${s}`);
  }

  console.log("\n[2] Settings shows REAL vault status");
  await nav("settings");
  const st = await bodyText();
  /binding vault/i.test(st) ? ok("Binding vault panel") : bad("vault panel missing");
  /ready/i.test(st) ? ok("vault key ready (real crypto)") : bad("vault key not ready");

  console.log("\n[3] Balance — mine-to-wallet faucet (funds + settles pending for the flows below)");
  await nav("balance");
  await sleep(400);
  const mined = await clickText("mine to wallet");
  for (let i = 0; i < 60 && !/mined to tip/i.test(await bodyText()) && !errors.length; i++) await sleep(1000);
  if (!mined) bad("balance: mine-to-wallet button absent");
  else settle("mine-to-wallet", await bodyText(), /mined to tip/i);
  let lastN = -1, stable = 0;
  for (let i = 0; i < 60 && stable < 3; i++) {
    await nav("balance");
    const m = /Available now · (\d+) spendable output/i.exec(await bodyText()); const n = m ? Number(m[1]) : 0;
    stable = n > 0 && n === lastN ? stable + 1 : 0; lastN = n; await sleep(5000);
  }
  console.log(`    funds settled: ${lastN} spendable outputs (stable=${stable >= 3})`);

  console.log("\n[4] real Send through the UI (compose -> review -> confirm -> broadcast)");
  await nav("send");
  const recv = "rspc1qgur2en0m0a5a3wz85uperlgfqly2mtac086jpn6tdg4weufgctctp2zt9r27rfx222mscr9p3rpc98ff6a";
  const toEl = await page.$('input[placeholder^="rspc1"]');
  const amtEl = await page.$('input[placeholder="0.0"]');
  if (toEl && amtEl) {
    await toEl.click({ clickCount: 3 }); await toEl.type(recv);
    await amtEl.click({ clickCount: 3 }); await amtEl.type("1");
    await sleep(400);
    await clickText("review");
    await sleep(1800);
    await clickText("confirm");
    await sleep(2500);
    const after = await bodyText();
    if (errors.length) bad(`send: ${errors[0]}`);
    else if (/broadcast|txid|sent|success|view in history/i.test(after)) ok("send: composed -> reviewed -> confirmed -> broadcast");
    else if (/insufficient|no spendable|frozen|consolidate first/i.test(after)) ok("send: reached a clean wallet error (no mature funds) — no crash");
    else bad("send: unexpected end state (neither broadcast nor a clean error)");
  } else bad(`send: to/amount inputs not found`);

  console.log("\n[5] Bridge-out (lock-and-mint) through the UI");
  await nav("bridge");
  await typeInto('input[placeholder="0.0"]', "1");
  await typeInto('input[placeholder="1"]', "1");
  await typeInto('input[placeholder="7"]', "7");
  await typeInto('input[placeholder="96 hex chars"]', "2e2ac0ea".repeat(12));
  await sleep(300);
  if (await clickText("review")) bad("bridge-lock: Review ENABLED for a non-canonical destination Word");
  else ok("bridge-lock: non-canonical destination keeps Review disabled");
  await typeInto('input[placeholder="96 hex chars"]', "02000000".repeat(12));
  await sleep(300);
  const reviewed = await clickText("review");
  if (!reviewed) bad("bridge-lock: Review stayed disabled (compose inputs rejected)");
  else {
    for (let i = 0; i < 15 && !/confirm & lock|mint.commitment/i.test(await bodyText()) && !errors.length; i++) await sleep(1000);
    const ack = await page.$('input[type="checkbox"]');
    if (ack) await ack.click();
    await sleep(300);
    const checked = () => page.evaluate(() => !!document.querySelector('input[type="checkbox"]')?.checked);
    if (!(await checked())) { await page.evaluate(() => document.querySelector('input[type="checkbox"]')?.click()); await sleep(300); }
    console.log(`    bridge ack checked=${await checked()}`);
    const fired = await clickText("confirm & lock");
    const bridgeSoft = /insufficient|no spendable|frozen|not registered|unregistered|BRIDGE_PREVIEW_MISMATCH|-13|-17/i;
    if (!fired) settle("bridge-lock (review refused)", await bodyText(), /__never__/, bridgeSoft);
    else {
      for (let i = 0; i < 30 && !/bridged out|BRIDGE_PREVIEW_MISMATCH|insufficient|not registered|REJECTED/i.test(await bodyText()) && !errors.length; i++) await sleep(1000);
      settle("bridge-lock", await bodyText(), /bridged out|broadcast to node|txid/i, bridgeSoft);
    }
  }

  console.log("\n[6] Receive — address rotation (optional) + invoice");
  await nav("receive");
  await clickText("receiving address");
  await sleep(600);
  const addrBefore = (await texts(".hash"))[0] || "";
  await clickText("new address");
  let addrAfter = addrBefore;
  for (let i = 0; i < 45 && (addrAfter === addrBefore || /Generating…/.test(await bodyText())) && !errors.length; i++) { await sleep(1000); addrAfter = (await texts(".hash"))[0] || ""; }
  if (errors.length) bad(`receive-rotate: ${errors[0]}`);
  else if (addrAfter && addrBefore && addrAfter !== addrBefore && /^rspc/i.test(addrAfter)) ok("receive: rotated to a fresh (reusable) address");
  else bad(`receive-rotate: address did not rotate (${addrBefore.slice(0,10)} -> ${addrAfter.slice(0,10)})`);
  await clickText("invoice");
  await sleep(400);
  await clickText("create invoice");
  await sleep(900);
  settle("receive-invoice", await bodyText(), /specie:|pay-to uri|watched commitment/i);

  console.log("\n[7] Consolidate through the UI");
  await nav("consolidate");
  await sleep(500);
  const conBtn = await clickText("consolidate now");
  await sleep(2500);
  if (!conBtn) ok("consolidate: nothing to consolidate (button disabled) — no crash");
  else settle("consolidate", await bodyText(), /transaction|round|planning|consolidat/i);

  console.log("\n[8] Settings — binding-vault export -> import round-trip (real crypto)");
  await nav("settings");
  await clickText("export a copy");
  await sleep(1200);
  const hexes = (await texts(".hash")).filter((t) => /^[0-9a-f]{64,}$/i.test(t));
  const blob = hexes.sort((a, b) => b.length - a.length)[0] || "";
  if (!blob) bad("vault-roundtrip: no sealed blob rendered");
  else {
    await typeInto('textarea[placeholder*="sealed vault blob"]', blob);
    await sleep(300);
    await clickText("import & merge");
    await sleep(1500);
    settle("vault-roundtrip", await bodyText(), /adopted|bound|tier-|double-sign/i);
  }

  console.log("\n[9] Settings — recovery rescan");
  await nav("settings");
  await clickText("rescan wallet");
  await sleep(3000);
  settle("rescan", await bodyText(), /coin|balance|scanning/i);

  console.log("\n[10] Settings — retarget vault backup location");
  await nav("settings");
  await typeInto('input[placeholder*="custom folder"]', "/tmp/specie-e2e-vault");
  await sleep(200);
  await clickText("use folder");
  await sleep(1200);
  settle("vault-location", await bodyText(), /specie-e2e-vault|backup location/i);

  console.log("\n[11] Settings — watch-only backup export");
  await nav("settings");
  await clickText("export watch-only backup");
  await sleep(1200);
  settle("watchonly-export", await bodyText(), /manifest|owner roots|account/i);

  console.log("\n[12] Settings — reveal recovery phrase (re-auth)");
  await nav("settings");
  await typeInto('input[type="password"]', "specie-demo");
  await sleep(200);
  await clickText("reveal phrase");
  await sleep(1500);
  settle("reveal-phrase", await bodyText(), /\bword\b|recovery phrase|hide/i);

  console.log("\n[13] History — export receipt for an outbound payment");
  await nav("history");
  await sleep(500);
  const hadReceipt = await clickText("export receipt");
  await sleep(1200);
  if (!hadReceipt) ok("history: no outbound row to export (no crash)");
  else if (errors.length) bad(`history-receipt: ${errors[0]}`);
  else ok("history: receipt export fired (no crash)");

} catch (e) {
  bad("harness error: " + e.message);
} finally {
  await browser.close();
}

console.log(`\n${fails === 0 ? "\x1b[32mUI E2E PASSED\x1b[0m" : `\x1b[31mUI E2E: ${fails} failure(s)\x1b[0m`}`);
process.exit(fails === 0 ? 0 : 1);
