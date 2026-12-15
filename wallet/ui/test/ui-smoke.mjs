// Puppeteer smoke test of the wallet UI in fixture mode (no Tauri, no walletd).
// The app uses its development transport backed by a walletd fixture. The test catches UI-side
// regressions: screens that crash on current response shapes, missing elements, uncaught errors,
// and the core Send and Bridge-lock flows.
// The app first shows onboarding (gated by localStorage); the test completes it, then the shell
// and screens render.
// Usage: BASE=http://localhost:1421 node test/ui-smoke.mjs
import puppeteer from "puppeteer";

const BASE = process.env.BASE || "http://localhost:1421";
const SCREENS = ["balance", "send", "bridge", "receive", "history", "utxos", "consolidate", "settings"];
let fails = 0;
const ok = (m) => console.log(`  \x1b[32m✓\x1b[0m ${m}`);
const bad = (m) => { console.log(`  \x1b[31m✗ ${m}\x1b[0m`); fails++; };

const browser = await puppeteer.launch({ headless: true, args: ["--no-sandbox"] });
const page = await browser.newPage();

const errors = [];
const isAppError = (t) => !/404|Failed to load resource|favicon/i.test(t);
page.on("pageerror", (e) => { if (isAppError(e.message)) errors.push("pageerror: " + e.message); });
page.on("console", (m) => { if (m.type() === "error" && isAppError(m.text())) errors.push("console.error: " + m.text()); });

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const LABEL = { balance: "Balance", send: "Send", bridge: "Bridge", receive: "Receive", history: "History", utxos: "UTXOs", consolidate: "Consolidate", settings: "Settings" };
async function load(hash) {
  errors.length = 0;
  const clicked = await page.evaluate((label) => {
    const b = [...document.querySelectorAll("button")].find((e) => e.textContent.trim() === label);
    if (b) { b.click(); return true; } return false;
  }, LABEL[hash] || hash);
  if (!clicked) { await page.goto(`${BASE}/#${hash}`, { waitUntil: "networkidle0", timeout: 20000 }); }
  await sleep(500);
}
const bodyText = () => page.evaluate(() => document.body.innerText);
const clickPrimaryFull = () => page.evaluate(() => {
  const btns = [...document.querySelectorAll("button.btn.primary.btn-full, button.btn.primary")];
  const b = btns.find((x) => !x.disabled);
  if (b) { b.click(); return b.textContent.trim(); } return null;
});
const clickText = (text) => page.evaluate((t) => {
  const el = [...document.querySelectorAll("button")].find((e) => e.textContent.trim().toLowerCase().includes(t));
  if (el && !el.disabled) { el.click(); return true; } return false;
}, text.toLowerCase());

async function completeOnboarding() {
  await page.goto(BASE, { waitUntil: "networkidle0", timeout: 20000 });
  await sleep(500);
  for (let i = 0; i < 6; i++) {
    const t = await bodyText();
    if (!/recovery phrase|step 1 of 2|step 2 of|generating|create your wallet|set a passphrase/i.test(t)) return true;
    const clicked = await clickPrimaryFull();
    await sleep(700);
    if (!clicked) break;
  }
  const t = await bodyText();
  return !/recovery phrase|step 1 of 2/i.test(t);
}

try {
  console.log(`UI smoke @ ${BASE} (fixture mode)`);

  console.log("\n[0] onboarding");
  (await completeOnboarding()) ? ok("completed onboarding -> Shell") : bad("stuck in onboarding");

  console.log("\n[1] every screen renders (no crash, no console error)");
  for (const s of SCREENS) {
    await load(s);
    const txt = await bodyText();
    if (errors.length) bad(`${s}: ${errors[0]}`);
    else if (txt.length < 40) bad(`${s}: body too short`);
    else ok(`${s}`);
  }

  console.log("\n[2] chrome");
  await load("balance");
  const bt = await bodyText();
  bt.includes("Specie") ? ok("wordmark 'Specie'") : bad("wordmark missing");
  /reserve/i.test(bt) ? ok("'Reserve' tagline") : bad("tagline missing");

  console.log("\n[3] Send flow (fill + submit, no crash)");
  await load("send");
  const inputs = await page.$$("input");
  if (inputs.length >= 2) {
    await inputs[0].click({ clickCount: 3 });
    await inputs[0].type("rspc1qgur2en0m0a5a3wz85uperlgfqly2mtac086jpn6tdg4weufgctctp2zt9r27rfx222mscr9p3rpc98ff6a");
    await inputs[1].click({ clickCount: 3 }); await inputs[1].type("1");
    await sleep(300);
    const clicked = (await clickText("review")) || (await clickText("send")) || (await clickText("continue")) || (await clickPrimaryFull());
    await sleep(500);
    if (errors.length) bad(`send: ${errors[0]}`);
    else clicked ? ok("send form submitted, no crash") : bad("send: no submit button");
  } else bad(`send: expected >=2 inputs, got ${inputs.length}`);

  console.log("\n[4] Bridge-out (lock)");
  await load("bridge");
  const brt = await bodyText();
  /lock/i.test(brt) ? ok("uses 'lock' language") : bad("no 'lock' language");
  /\bburn\b/i.test(brt) ? bad("still says 'burn'") : ok("no 'burn' text");
  errors.length ? bad(`bridge: ${errors[0]}`) : ok("renders clean");

  console.log("\n[5] Settings vault panel");
  await load("settings");
  const st = await bodyText();
  /binding vault/i.test(st) ? ok("Binding vault panel") : bad("vault panel missing");
  /backup location/i.test(st) ? ok("backup location control") : bad("backup location missing");
} catch (e) {
  bad("harness error: " + e.message);
} finally {
  await browser.close();
}

console.log(`\n${fails === 0 ? "\x1b[32mUI SMOKE PASSED\x1b[0m" : `\x1b[31mUI SMOKE: ${fails} failure(s)\x1b[0m`}`);
process.exit(fails === 0 ? 0 : 1);
