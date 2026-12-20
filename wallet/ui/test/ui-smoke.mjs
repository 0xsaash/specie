// Puppeteer smoke test of the wallet UI in fixture mode (no Tauri, no walletd).
// The app uses its development transport backed by a walletd fixture. The test catches UI-side
// regressions: screens that crash on current response shapes, missing elements, uncaught errors,
// and the core Send and Bridge-lock forms.
// The app first shows onboarding (gated by localStorage). The test checks the welcome screen, marks
// onboarding done, and then loads each screen with a full page load so it cannot read a stale one.
// Usage: BASE=http://localhost:1421 node test/ui-smoke.mjs
import puppeteer from "puppeteer";

const BASE = process.env.BASE || "http://localhost:1421";
const TITLES = {
  send: "Send",
  receive: "Receive",
  history: "Activity",
  bridge: "Bridge",
  settings: "Settings",
  utxos: "Coins",
  consolidate: "Combine coins",
};
const ONBOARDING = /welcome|set a passphrase|recovery phrase length|step \d of \d/i;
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
// The app reads the hash only at startup, so each screen gets its own full page load.
async function load(view) {
  errors.length = 0;
  await page.goto(`${BASE}/?view=${view}#${view}`, { waitUntil: "networkidle0", timeout: 20000 });
  await sleep(500);
}
const bodyText = () => page.evaluate(() => document.body.innerText);
const screenTitle = () => page.evaluate(() => document.querySelector("h1.screen-title")?.textContent?.trim() ?? "");
const clickButton = (text) => page.evaluate((t) => {
  const el = [...document.querySelectorAll("button")].find((e) => e.textContent.trim() === t);
  if (el && !el.disabled) { el.click(); return true; } return false;
}, text);

try {
  console.log(`UI smoke @ ${BASE} (fixture mode)`);

  console.log("\n[0] onboarding");
  await page.goto(BASE, { waitUntil: "networkidle0", timeout: 20000 });
  await page.evaluate(() => localStorage.clear());
  await page.reload({ waitUntil: "networkidle0" });
  await sleep(500);
  const welcome = await bodyText();
  /create a new wallet/i.test(welcome) && /restore wallet/i.test(welcome)
    ? ok("welcome offers create and restore")
    : bad("welcome screen missing create or restore");
  (await clickButton("Create a new wallet")) && /set a passphrase/i.test(await bodyText())
    ? ok("create leads to the passphrase step")
    : bad("create does not reach the passphrase step");
  await page.evaluate(() => localStorage.setItem("specie_dev_onboarded", "1"));

  console.log("\n[1] every screen renders (no crash, no console error)");
  await load("balance");
  const home = await bodyText();
  if (errors.length) bad(`balance: ${errors[0]}`);
  else if (ONBOARDING.test(home)) bad("balance: still on onboarding");
  else if (!/available balance/i.test(home)) bad("balance: no available balance");
  else ok("balance");
  for (const [view, title] of Object.entries(TITLES)) {
    await load(view);
    const got = await screenTitle();
    if (errors.length) bad(`${view}: ${errors[0]}`);
    else if (got !== title) bad(`${view}: title '${got}', expected '${title}'`);
    else ok(view);
  }

  console.log("\n[2] chrome");
  await load("balance");
  const sidebar = await page.evaluate(() => document.querySelector("aside.sidebar")?.innerText ?? "");
  sidebar.includes("Specie") ? ok("wordmark 'Specie'") : bad("wordmark missing");
  ["Home", "Send", "Receive", "Activity", "Bridge", "Settings"].every((n) => sidebar.includes(n))
    ? ok("six navigation items")
    : bad("navigation items missing");

  console.log("\n[3] Send flow (fill + review, no crash)");
  await load("send");
  const to = await page.$('input[placeholder^="rspc1"]');
  const amount = await page.$('input[inputmode="decimal"]');
  if (to && amount) {
    await to.type("rspc1qgur2en0m0a5a3wz85uperlgfqly2mtac086jpn6tdg4weufgctctp2zt9r27rfx222mscr9p3rpc98ff6a");
    await amount.type("1");
    await sleep(300);
    const clicked = await clickButton("Review");
    await sleep(800);
    if (errors.length) bad(`send: ${errors[0]}`);
    else clicked ? ok("send form reviewed, no crash") : bad("send: Review button missing or disabled");
  } else bad("send: address or amount field missing");

  console.log("\n[4] Bridge-out (lock)");
  await load("bridge");
  const brt = await bodyText();
  /\block/i.test(brt) ? ok("uses 'lock' language") : bad("no 'lock' language");
  // A burn proof from the spend layer is the real redemption path; only that use is allowed.
  /\bburn(?!\s+proof)/i.test(brt) ? bad("describes the lock as a burn") : ok("no 'burn' except 'burn proof'");
  errors.length ? bad(`bridge: ${errors[0]}`) : ok("renders clean");

  console.log("\n[5] Settings backup tab");
  await load("settings");
  const st = await bodyText();
  /automatic backup/i.test(st) ? ok("automatic backup panel") : bad("automatic backup panel missing");
  /backup folder/i.test(st) ? ok("backup folder control") : bad("backup folder missing");
} catch (e) {
  bad("harness error: " + e.message);
} finally {
  await browser.close();
}

console.log(`\n${fails === 0 ? "\x1b[32mUI SMOKE PASSED\x1b[0m" : `\x1b[31mUI SMOKE: ${fails} failure(s)\x1b[0m`}`);
process.exit(fails === 0 ? 0 : 1);
