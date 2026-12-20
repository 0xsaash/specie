// Amount, ticker, and string formatting helpers for the wallet UI.
// One coin is UNITS (1e6) base units. Because the minimum spendable output is 0.021 coins,
// primary display rounds down to 3 decimals (coins / splitAmount), never showing more than is held, while coinsExact shows
// full 6-decimal precision for fees and tooltips. coinsPlain and toUnits form the strict
// input round-trip used by amount fields and invoice prefills.

export const UNITS = 1_000_000;

type NetworkKind = "mainnet" | "testnet" | "regtest";

// One mapping for every network display. Anything unrecognised, including a network not yet
// reported, is treated as mainnet so the ticker and the label never disagree.
function networkKind(network?: string): NetworkKind {
  const n = (network ?? "").trim().toLowerCase();
  if (n === "testnet" || n === "test" || n === "tspc") return "testnet";
  if (n === "regtest" || n === "rspc") return "regtest";
  return "mainnet";
}

/** Network-aware currency ticker: SPC (mainnet), tSPC (testnet), rSPC (regtest). */
export function ticker(network?: string): string {
  return { mainnet: "SPC", testnet: "tSPC", regtest: "rSPC" }[networkKind(network)];
}

/** Human-friendly network label for status pills and summaries. */
export function networkLabel(network?: string): string {
  return { mainnet: "Mainnet", testnet: "Testnet", regtest: "Regtest" }[networkKind(network)];
}

/** Exact 6-decimal grouped coin string for fee breakdowns and hover tooltips. */
export function coinsExact(units: number): string {
  const neg = units < 0;
  const a = Math.abs(units);
  const whole = Math.floor(a / UNITS);
  const frac = a % UNITS;
  const base = frac
    ? `${whole.toLocaleString()}.${String(frac).padStart(6, "0").replace(/0+$/, "")}`
    : whole.toLocaleString();
  return neg ? `−${base}` : base;
}

/** Formats units for primary display (at most 3 decimals, rounded down, trailing zeros trimmed). */
export function coins(units: number): string {
  const neg = units < 0;
  const a = Math.abs(units);
  if (a > 0 && a < 1000) return neg ? "−<0.001" : "<0.001";
  const roundedMilli = Math.floor(a / 1000);
  const whole = Math.floor(roundedMilli / 1000);
  const frac = roundedMilli % 1000;
  const base = frac
    ? `${whole.toLocaleString()}.${String(frac).padStart(3, "0").replace(/0+$/, "")}`
    : whole.toLocaleString();
  return neg ? `−${base}` : base;
}

/** Formats units as a decimal coin string without grouping, the form toUnits round-trips. */
export function coinsPlain(units: number): string {
  const whole = Math.floor(units / UNITS);
  const frac = units % UNITS;
  if (!frac) return String(whole);
  return `${whole}.${String(frac).padStart(6, "0").replace(/0+$/, "")}`;
}

/** Parses plain decimal coins (at most 6 decimals) to units; returns NaN for anything else. */
export function toUnits(coinsStr: string): number {
  const s = coinsStr.trim();
  // Strict on purpose: lenient parsing would read a grouped "1,234" as 1, a 1000x underpayment.
  if (!/^\d+(\.\d{1,6})?$/.test(s)) return NaN;
  const n = Number(s);
  return Number.isFinite(n) ? Math.round(n * UNITS) : NaN;
}

export function shortHash(h: string, n = 8): string {
  return h.length > 2 * n ? `${h.slice(0, n)}…${h.slice(-n)}` : h;
}

/** Splits a hero balance into whole part and up to 3 significant decimal digits (no trailing zeros). */
export function splitAmount(units: number): { whole: string; frac: string; zeros: string } {
  const a = Math.abs(units);
  const roundedMilli = Math.floor(a / 1000);
  const whole = Math.floor(roundedMilli / 1000).toLocaleString();
  const frac = String(roundedMilli % 1000).padStart(3, "0").replace(/0+$/, "");
  return { whole, frac, zeros: "" };
}

/** Formats unix seconds as local MM-DD for activity rows. */
export function monthDay(epochSecs: number): string {
  const d = new Date(epochSecs * 1000);
  return `${String(d.getMonth() + 1).padStart(2, "0")}-${String(d.getDate()).padStart(2, "0")}`;
}
