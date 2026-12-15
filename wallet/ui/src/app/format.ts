// Amount and string formatting helpers for the wallet UI.
// One coin is UNITS (1e6) base units. coins is for display; coinsPlain and toUnits form the
// strict input round-trip used by amount fields.

export const UNITS = 1_000_000;

/** Formats units as a locale-grouped decimal coin string for display only, never for input. */
export function coins(units: number): string {
  const whole = Math.floor(units / UNITS);
  const frac = units % UNITS;
  if (!frac) return whole.toLocaleString();
  return `${whole.toLocaleString()}.${String(frac).padStart(6, "0").replace(/0+$/, "")}`;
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

/** Splits an amount into whole part, significant fraction digits, and trailing zeros. */
export function splitAmount(units: number): { whole: string; frac: string; zeros: string } {
  const a = Math.abs(units);
  const whole = Math.floor(a / UNITS).toLocaleString();
  const frac = String(a % UNITS).padStart(6, "0");
  const sig = frac.replace(/0+$/, "");
  return { whole, frac: sig, zeros: frac.slice(sig.length) };
}

/** Formats unix seconds as local MM-DD for activity rows. */
export function monthDay(epochSecs: number): string {
  const d = new Date(epochSecs * 1000);
  return `${String(d.getMonth() + 1).padStart(2, "0")}-${String(d.getDate()).padStart(2, "0")}`;
}
