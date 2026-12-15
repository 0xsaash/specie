// Coins-screen rendering for each walletd listcoins status.
// walletd's vocabulary is spendable, maturing, settling, in_flight and unlocking; frozen is the
// fixture mock's legacy name for the committed (in_flight) state and still renders.
// Pure functions, so they are unit-testable.
import { COINBASE_MATURITY } from "../app/consts";
import type { CoinEntry } from "../rpc/types";

const MATURITY = COINBASE_MATURITY;

/** Returns the short status pill text shown on each coin row. */
export function coinStatusPill(c: CoinEntry): string {
  switch (c.status) {
    case "spendable":
      return "spendable";
    case "maturing":
      return `maturing ${Math.min(MATURITY, c.maturity ?? 0)}/${MATURITY}`;
    case "settling":
      return `settling${c.settlesAt ? ` → ${c.settlesAt}` : ""}`;
    case "in_flight":
      return "in-flight";
    case "unlocking":
      return "unlocking";
    default:
      return "frozen";
  }
}

/** Returns a plain-language reason a coin is not spendable, or an empty string if it is. */
export function coinStatusExplain(c: CoinEntry): string {
  switch (c.status) {
    case "maturing":
      return `Coinbase reward — spendable once it is ${MATURITY} blocks deep (currently ${Math.min(MATURITY, c.maturity ?? 0)}/${MATURITY}).`;
    case "settling":
      return "Held after your wallet restore until any spend of it already in flight can re-confirm — a short safety cool-down. Import your pre-restore backup vault (Settings) to clear it now.";
    case "in_flight":
    case "frozen":
      return "This coin's one-time key is already committed to another transaction. Resend that transaction from History — re-signing a one-time key would disclose it.";
    case "unlocking":
      return "Recently confirmed change — spendable once it is a few blocks deep (a brief change lock-up).";
    default:
      return "";
  }
}
