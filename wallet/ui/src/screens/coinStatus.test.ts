// Unit tests for coin status rendering on the Coins screen.
// Checks that each walletd listcoins status (in_flight, unlocking, spendable, maturing,
// settling, legacy frozen) gets its own pill text and a non-empty explanation where the coin is
// not spendable. In particular in_flight must not fall into the generic frozen pill.

import { describe, it, expect } from "vitest";
import { coinStatusPill, coinStatusExplain } from "./coinStatus";
import type { CoinEntry } from "../rpc/types";

const coin = (status: CoinEntry["status"], extra: Partial<CoinEntry> = {}): CoinEntry => ({
  amount_units: 0,
  commitment: "c",
  coinbase: false,
  height: 1,
  coinId: "c",
  value: "0",
  address: "a",
  confirmations: 1,
  status,
  ...extra,
});

describe("coin status rendering (walletd listcoins vocabulary)", () => {
  it("in_flight gets its own pill and a non-empty explanation", () => {
    expect(coinStatusPill(coin("in_flight"))).toBe("in-flight");
    const e = coinStatusExplain(coin("in_flight"));
    expect(e).not.toBe("");
    expect(e).toMatch(/committed/i);
  });

  it("unlocking gets its own pill and a non-empty explanation", () => {
    expect(coinStatusPill(coin("unlocking"))).toBe("unlocking");
    expect(coinStatusExplain(coin("unlocking"))).not.toBe("");
  });

  it("spendable shows no explanation", () => {
    expect(coinStatusPill(coin("spendable"))).toBe("spendable");
    expect(coinStatusExplain(coin("spendable"))).toBe("");
  });

  it("maturing and settling keep their pills and explanations", () => {
    expect(coinStatusPill(coin("maturing", { maturity: 3 }))).toMatch(/^maturing /);
    expect(coinStatusExplain(coin("maturing", { maturity: 3 }))).not.toBe("");
    expect(coinStatusPill(coin("settling", { settlesAt: 99 }))).toMatch(/^settling/);
    expect(coinStatusExplain(coin("settling"))).not.toBe("");
  });

  it("in_flight and the legacy 'frozen' name share the committed-coin explanation", () => {
    expect(coinStatusExplain(coin("in_flight"))).toBe(coinStatusExplain(coin("frozen")));
    expect(coinStatusPill(coin("frozen"))).toBe("frozen");
  });
});
