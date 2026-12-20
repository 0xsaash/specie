import { describe, expect, it } from "vitest";
import { coins, coinsExact, coinsPlain, networkLabel, splitAmount, ticker, toUnits, UNITS } from "./format";

// Tests for the amount formatting and parsing helpers in format.ts.
// Checks that coinsPlain output round-trips through toUnits, and that toUnits strictly rejects
// locale-grouped or malformed strings. Parsing "1,234" leniently would yield 1 and cause a
// 1000x underpayment when an invoice amount prefills the input.
describe("format: coins/coinsPlain/toUnits", () => {
  it("coinsPlain has NO thousands separators and round-trips through toUnits", () => {
    for (const n of [0, 1, 999, 1000, 1234, 1_000_000, 12_345_678]) {
      const units = n * UNITS;
      const plain = coinsPlain(units);
      expect(plain).not.toMatch(/[,\s]/);
      expect(toUnits(plain)).toBe(units);
    }
  });

  it("coinsPlain round-trips fractional amounts", () => {
    expect(coinsPlain(1234_500000)).toBe("1234.5");
    expect(toUnits("1234.5")).toBe(1234_500000);
    expect(toUnits(coinsPlain(1000_000001))).toBe(1000_000001);
  });

  it("a >=1000-coin invoice prefill is parsed correctly, NOT 1000x under", () => {
    const invoice = 1234 * UNITS;
    expect(toUnits(coinsPlain(invoice))).toBe(invoice);
  });

  it("toUnits REJECTS locale-grouped / malformed amounts (returns NaN)", () => {
    for (const bad of ["1,234", "1 234", "1.2.3", "abc", "", "1.1234567", "-5", "0x10", " 1,000 ", "1e6"]) {
      expect(toUnits(bad)).toBeNaN();
    }
  });

  it("toUnits accepts plain digits with up to 6 decimals (trimmed)", () => {
    expect(toUnits("0")).toBe(0);
    expect(toUnits("1")).toBe(UNITS);
    expect(toUnits("1.000001")).toBe(1_000001);
    expect(toUnits(" 42 ")).toBe(42 * UNITS);
  });

  it("the exact bug: a grouped display string is now rejected, never silently 1", () => {
    const grouped = (1234).toLocaleString("en-US");
    expect(grouped).toBe("1,234");
    expect(toUnits(grouped)).toBeNaN();
  });

  it("formats display amounts to at most 3 decimals and keeps exact precision for fees", () => {
    expect(coins(0)).toBe("0");
    expect(coins(50_000_000)).toBe("50");
    expect(coins(21_000)).toBe("0.021");
    expect(coins(12_345_678)).toBe("12.345");
    expect(coins(1_000_500)).toBe("1");
    expect(coins(400)).toBe("<0.001");
    expect(coinsExact(400)).toBe("0.0004");
    expect(splitAmount(50_000_000)).toEqual({ whole: "50", frac: "", zeros: "" });
    expect(splitAmount(12_345_678)).toEqual({ whole: "12", frac: "345", zeros: "" });
    expect(splitAmount(1_999_999)).toEqual({ whole: "1", frac: "999", zeros: "" });
  });

  it("maps networks to tickers and display labels", () => {
    expect(ticker("mainnet")).toBe("SPC");
    expect(ticker("spc")).toBe("SPC");
    expect(ticker("testnet")).toBe("tSPC");
    expect(ticker("tspc")).toBe("tSPC");
    expect(ticker("regtest")).toBe("rSPC");
    expect(ticker("rspc")).toBe("rSPC");
    expect(networkLabel("mainnet")).toBe("Mainnet");
    expect(networkLabel("testnet")).toBe("Testnet");
    expect(networkLabel("rspc")).toBe("Regtest");
    for (const unknown of [undefined, "", "signet"]) {
      expect(ticker(unknown)).toBe("SPC");
      expect(networkLabel(unknown)).toBe("Mainnet");
    }
  });
});
