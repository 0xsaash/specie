import { describe, expect, it } from "vitest";
import { coinsPlain, toUnits, UNITS } from "./format";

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
});
