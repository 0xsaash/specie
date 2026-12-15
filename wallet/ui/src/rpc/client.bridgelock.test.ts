// Tests that the client's bridgelock encoder rejects out-of-range chain ids and mint selectors.
// Chain id is uint32 and mint_selector is a canonical KoalaBear field element (< 0x7f000001)
// feeding the signed, irreversible mint_commitment, so values outside range must throw rather than
// wrap or reach signing.
import { describe, expect, it } from "vitest";
import { wallet } from "../app/wallet";

const dest = "2e2ac0ea".repeat(12);
const U32_MAX = 0xffffffff;
const KB_P = 0x7f000001;

describe("client.bridgelock — range guards", () => {
  it("throws on a chain id >= 2^32 (was silently wrapped by `>>> 0`)", () => {
    expect(() => wallet.bridgelock(1_000_000, U32_MAX + 1, 7, dest)).toThrow(/chain id out of range/);
  });

  it("throws on a negative chain id", () => {
    expect(() => wallet.bridgelock(1_000_000, -1, 7, dest)).toThrow(/chain id out of range/);
  });

  it("throws on a mint selector >= field prime P", () => {
    expect(() => wallet.bridgelock(1_000_000, 1, KB_P, dest)).toThrow(/mint selector out of range/);
  });

  it("accepts the boundary values (chain id == 2^32-1, mint selector == P-1)", () => {
    expect(() => {
      void wallet.bridgelock(1_000_000, U32_MAX, KB_P - 1, dest).catch(() => {});
    }).not.toThrow();
  });
});
