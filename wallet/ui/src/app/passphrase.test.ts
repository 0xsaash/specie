import { describe, expect, it } from "vitest";
import { MIN_PASSPHRASE_LENGTH, passphraseHint, passphraseOk } from "./passphrase";

// Tests for the shared at-rest passphrase policy.
// Onboarding and Restore both seal the wallet seed file under a passphrase. Both must enforce the same
// minimum length, so restore cannot seal the root secret under a weaker rule. These tests pin the
// minimum, the accept/reject boundary, and the hint shown only for a non-empty short passphrase.
describe("passphrase policy", () => {
  it("rejects passphrases shorter than the minimum, accepts >= minimum", () => {
    expect(MIN_PASSPHRASE_LENGTH).toBe(8);
    expect(passphraseOk("")).toBe(false);
    expect(passphraseOk("a".repeat(MIN_PASSPHRASE_LENGTH - 1))).toBe(false);
    expect(passphraseOk("a".repeat(MIN_PASSPHRASE_LENGTH))).toBe(true);
    expect(passphraseOk("a".repeat(MIN_PASSPHRASE_LENGTH + 20))).toBe(true);
  });

  it("hints only for a non-empty too-short passphrase (never nags an empty field)", () => {
    expect(passphraseHint("")).toBeUndefined();
    expect(passphraseHint("short")).toBe(`at least ${MIN_PASSPHRASE_LENGTH} characters`);
    expect(passphraseHint("a".repeat(MIN_PASSPHRASE_LENGTH))).toBeUndefined();
  });
});
