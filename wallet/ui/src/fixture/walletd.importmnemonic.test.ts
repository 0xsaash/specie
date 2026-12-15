import { describe, expect, it } from "vitest";
import { DEV_MNEMONIC, fixtureCall } from "./walletd";

// Tests the dev fixture's importmnemonic refusals for destructive restores.
// Restoring a different seed needs overwrite=true and sole_device=true; the fixture returns every
// missing code in one error, as the real daemon does, so the Restore confirmation flow can be
// exercised without a daemon. A re-import of the same seed is never gated.
const OTHER = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
const errMsg = (r: unknown) => (r as { __rpc_error?: { message?: string } }).__rpc_error?.message;

describe("fixture importmnemonic (overwrite and sole-device arming)", () => {
  it("a DIFFERENT-seed restore with no arming is refused with BOTH codes at once", () => {
    const msg = errMsg(fixtureCall("importmnemonic", { mnemonic: OTHER, passphrase: "pw" }));
    expect(msg).toMatch(/IMPORT_OVERWRITE_NOT_ARMED/);
    expect(msg).toMatch(/SECOND_DEVICE_UNCONFIRMED/);
  });

  it("overwrite=true alone leaves only SECOND_DEVICE_UNCONFIRMED", () => {
    const msg = errMsg(fixtureCall("importmnemonic", { mnemonic: OTHER, passphrase: "pw", overwrite: true }));
    expect(msg).not.toMatch(/IMPORT_OVERWRITE_NOT_ARMED/);
    expect(msg).toMatch(/SECOND_DEVICE_UNCONFIRMED/);
  });

  it("sole_device=true alone leaves only IMPORT_OVERWRITE_NOT_ARMED", () => {
    const msg = errMsg(fixtureCall("importmnemonic", { mnemonic: OTHER, passphrase: "pw", sole_device: true }));
    expect(msg).toMatch(/IMPORT_OVERWRITE_NOT_ARMED/);
    expect(msg).not.toMatch(/SECOND_DEVICE_UNCONFIRMED/);
  });

  it("both armed → the restore succeeds", () => {
    const r = fixtureCall("importmnemonic", { mnemonic: OTHER, passphrase: "pw", overwrite: true, sole_device: true });
    expect((r as { restored?: boolean }).restored).toBe(true);
  });

  it("a SAME-seed re-import is never gated (no arming needed)", () => {
    const r = fixtureCall("importmnemonic", { mnemonic: DEV_MNEMONIC, passphrase: "pw" });
    expect((r as { restored?: boolean }).restored).toBe(true);
  });

  it("still rejects a bad word count", () => {
    const msg = errMsg(fixtureCall("importmnemonic", { mnemonic: "too few words", passphrase: "pw" }));
    expect(msg).toMatch(/word count/);
  });
});
