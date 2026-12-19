// Unit test for console redaction in the Tauri transport.
// logSafe must collapse the params and response of every passphrase- or mnemonic-bearing method
// to a redaction marker, and pass all other methods through so ordinary debugging still works.
import { describe, expect, it } from "vitest";
import { logSafe } from "./tauriTransport";

describe("logSafe — console redaction (#1)", () => {
  const secret = { passphrase: "hunter2-correct-horse", mnemonic: Array(24).fill("abandon").join(" ") };

  it("REDACTS every secret-bearing method's payload", () => {
    for (const m of [
      "walletunlock",
      "createwallet",
      "importmnemonic",
      "exportmnemonic",
      "vaultsetlocation",
      "retirehandoff",
      "activatehandoff",
      "generatemnemonic",
      "walletpassphrasechange",
    ]) {
      expect(logSafe(m, secret)).toBe("[redacted]");
    }
  });

  it("passes non-secret methods through unchanged (debugging still works)", () => {
    const p = { to: "rspc1qexample", amount: 1_000_000 };
    expect(logSafe("send", p)).toBe(p);
    expect(logSafe("getbalance", undefined)).toBe(undefined);
    expect(logSafe("getaddress", { index: 0 })).toEqual({ index: 0 });
  });
});
