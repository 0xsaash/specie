// Checks the backend selection policy in selectBackend.
// The dev fixture is never chosen inside the Tauri shell, and Tauri IPC wins over an HTTP proxy.
// A production web build (no Tauri, no proxy, not dev) yields "none" instead of a fabricated wallet.
import { describe, expect, it } from "vitest";
import { selectBackend } from "./wallet";

describe("selectBackend — no fail-open fixture (#5)", () => {
  it("under Tauri, the secure IPC WINS over an HTTP env (HTTP is ambient/CSRF-able, must not override)", () => {
    expect(selectBackend({ http: true, underTauri: true, dev: true })).toBe("tauri");
  });
  it("an HTTP proxy is used only in a NON-Tauri (browser e2e) context", () => {
    expect(selectBackend({ http: true, underTauri: false, dev: true })).toBe("http");
  });

  it("under Tauri -> the REAL walletd, NEVER the fixture (even with dev=false, i.e. a missing cookie env)", () => {
    expect(selectBackend({ http: false, underTauri: true, dev: false })).toBe("tauri");
    expect(selectBackend({ http: false, underTauri: true, dev: true })).toBe("tauri");
  });

  it("the DEV browser demo may use the fixture", () => {
    expect(selectBackend({ http: false, underTauri: false, dev: true })).toBe("dev");
  });

  it("a PRODUCTION web build hard-fails (no fake wallet)", () => {
    expect(selectBackend({ http: false, underTauri: false, dev: false })).toBe("none");
  });
});
