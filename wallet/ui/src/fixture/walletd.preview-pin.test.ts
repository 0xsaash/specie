import { describe, expect, it } from "vitest";
import { fixtureCall } from "./walletd";

// Fixture test: Send refuses to sign a transaction that differs from the reviewed preview.
// Send returns TX_PREVIEW_MISMATCH when expected_txid does not match the transaction it would build,
// so the daemon never signs different inputs or burns different one-time leaves than the user saw.
// The fixture models txidPreview as a stable function of the plan, so a stale expected_txid, or a coin
// spent between review and confirm, diverges. This mirrors the daemon guard so the Send
// review-then-confirm flow can be tested without a daemon.
const UNITS = 1_000_000;
const addr = () => String((fixtureCall("getaddress", {}) as { address: string }).address);
const errMsg = (r: unknown) => (r as { __rpc_error?: { message?: string } }).__rpc_error?.message;

describe("fixture send (review->confirm integrity)", () => {
  it("refuses a stale expected_txid but accepts the matching one", () => {
    const to = addr();
    const amount = 1 * UNITS;
    const preview = fixtureCall("buildtx", { address: to, amount }) as { txidPreview: string };
    expect(preview.txidPreview).toMatch(/^[0-9a-f]{64}$/);

    const bad = fixtureCall("send", { address: to, amount, expected_txid: "deadbeef".repeat(8) });
    expect(errMsg(bad)).toMatch(/TX_PREVIEW_MISMATCH/);

    const ok = fixtureCall("send", { address: to, amount, expected_txid: preview.txidPreview });
    expect((ok as { txid?: string }).txid).toMatch(/^[0-9a-f]{64}$/);
  });

  it("re-running buildtx yields the SAME txidPreview when state is unchanged (no false refusal)", () => {
    const to = addr();
    const amount = 2 * UNITS;
    const a = fixtureCall("buildtx", { address: to, amount }) as { txidPreview: string };
    const b = fixtureCall("buildtx", { address: to, amount }) as { txidPreview: string };
    expect(a.txidPreview).toBe(b.txidPreview);
  });

  it("omitting expected_txid is unchanged (backward compatible)", () => {
    const ok = fixtureCall("send", { address: addr(), amount: 1 * UNITS });
    expect((ok as { txid?: string }).txid).toMatch(/^[0-9a-f]{64}$/);
  });
});
