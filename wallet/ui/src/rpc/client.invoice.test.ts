// Test that WalletClient puts the invoice salt on the wire for both buildtx and send.
// A screen test that mocks wallet.send never runs this mapping, so it is checked here
// over a fake transport. Without a salt, no salt key is sent and the daemon derives its own.
import { describe, expect, it, vi } from "vitest";
import { WalletClient } from "./client";
import type { RpcTransport } from "./transport";

const SALT = "ab".repeat(48);
function fakeTransport() {
  const call = vi.fn().mockResolvedValue({});
  const t: RpcTransport = { label: "fake", isReal: true, call: call as RpcTransport["call"] };
  return { t, call };
}

describe("WalletClient — invoice salt on the wire", () => {
  it("buildtx and send both carry opts.salt as params.salt", async () => {
    const { t, call } = fakeTransport();
    const c = new WalletClient(t);
    await c.buildtx("rspc1x", 1_000_000, { salt: SALT });
    await c.send("rspc1x", 1_000_000, { salt: SALT, expectedTxid: "ef".repeat(48) });
    expect(call).toHaveBeenNthCalledWith(1, "buildtx", expect.objectContaining({ salt: SALT }));
    expect(call).toHaveBeenNthCalledWith(2, "send", expect.objectContaining({ salt: SALT, expected_txid: "ef".repeat(48) }));
  });
  it("no salt → no salt key (the daemon derives its own)", async () => {
    const { t, call } = fakeTransport();
    const c = new WalletClient(t);
    await c.buildtx("rspc1x", 1_000_000, {});
    await c.send("rspc1x", 1_000_000, {});
    for (const [, params] of call.mock.calls) expect(params).not.toHaveProperty("salt");
  });
});
