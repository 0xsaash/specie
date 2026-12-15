// Tests that the wallet UI reports user presence to the daemon's idle auto-lock.
// The daemon extends its idle timer only on key use, unlock or the noteactivity ping, never on
// background polls. The UI therefore pings on real input (pointerdown/keydown), throttled to one
// ping per ACTIVITY_PING_MS, and only while the wallet is reported unlocked. Polls alone must
// produce zero pings, and a locked or no-wallet daemon must receive none.
import { afterEach, beforeEach, describe, expect, it, vi } from "vitest";
import { act, cleanup, fireEvent, render, screen } from "@testing-library/react";
import App from "./App";
import { wallet } from "./app/wallet";
import { ACTIVITY_PING_MS, INFO_POLL_MS } from "./app/consts";
import type { WalletInfo } from "./rpc/types";

afterEach(() => { cleanup(); vi.restoreAllMocks(); vi.useRealTimers(); });
beforeEach(() => { vi.useFakeTimers({ shouldAdvanceTime: true }); });
const flush = (ms = 0) => act(async () => { await vi.advanceTimersByTimeAsync(ms); });
const base: WalletInfo = { network: "rspc", node_endpoint: "127.0.0.1:18443", tip: 10, backend: "walletd", locked: false, lockable: true, needs_setup: false, backup_pending: false } as WalletInfo;

function daemon(init: Partial<WalletInfo>) {
  const d = { ...base, ...init };
  vi.spyOn(wallet, "backendIsReal", "get").mockReturnValue(true);
  const getinfo = vi.spyOn(wallet, "getinfo").mockImplementation(async () => ({ ...d }));
  const ping = vi.spyOn(wallet, "noteactivity").mockResolvedValue({ locked: false, extended: true });
  return { d, getinfo, ping };
}

describe("presence ping", () => {
  it("unlocked: input pings once per throttle window; polls alone never ping", async () => {
    const { getinfo, ping } = daemon({});
    render(<App />); await flush();
    const pollsBefore = getinfo.mock.calls.length;
    await flush(3 * INFO_POLL_MS + 100);
    expect(getinfo.mock.calls.length).toBeGreaterThanOrEqual(pollsBefore + 3);
    expect(ping).not.toHaveBeenCalled();
    fireEvent.keyDown(window, { key: "a" });
    fireEvent.pointerDown(window);
    await flush();
    expect(ping).toHaveBeenCalledTimes(1);
    await flush(ACTIVITY_PING_MS + 100);
    fireEvent.keyDown(window, { key: "b" });
    await flush();
    expect(ping).toHaveBeenCalledTimes(2);
  });

  it("locked (and no-wallet): input never pings", async () => {
    const { ping } = daemon({ locked: true });
    render(<App />); await flush();
    expect(screen.getByText(/Wallet locked/i)).toBeTruthy();
    fireEvent.keyDown(window, { key: "a" }); fireEvent.pointerDown(window);
    await flush();
    expect(ping).not.toHaveBeenCalled();
    cleanup(); vi.restoreAllMocks();
    const second = daemon({ locked: true, needs_setup: true });
    render(<App />); await flush();
    fireEvent.pointerDown(window);
    await flush();
    expect(second.ping).not.toHaveBeenCalled();
  });
});
