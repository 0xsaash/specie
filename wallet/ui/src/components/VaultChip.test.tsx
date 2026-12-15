// Test for the vault-health chip.
// The chip derives its age from the chain tip and the last vault sync height. The test checks
// that it re-polls getinfo on an interval, so the label moves from synced to stale as the tip
// advances past the freshness window, instead of freezing at the first reading.
import { afterEach, beforeEach, describe, expect, it, vi } from "vitest";
import { act, cleanup, render, screen } from "@testing-library/react";
import { VaultChip } from "./VaultChip";
import { wallet } from "../app/wallet";
import { FRESHNESS_WINDOW_W, INFO_POLL_MS } from "../app/consts";

function infoAtTip(tip: number) {
  return {
    network: "regtest", node_endpoint: "", tip, backend: "real",
    locked: false, lockable: true, restore_tier: 1, vault_synced: true, vault_sync_height: 0,
  };
}

const flush = (ms = 0) => act(async () => { await vi.advanceTimersByTimeAsync(ms); });

let getinfo: ReturnType<typeof vi.spyOn>;
beforeEach(() => { vi.useFakeTimers(); getinfo = vi.spyOn(wallet, "getinfo"); });
afterEach(() => { getinfo.mockRestore(); vi.useRealTimers(); cleanup(); });

describe("VaultChip — re-polls so staleness advances with the tip", () => {
  it("transitions ✓ synced -> ✕ stale as the tip crosses the freshness window on a later poll", async () => {
    getinfo.mockResolvedValueOnce(infoAtTip(0));
    render(<VaultChip onOpen={() => {}} />);
    await flush();
    expect(screen.getByRole("button").getAttribute("aria-label")).toMatch(/Vault ✓ synced/);

    getinfo.mockResolvedValue(infoAtTip(FRESHNESS_WINDOW_W + 1));
    await flush(INFO_POLL_MS);
    expect(screen.getByRole("button").getAttribute("aria-label")).toMatch(/Vault ✕ stale/);
    expect(screen.getByText("Vault ✕ stale")).toBeTruthy();
  });
});
