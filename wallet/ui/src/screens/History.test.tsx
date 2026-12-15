// Tests for the payment status contract of the History screen.
// Each transaction is one row showing the wallet daemon's state truthfully. The only action is
// Resend, a byte-identical rebroadcast, offered for dropped rows and for pending rows the node
// could not be asked about, and never for settled, confirming or expired rows.
import { afterEach, describe, expect, it, vi } from "vitest";
import { cleanup, fireEvent, render, screen, waitFor } from "@testing-library/react";
import { History, statusExplain, statusPill } from "./History";
import { wallet } from "../app/wallet";
import type { HistoryEntry } from "../rpc/types";

afterEach(() => { cleanup(); vi.restoreAllMocks(); });

const T = (n: number) => n.toString(16).padStart(2, "0").repeat(48);
const row = (x: Partial<HistoryEntry>): HistoryEntry => ({ txid: T(1), direction: "out", amount_units: 1_000_000, height: 0, time: 0, counterparty: "rspc1x", ...x });

describe("History — payment status", () => {
  it("offers Resend for a dropped row and calls rebroadcast(txid) once, then reloads", async () => {
    const hist = vi.spyOn(wallet, "gethistory")
      .mockResolvedValueOnce([row({ txid: T(1), status: "dropped", in_mempool: false, resendable: true, expiry_height: 2100 })] as never)
      .mockResolvedValueOnce([row({ txid: T(1), status: "pending", in_mempool: true, resendable: true, expiry_height: 2100 })] as never);
    const rb = vi.spyOn(wallet, "rebroadcast").mockResolvedValue([{ txid: T(1), status: "resent", wire_bytes: 7527 }] as never);
    render(<History />);
    expect(await screen.findByText("dropped")).toBeTruthy();
    fireEvent.click(screen.getByRole("button", { name: /^Resend$/ }));
    await waitFor(() => expect(rb).toHaveBeenCalledTimes(1));
    expect(rb.mock.calls[0][0]).toBe(T(1));
    expect(await screen.findByText(/Resent to the node/)).toBeTruthy();
    await waitFor(() => expect(hist).toHaveBeenCalledTimes(2));
    expect(await screen.findByText("pending")).toBeTruthy();
    expect(screen.queryByRole("button", { name: /^Resend$/ })).toBeNull();
  });

  it("never offers Resend for settled, confirming or expired rows; expired names the release block", async () => {
    vi.spyOn(wallet, "gethistory").mockResolvedValue([
      row({ txid: T(2), status: "settled", height: 900, depth: 40, resendable: false }),
      row({ txid: T(3), status: "confirming", height: 940, depth: 2, resendable: false }),
      row({ txid: T(4), status: "expired", expiry_height: 2000, release_height: 2128, resendable: false }),
    ] as never);
    render(<History />);
    expect(await screen.findByText("settled")).toBeTruthy();
    expect(screen.getByText("confirming 2")).toBeTruthy();
    expect(screen.getByText("expired")).toBeTruthy();
    expect(screen.getByText(/return to your balance at block 2,128/)).toBeTruthy();
    expect(screen.queryByRole("button", { name: /^Resend$/ })).toBeNull();
  });

  it("a pending row the node could not be asked about is honest and still resendable", () => {
    const e = row({ status: "pending", resendable: true });
    expect(statusPill(e)).toBe("pending");
    expect(statusExplain(e)).toMatch(/could not be reached/);
    const q = row({ status: "pending", in_mempool: true, expiry_height: 2100 });
    expect(statusExplain(q)).toMatch(/waiting in the node's queue/);
    expect(statusExplain(q)).toMatch(/2,100/);
  });

  it("a pre-contract daemon (no status) still renders received/sent pills", () => {
    expect(statusPill(row({ direction: "in" }))).toBe("received");
    expect(statusPill(row({ direction: "out" }))).toBe("sent");
    expect(statusExplain(row({}))).toBe("");
  });
});
