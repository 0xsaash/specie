import { afterEach, describe, expect, it, vi } from "vitest";
import { cleanup, fireEvent, render, screen, waitFor } from "@testing-library/react";
import { HandoffPanel } from "./HandoffPanel";
import { wallet } from "../app/wallet";

afterEach(() => { cleanup(); vi.restoreAllMocks(); });

const DEST = "dst-new-device";
const REQ = "ab".repeat(32);
const TID = "cd".repeat(32);

describe("HandoffPanel — planned single-signer handoff", () => {
  it("runs preview -> stage -> gated retire and outputs the activation package JSON", async () => {
    const prev = vi.spyOn(wallet, "previewhandoff").mockResolvedValueOnce({
      network: "regtest",
      account: 0,
      source_id: "src-old",
      destination_id: DEST,
      receiver_verified: true,
      receive_addresses: 2,
      change_addresses: 1,
      address_floors: [],
      bound_leaves: 4,
      frozen_branches: 0,
      frozen_addresses: 0,
      cached_payments: 0,
      paid_invoices: 0,
    });
    const stage = vi.spyOn(wallet, "stagehandoff").mockResolvedValueOnce({
      status: "staged",
      source_id: "src-old",
      destination_id: DEST,
      transfer_id: TID,
      blob_hex: "11".repeat(32),
    });
    const retire = vi.spyOn(wallet, "retirehandoff").mockResolvedValueOnce({
      source_id: "src-old",
      destination_id: DEST,
      transfer_id: TID,
      blob_hex: "11".repeat(32),
      authority_hex: "22".repeat(32),
    });

    render(<HandoffPanel />);
    const stageBtn = () => screen.getByRole("button", { name: /2\. Prepare transfer/ }) as HTMLButtonElement;
    expect(stageBtn().disabled).toBe(true);

    fireEvent.change(screen.getByPlaceholderText(/New device ID/), { target: { value: DEST } });
    fireEvent.change(screen.getByPlaceholderText(/Pairing code/), { target: { value: REQ } });
    fireEvent.click(screen.getByRole("button", { name: /1\. Verify new device/ }));

    expect(await screen.findByText(/Verified · Regtest/)).toBeTruthy();
    expect(prev).toHaveBeenCalledWith(DEST, REQ);
    expect(stageBtn().disabled).toBe(false);

    fireEvent.click(stageBtn());
    expect(await screen.findByText(/Transfer ready/)).toBeTruthy();
    expect(stage).toHaveBeenCalledWith(DEST, REQ);

    const retireBtn = () => screen.getByRole("button", { name: /3\. Deactivate this device/ }) as HTMLButtonElement;
    expect(retireBtn().disabled).toBe(true);

    const pwInput = screen.getByLabelText(/Wallet passphrase to deactivate this device/) as HTMLInputElement;
    fireEvent.change(pwInput, { target: { value: "operator-pw" } });
    expect(retireBtn().disabled).toBe(true);

    fireEvent.click(screen.getByRole("checkbox"));
    expect(retireBtn().disabled).toBe(false);

    fireEvent.click(retireBtn());
    expect(await screen.findByText(/This device is now deactivated\./)).toBeTruthy();
    expect(retire).toHaveBeenCalledWith("operator-pw", DEST, REQ, TID);
    expect(screen.getByText(new RegExp(`"authority_hex": "${"22".repeat(32)}"`))).toBeTruthy();
  });

  it("keeps Stage disabled when preview reports an unverified receiver request", async () => {
    vi.spyOn(wallet, "previewhandoff").mockResolvedValueOnce({
      network: "regtest",
      account: 0,
      source_id: "src-old",
      destination_id: DEST,
      receiver_verified: false,
      receive_addresses: 1,
      change_addresses: 0,
      address_floors: [],
      bound_leaves: 0,
      frozen_branches: 0,
      frozen_addresses: 0,
      cached_payments: 0,
      paid_invoices: 0,
    });
    render(<HandoffPanel />);
    fireEvent.change(screen.getByPlaceholderText(/New device ID/), { target: { value: DEST } });
    fireEvent.click(screen.getByRole("button", { name: /1\. Verify new device/ }));
    expect(await screen.findByText(/Unverified/)).toBeTruthy();
    await waitFor(() => {
      expect((screen.getByRole("button", { name: /2\. Prepare transfer/ }) as HTMLButtonElement).disabled).toBe(true);
    });
  });
});
