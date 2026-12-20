// Component test for the Restore flow used from the lock screen and onboarding.
// Covers the happy path (mnemonic import, then a restore rescan) and the input gating,
// the overwrite acknowledgement shown when the daemon refuses to replace a different wallet,
// and a rescan failure that still leaves the wallet restored.
import { afterEach, describe, expect, it, vi } from "vitest";
import { cleanup, fireEvent, render, screen } from "@testing-library/react";
import { Restore } from "./Restore";
import { wallet } from "../app/wallet";

afterEach(() => { cleanup(); vi.restoreAllMocks(); });

const PHRASE12 = Array(12).fill("ridge").join(" ");
const PW = "hunter2!";
const okScan = { spendable_coins: 2, balance_units: 63_000_000, balance: "63", immature_units: 0 };

function fill(phrase = PHRASE12, pw = PW, pw2 = PW) {
  fireEvent.change(screen.getByPlaceholderText(/recovery phrase/), { target: { value: phrase } });
  fireEvent.change(screen.getByPlaceholderText("New passphrase"), { target: { value: pw } });
  fireEvent.change(screen.getByPlaceholderText("Confirm passphrase"), { target: { value: pw2 } });
}

describe("Restore-from-lock flow", () => {
  it("states up front that a BIP39-passphrase phrase from another wallet will not restore here", () => {
    render(<Restore onDone={() => {}} onCancel={() => {}} />);
    expect(screen.getByText(/extra BIP39 passphrase will not restore here/)).toBeTruthy();
    expect(screen.getByText(/protects this device only/)).toBeTruthy();
  });

  it("keeps Restore disabled until 12/24 words + a matching >=8-char passphrase", () => {
    render(<Restore onDone={() => {}} onCancel={() => {}} />);
    const btn = () => screen.getByRole("button", { name: /Restore wallet/ }) as HTMLButtonElement;
    expect(btn().disabled).toBe(true);
    fill(PHRASE12, "short", "short");
    expect(btn().disabled).toBe(true);
    fill(PHRASE12, PW, "different");
    expect(btn().disabled).toBe(true);
    fill("only three words", PW, PW);
    expect(btn().disabled).toBe(true);
    fill();
    expect(btn().disabled).toBe(false);
  });

  it("happy path: importmnemonic (no overwrite) then a restore rescan -> 'Wallet restored'", async () => {
    const imp = vi.spyOn(wallet, "importmnemonic").mockResolvedValueOnce({ restored: true, address: "sp1x" } as never);
    const scan = vi.spyOn(wallet, "rescan").mockResolvedValueOnce(okScan as never);
    render(<Restore onDone={() => {}} onCancel={() => {}} />);
    fill();
    fireEvent.click(screen.getByRole("button", { name: /Restore wallet/ }));

    expect(await screen.findByText(/Wallet restored/)).toBeTruthy();
    expect(imp).toHaveBeenCalledWith(PHRASE12, PW, false, false);
    expect(scan).toHaveBeenCalledWith(true);
    expect(screen.getByRole("button", { name: /Open wallet/ })).toBeTruthy();
  });

  it("a different-wallet refusal reveals the overwrite ack; confirming resubmits with overwrite=true", async () => {
    const imp = vi.spyOn(wallet, "importmnemonic")
      .mockRejectedValueOnce(new Error("IMPORT_OVERWRITE_NOT_ARMED: a different wallet exists here"))
      .mockResolvedValueOnce({ restored: true, address: "sp1x" } as never);
    vi.spyOn(wallet, "rescan").mockResolvedValueOnce(okScan as never);
    render(<Restore onDone={() => {}} onCancel={() => {}} />);
    fill();
    fireEvent.click(screen.getByRole("button", { name: /Restore wallet/ }));

    expect(await screen.findByText(/I understand this permanently replaces the existing wallet/i)).toBeTruthy();
    const btn = () => screen.getByRole("button", { name: /Replace wallet & restore/ }) as HTMLButtonElement;
    expect(btn().disabled).toBe(true);
    fireEvent.click(screen.getByRole("checkbox"));
    expect(btn().disabled).toBe(false);
    fireEvent.click(btn());

    expect(await screen.findByText(/Wallet restored/)).toBeTruthy();
    expect(imp).toHaveBeenLastCalledWith(PHRASE12, PW, true, false);
    expect(imp).toHaveBeenCalledTimes(2);
  });

  it("shows that recovery is pending when the scan fails", async () => {
    vi.spyOn(wallet, "importmnemonic").mockResolvedValueOnce({ restored: true, address: "sp1x" } as never);
    vi.spyOn(wallet, "rescan").mockRejectedValueOnce(new Error("node still syncing"));
    render(<Restore onDone={() => {}} onCancel={() => {}} />);
    fill();
    fireEvent.click(screen.getByRole("button", { name: /Restore wallet/ }));

    expect(await screen.findByText(/Recovery scan pending/)).toBeTruthy();
    expect(screen.getByText(/node still syncing/)).toBeTruthy();
  });

  it("prepares a locked handoff receiver and displays destination_id and receiver_request", async () => {
    const imp = vi.spyOn(wallet, "importmnemonic").mockResolvedValueOnce({
      status: "awaiting_handoff",
      destination_id: "dst-ready-1",
      receiver_request: "99".repeat(32),
      account: 0,
      network: "regtest",
    });
    render(<Restore onDone={() => {}} onCancel={() => {}} />);
    fireEvent.click(screen.getByRole("button", { name: "Prepare handoff receiver" }));
    fill();
    const buttons = screen.getAllByRole("button", { name: "Prepare handoff receiver" });
    fireEvent.click(buttons[buttons.length - 1]);

    expect(await screen.findByText(/Handoff receiver prepared/)).toBeTruthy();
    expect(imp).toHaveBeenCalledWith(PHRASE12, PW, false, false, { prepareHandoff: true });
    expect(screen.getByText("dst-ready-1")).toBeTruthy();
    expect(screen.getByText("99".repeat(32))).toBeTruthy();
  });
});
