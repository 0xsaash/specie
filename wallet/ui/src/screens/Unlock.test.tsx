import { afterEach, describe, expect, it, vi } from "vitest";
import { cleanup, fireEvent, render, screen } from "@testing-library/react";
import { setRetiredHandoffPackage } from "../app/handoffSession";
import { Unlock } from "./Unlock";
import { wallet } from "../app/wallet";

afterEach(() => { setRetiredHandoffPackage(null); cleanup(); vi.restoreAllMocks(); });

describe("Unlock — single-signer transfer refusal and receiver activation", () => {
  it("explains copied-directory refusal when unlock returns DEVICE_TRANSFER_REQUIRED", async () => {
    vi.spyOn(wallet, "walletunlock").mockRejectedValueOnce(
      new Error("DEVICE_TRANSFER_REQUIRED: this wallet directory belongs to another installation"),
    );
    render(<Unlock onUnlocked={() => {}} />);
    fireEvent.change(screen.getByPlaceholderText("Passphrase"), { target: { value: "hunter2!" } });
    fireEvent.click(screen.getByRole("button", { name: "Unlock" }));

    expect(await screen.findByText(/Copied wallet folder refused\./)).toBeTruthy();
    expect(screen.getByText(/DEVICE_TRANSFER_REQUIRED/)).toBeTruthy();
  });

  it("matches HANDOFF_AWAITING_ACTIVATION and HANDOFF_SOURCE_RETIRED", async () => {
    vi.spyOn(wallet, "walletunlock")
      .mockRejectedValueOnce(new Error("HANDOFF_AWAITING_ACTIVATION: missing receiving ticket"))
      .mockRejectedValueOnce(new Error("HANDOFF_SOURCE_RETIRED: retired"));
    render(<Unlock onUnlocked={() => {}} />);
    fireEvent.change(screen.getByPlaceholderText("Passphrase"), { target: { value: "hunter2!" } });
    fireEvent.click(screen.getByRole("button", { name: "Unlock" }));
    expect(await screen.findByText(/Waiting for transfer from your old device\./)).toBeTruthy();

    fireEvent.click(screen.getByRole("button", { name: "Unlock" }));
    expect(await screen.findByText(/This device has been deactivated\./)).toBeTruthy();
  });

  it("retains a retired activation package across lock transition and supports redelivery", async () => {
    const pkg = {
      source_id: "src-old",
      destination_id: "dst-new",
      transfer_id: "aa".repeat(32),
      blob_hex: "11".repeat(16),
      authority_hex: "22".repeat(16),
    };
    setRetiredHandoffPackage(pkg);
    render(<Unlock onUnlocked={() => {}} />);
    expect(screen.getByText(/This device is now deactivated — transfer package ready\./)).toBeTruthy();
    fireEvent.click(screen.getByRole("button", { name: "Dismiss" }));
    expect(screen.queryByText(/This device is now deactivated — transfer package ready\./)).toBeNull();

    const redeliver = vi.spyOn(wallet, "retirehandoff").mockResolvedValueOnce(pkg);
    fireEvent.click(screen.getByRole("button", { name: "Finish device move" }));
    fireEvent.click(screen.getByRole("button", { name: "Re-export package from old device" }));
    fireEvent.change(screen.getByPlaceholderText("New device ID"), { target: { value: "dst-new" } });
    fireEvent.change(screen.getByPlaceholderText("Pairing code"), { target: { value: "bb".repeat(32) } });
    fireEvent.change(screen.getByPlaceholderText("Transfer ID"), { target: { value: "aa".repeat(32) } });
    fireEvent.change(screen.getByPlaceholderText("Passphrase for this device"), { target: { value: "src-pw" } });
    fireEvent.click(screen.getByRole("button", { name: "Export transfer package" }));
    expect(await screen.findByText(/This device is now deactivated — transfer package ready\./)).toBeTruthy();
    expect(redeliver).toHaveBeenCalledWith("src-pw", "dst-new", "bb".repeat(32), "aa".repeat(32));
  });

  it("activates a prepared handoff receiver and clears passphrase on error and Back", async () => {
    const pkg = {
      source_id: "src-old",
      destination_id: "dst-new",
      transfer_id: "aa".repeat(32),
      blob_hex: "11".repeat(16),
      authority_hex: "22".repeat(16),
    };
    const act = vi.spyOn(wallet, "activatehandoff")
      .mockRejectedValueOnce(new Error("cannot authenticate"))
      .mockResolvedValueOnce({ status: "activated" });
    render(<Unlock onUnlocked={() => {}} />);

    fireEvent.click(screen.getByRole("button", { name: "Finish device move" }));
    fireEvent.change(screen.getByPlaceholderText(/transfer package JSON/), { target: { value: JSON.stringify(pkg) } });
    fireEvent.change(screen.getByPlaceholderText("Passphrase for this device"), { target: { value: "wrong-pass" } });
    fireEvent.click(screen.getByRole("button", { name: "Complete move" }));
    expect(await screen.findByText(/cannot authenticate/)).toBeTruthy();
    expect((screen.getByPlaceholderText("Passphrase for this device") as HTMLInputElement).value).toBe("");

    fireEvent.change(screen.getByPlaceholderText("Passphrase for this device"), { target: { value: "typed-secret" } });
    fireEvent.click(screen.getByRole("button", { name: "Back" }));
    expect((screen.getByPlaceholderText("Passphrase") as HTMLInputElement).value).toBe("");

    fireEvent.click(screen.getByRole("button", { name: "Finish device move" }));
    fireEvent.change(screen.getByPlaceholderText(/transfer package JSON/), { target: { value: JSON.stringify(pkg) } });
    fireEvent.change(screen.getByPlaceholderText("Passphrase for this device"), { target: { value: "recv-pass" } });
    fireEvent.click(screen.getByRole("button", { name: "Complete move" }));

    expect(await screen.findByText(/Device move complete — enter your passphrase to unlock/)).toBeTruthy();
    expect(act).toHaveBeenLastCalledWith("recv-pass", pkg);
  });

  it("rejects incomplete handoff JSON before calling activatehandoff", async () => {
    const act = vi.spyOn(wallet, "activatehandoff");
    render(<Unlock onUnlocked={() => {}} />);

    fireEvent.click(screen.getByRole("button", { name: "Finish device move" }));
    fireEvent.change(screen.getByPlaceholderText(/transfer package JSON/), { target: { value: '{"source_id":"only"}' } });
    fireEvent.change(screen.getByPlaceholderText("Passphrase for this device"), { target: { value: "recv-pass" } });
    fireEvent.click(screen.getByRole("button", { name: "Complete move" }));

    expect(await screen.findByText(/complete transfer package produced by your old device/)).toBeTruthy();
    expect(act).not.toHaveBeenCalled();
  });
});
