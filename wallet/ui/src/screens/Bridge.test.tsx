// Tests for the bridge-out screen, which irreversibly locks coins for minting on another chain.
// Checks that the destination starts empty, that a destination Word with a non-canonical limb or an
// out-of-range chain id or mint selector keeps Review disabled, and that no nonce field is shown.
// Also checks the compose, review, confirm flow: review is a dry run showing the mint commitment,
// confirm needs the acknowledgement and pins that commitment, and a mismatch returns to compose.
import { afterEach, describe, expect, it, vi } from "vitest";
import { cleanup, fireEvent, render, screen } from "@testing-library/react";
import { Bridge, isCanonicalWordHex } from "./Bridge";
import { wallet } from "../app/wallet";

afterEach(() => { cleanup(); vi.restoreAllMocks(); });

const validDest = "02000000".repeat(12);
const MC = "ab".repeat(48);

function fillCompose() {
  fireEvent.change(screen.getByPlaceholderText("0.0"), { target: { value: "5" } });
  fireEvent.change(screen.getByPlaceholderText("1"), { target: { value: "1" } });
  fireEvent.change(screen.getByPlaceholderText("7"), { target: { value: "7" } });
  fireEvent.change(screen.getByPlaceholderText("96 hex chars"), { target: { value: validDest } });
}

const previewResp = {
  preview: true, mint_commitment: MC, locked_units: 5_000_000, chain_id: "00".repeat(48),
  mint_selector: 7, fee_units: 6626, change_units: 1_000_000, inputs: 1, outputs: 1, nonce: "00".repeat(48),
};
const lockResp = {
  txid: "cd".repeat(32), mint_commitment: MC, locked_units: 5_000_000, chain_id: "00".repeat(48),
  fee_units: 6626, inputs: 1, outputs: 1, status: "broadcast to node",
};

describe("Bridge compose — canonical destination Word", () => {
  it("isCanonicalWordHex: every LE u32 limb must be < p", () => {
    expect(isCanonicalWordHex("02000000".repeat(12))).toBe(true);
    expect(isCanonicalWordHex("2e2ac0ea".repeat(12))).toBe(false);
    expect(isCanonicalWordHex("00000080".repeat(12))).toBe(false);
    expect(isCanonicalWordHex("0000007f".repeat(12))).toBe(true);
    expect(isCanonicalWordHex("0100007f".repeat(12))).toBe(false);
  });
  it("a 96-hex destination with a non-canonical limb keeps Review DISABLED; a canonical one enables it", () => {
    render(<Bridge onNav={() => {}} />);
    fireEvent.change(screen.getByPlaceholderText("0.0"), { target: { value: "5" } });
    fireEvent.change(screen.getByPlaceholderText("1"), { target: { value: "1" } });
    fireEvent.change(screen.getByPlaceholderText("7"), { target: { value: "7" } });
    fireEvent.change(screen.getByPlaceholderText("96 hex chars"), { target: { value: "2e2ac0ea".repeat(12) } });
    expect((screen.getByRole("button", { name: /Review/ }) as HTMLButtonElement).disabled).toBe(true);
    fireEvent.change(screen.getByPlaceholderText("96 hex chars"), { target: { value: validDest } });
    expect((screen.getByRole("button", { name: /Review/ }) as HTMLButtonElement).disabled).toBe(false);
  });
});

describe("Bridge compose — wire-field safety", () => {
  it("starts with an EMPTY destination and a disabled Review (no prefilled conformance sample)", () => {
    render(<Bridge onNav={() => {}} />);
    expect((screen.getByPlaceholderText("96 hex chars") as HTMLInputElement).value).toBe("");
    expect((screen.getByPlaceholderText("1") as HTMLInputElement).value).toBe("");
    expect((screen.getByPlaceholderText("7") as HTMLInputElement).value).toBe("");
    expect((screen.getByRole("button", { name: /Review/ }) as HTMLButtonElement).disabled).toBe(true);
  });

  it("does not render a nonce field (walletd derives it; collecting one would mislead)", () => {
    render(<Bridge onNav={() => {}} />);
    expect(screen.queryByText(/nonce/i)).toBeNull();
  });

  it("enables Review only for in-range chain/mint selector; rejects a mint selector >= field prime P", () => {
    render(<Bridge onNav={() => {}} />);
    fillCompose();
    expect((screen.getByRole("button", { name: /Review/ }) as HTMLButtonElement).disabled).toBe(false);

    fireEvent.change(screen.getByPlaceholderText("7"), { target: { value: "2130706433" } });
    expect(screen.getByText(/mint selector must be 0–2130706432/)).toBeTruthy();
    expect((screen.getByRole("button", { name: /Review/ }) as HTMLButtonElement).disabled).toBe(true);

    fireEvent.change(screen.getByPlaceholderText("7"), { target: { value: "2130706432" } });
    expect((screen.getByRole("button", { name: /Review/ }) as HTMLButtonElement).disabled).toBe(false);

    fireEvent.change(screen.getByPlaceholderText("1"), { target: { value: "4294967296" } });
    expect(screen.getByText(/chain id must be 0–4294967295/)).toBeTruthy();
    expect((screen.getByRole("button", { name: /Review/ }) as HTMLButtonElement).disabled).toBe(true);
  });
});

describe("Bridge review step — shows + pins the mint_commitment", () => {
  it("compose → review shows the mint_commitment (a non-broadcasting dry-run); confirm needs the ack", async () => {
    const spy = vi.spyOn(wallet, "bridgelock").mockResolvedValueOnce(previewResp as never);
    render(<Bridge onNav={() => {}} />);
    fillCompose();
    fireEvent.click(screen.getByRole("button", { name: /Review/ }));

    expect(await screen.findByText(MC)).toBeTruthy();
    expect(spy.mock.calls[0][4]).toMatchObject({ preview: true });
    expect((screen.getByRole("button", { name: /Confirm/ }) as HTMLButtonElement).disabled).toBe(true);
    fireEvent.click(screen.getByRole("checkbox"));
    expect((screen.getByRole("button", { name: /Confirm/ }) as HTMLButtonElement).disabled).toBe(false);
  });

  it("confirm PINS the reviewed commitment (expectedMintCommitment) and lands on done", async () => {
    const spy = vi.spyOn(wallet, "bridgelock")
      .mockResolvedValueOnce(previewResp as never)
      .mockResolvedValueOnce(lockResp as never);
    render(<Bridge onNav={() => {}} />);
    fillCompose();
    fireEvent.click(screen.getByRole("button", { name: /Review/ }));
    await screen.findByText(MC);
    fireEvent.click(screen.getByRole("checkbox"));
    fireEvent.click(screen.getByRole("button", { name: /Confirm/ }));

    expect(await screen.findByText(/spec locked/)).toBeTruthy();
    expect(spy.mock.calls[1][4]).toMatchObject({ expectedMintCommitment: MC });
  });

  it("a BRIDGE_PREVIEW_MISMATCH on confirm drops back to compose (re-review before locking)", async () => {
    vi.spyOn(wallet, "bridgelock")
      .mockResolvedValueOnce(previewResp as never)
      .mockRejectedValueOnce(new Error("BRIDGE_PREVIEW_MISMATCH: the lock's mint_commitment changed since review"));
    render(<Bridge onNav={() => {}} />);
    fillCompose();
    fireEvent.click(screen.getByRole("button", { name: /Review/ }));
    await screen.findByText(MC);
    fireEvent.click(screen.getByRole("checkbox"));
    fireEvent.click(screen.getByRole("button", { name: /Confirm/ }));

    expect(await screen.findByPlaceholderText("0.0")).toBeTruthy();
    expect(screen.getByText(/BRIDGE_PREVIEW_MISMATCH/)).toBeTruthy();
  });
});
