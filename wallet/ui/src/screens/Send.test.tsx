// Tests for the Send screen's handling of invoice salts.
// A decoded invoice carries a salt that the payment must commit to; the salt is passed through
// buildtx (preview) and send (confirm), and dropped with a notice if the address or amount is edited
// after decoding, since such a payment cannot match the invoice's commitment.
// Also covers the review's validity window, the broadcast wording, and confirm re-planning.
import { afterEach, describe, expect, it, vi } from "vitest";
import { cleanup, fireEvent, render, screen, waitFor } from "@testing-library/react";
import { Send } from "./Send";
import { wallet } from "../app/wallet";

afterEach(() => { cleanup(); vi.restoreAllMocks(); });

const ADDR = "rspc1qtestaddress";
const SALT = "ab".repeat(48);
const COMMIT = "cd".repeat(48);
const invoice = { address: ADDR, amount_units: 1_000_000, salt: SALT, commitment: COMMIT };
const preview = (extra: Record<string, unknown> = {}) => ({
  inputs: [], outputs: [], selectedTotal: "1000000", amount: "1000000", fee: "6626", change: "0", vsize: 7527,
  txidPreview: "ef".repeat(48), rawHex: "", warnings: [], ...extra,
});

async function decode() {
  vi.spyOn(wallet, "decodeinvoice").mockResolvedValue(invoice as never);
  fireEvent.change(screen.getByPlaceholderText(/^specie:/), { target: { value: `specie:${ADDR}?amount=1&salt=${SALT}` } });
  fireEvent.click(screen.getByRole("button", { name: /Decode/ }));
  expect((await screen.findByPlaceholderText("rspc1…") as HTMLInputElement).value).toBe(ADDR);
}

describe("Send — invoice salt", () => {
  it("carries the decoded invoice's salt through buildtx and send, and shows the commitment it pays", async () => {
    const build = vi.spyOn(wallet, "buildtx").mockResolvedValue(preview({ invoice_commitment: COMMIT }) as never);
    const send = vi.spyOn(wallet, "send").mockResolvedValue({ txid: "11".repeat(48), fee_units: 6626, inputs: 1, outputs: 1, status: "ok" } as never);
    render(<Send onNav={() => {}} />);
    await decode();
    fireEvent.click(screen.getByRole("button", { name: /^Review$/ }));
    expect(await screen.findByText(COMMIT)).toBeTruthy();
    expect(build.mock.calls[0][2]).toMatchObject({ salt: SALT });
    expect(build.mock.calls[0][0]).toBe(ADDR);
    expect(build.mock.calls[0][1]).toBe(1_000_000);
    fireEvent.click(screen.getByRole("button", { name: /confirm|send/i }));
    await screen.findByText(/sent|broadcast|txid/i);
    expect(send.mock.calls[0][2]).toMatchObject({ salt: SALT, expectedTxid: "ef".repeat(48) });
  });

  it("the review states the validity window the daemon binds", async () => {
    vi.spyOn(wallet, "buildtx").mockResolvedValue(preview({ expiry_height: 123_456, expiry_window_blocks: 2016 }) as never);
    render(<Send onNav={() => {}} />);
    fireEvent.change(screen.getByPlaceholderText(/^rspc1/), { target: { value: ADDR } });
    fireEvent.change(screen.getByPlaceholderText("0.0"), { target: { value: "1" } });
    fireEvent.click(screen.getByRole("button", { name: /Review/ }));
    await screen.findByText(/Valid for inclusion/);
    expect(screen.getByText(/2,016 blocks/)).toBeTruthy();
    expect(screen.getByText(/until about block 123,456/)).toBeTruthy();
    expect(screen.getByText(/covers exactly what is shown/)).toBeTruthy();
  });

  it("the done panel says broadcast, not sent: pending until included, final later, expiry returns the coins", async () => {
    vi.spyOn(wallet, "buildtx").mockResolvedValue(preview() as never);
    vi.spyOn(wallet, "send").mockResolvedValue({ txid: "11".repeat(48), fee_units: 6626, inputs: 1, outputs: 1, status: "broadcast to node" } as never);
    render(<Send onNav={() => {}} />);
    fireEvent.change(screen.getByPlaceholderText(/^rspc1/), { target: { value: ADDR } });
    fireEvent.change(screen.getByPlaceholderText("0.0"), { target: { value: "1" } });
    fireEvent.click(screen.getByRole("button", { name: /Review/ }));
    await screen.findByText(/Confirm/);
    fireEvent.click(screen.getByRole("button", { name: /Confirm/ }));
    expect(await screen.findByText(/pending until a block includes it/)).toBeTruthy();
    expect(screen.getByText(/spec broadcast/)).toBeTruthy();
    expect(screen.queryByText(/spec sent/)).toBeNull();
  });

  it("confirm re-plans on the SAME path as review: no explicit fee, the reviewed txidPreview pins it", async () => {
    const build = vi.spyOn(wallet, "buildtx").mockResolvedValue(preview() as never);
    const send = vi.spyOn(wallet, "send").mockResolvedValue({ txid: "11".repeat(48), fee_units: 6626, inputs: 1, outputs: 1, status: "ok" } as never);
    render(<Send onNav={() => {}} />);
    fireEvent.change(screen.getByPlaceholderText(/^rspc1/), { target: { value: ADDR } });
    fireEvent.change(screen.getByPlaceholderText("0.0"), { target: { value: "1" } });
    fireEvent.click(screen.getByRole("button", { name: /Review/ }));
    await screen.findByText(/Confirm/);
    fireEvent.click(screen.getByRole("button", { name: /Confirm/ }));
    await waitFor(() => expect(send).toHaveBeenCalledTimes(1));
    expect(build).toHaveBeenCalledTimes(1);
    const opts = send.mock.calls[0][2] as Record<string, unknown>;
    expect(opts.expectedTxid).toBe("ef".repeat(48));
    expect("fee" in opts && opts.fee != null).toBe(false);
  });

  it("drops the salt (and says so) when the amount is edited after decoding", async () => {
    const build = vi.spyOn(wallet, "buildtx").mockResolvedValue(preview() as never);
    render(<Send onNav={() => {}} />);
    await decode();
    fireEvent.change(screen.getByPlaceholderText("0.0"), { target: { value: "2" } });
    fireEvent.click(screen.getByRole("button", { name: /^Review$/ }));
    expect(await screen.findByText(/will NOT match the invoice/i)).toBeTruthy();
    expect(build.mock.calls[0][2]).not.toHaveProperty("salt", SALT);
    expect((build.mock.calls[0][2] as { salt?: string }).salt).toBeUndefined();
    expect(build.mock.calls[0][1]).toBe(2_000_000);
  });

  it("a URI without a salt (plain address+amount) previews with no salt and no notice", async () => {
    vi.spyOn(wallet, "decodeinvoice").mockResolvedValue({ address: ADDR, amount_units: 1_000_000, salt: "" } as never);
    const build = vi.spyOn(wallet, "buildtx").mockResolvedValue(preview() as never);
    render(<Send onNav={() => {}} />);
    fireEvent.change(screen.getByPlaceholderText(/^specie:/), { target: { value: `specie:${ADDR}?amount=1` } });
    fireEvent.click(screen.getByRole("button", { name: /Decode/ }));
    await screen.findByDisplayValue(ADDR);
    fireEvent.click(screen.getByRole("button", { name: /^Review$/ }));
    await screen.findByText(/Review transaction/);
    expect((build.mock.calls[0][2] as { salt?: string }).salt).toBeUndefined();
    expect(screen.queryByText(/will NOT match the invoice/i)).toBeNull();
  });
});
