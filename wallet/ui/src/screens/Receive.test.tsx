// Component test for the Receive screen's New address button.
// Rotating an address must call the rotate RPC, not the static new-address call.
// With the reusable active key tree the static call returns the same address,
// so using it would leave the button doing nothing.
import { afterEach, describe, expect, it, vi } from "vitest";
import { cleanup, fireEvent, render, screen } from "@testing-library/react";
import { Receive } from "./Receive";
import { wallet } from "../app/wallet";

afterEach(() => { cleanup(); vi.restoreAllMocks(); });

const a0 = { address: "rspc1" + "a".repeat(80), address_index: 0, owner_root_hex: "00".repeat(48) };
const a1 = { address: "rspc1" + "b".repeat(80), address_index: 1, owner_root_hex: "00".repeat(48) };

describe("Receive — New address", () => {
  it("rotates via rotateaddress (NOT the static getnewaddress) and shows the advanced index", async () => {
    vi.spyOn(wallet, "getaddress").mockResolvedValue(a0 as never);
    const gna = vi.spyOn(wallet, "getnewaddress").mockResolvedValue(a0 as never);
    const rot = vi.spyOn(wallet, "rotateaddress").mockResolvedValue(a1 as never);
    render(<Receive />);
    fireEvent.click(screen.getByRole("button", { name: /Receiving address/ }));
    await screen.findByText("· #0");
    fireEvent.click(screen.getByRole("button", { name: /New address/ }));
    await screen.findByText("· #1");
    expect(rot).toHaveBeenCalledTimes(1);
    expect(gna).not.toHaveBeenCalled();
    expect(screen.getByText(a1.address, { exact: false })).toBeTruthy();
  });
});
