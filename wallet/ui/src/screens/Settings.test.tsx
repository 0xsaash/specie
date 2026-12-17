import { cleanup, fireEvent, render, screen, waitFor } from "@testing-library/react";
import { afterEach, expect, it, vi } from "vitest";
import { wallet } from "../app/wallet";
import { Settings } from "./Settings";

afterEach(() => { cleanup(); vi.restoreAllMocks(); });

it("retries a pending recovery and switches back to routine rescans after completion", async () => {
  const info = await wallet.getinfo();
  vi.spyOn(wallet, "getinfo")
    .mockResolvedValueOnce({ ...info, recovery_scan_pending: true })
    .mockResolvedValue({ ...info, recovery_scan_pending: false });
  const rescan = vi.spyOn(wallet, "rescan");
  render(<Settings />);
  const button = screen.getByRole("button", { name: "Rescan wallet" }) as HTMLButtonElement;
  await waitFor(() => expect(button.disabled).toBe(false));
  fireEvent.click(button);
  await waitFor(() => expect(rescan).toHaveBeenNthCalledWith(1, true));
  await waitFor(() => expect(button.disabled).toBe(false));
  fireEvent.click(button);
  await waitFor(() => expect(rescan).toHaveBeenNthCalledWith(2, false));
});
