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
  const pendingButton = await screen.findByRole("button", { name: "Finish recovery check" }) as HTMLButtonElement;
  await waitFor(() => expect(pendingButton.disabled).toBe(false));
  fireEvent.click(pendingButton);
  await waitFor(() => expect(rescan).toHaveBeenNthCalledWith(1, true));
  const refreshButton = await screen.findByRole("button", { name: "Refresh balance" }) as HTMLButtonElement;
  await waitFor(() => expect(refreshButton.disabled).toBe(false));
  fireEvent.click(refreshButton);
  await waitFor(() => expect(rescan).toHaveBeenNthCalledWith(2, false));
});
