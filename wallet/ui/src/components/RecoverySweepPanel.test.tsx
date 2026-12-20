import { afterEach, describe, expect, it, vi } from "vitest";
import { cleanup, fireEvent, render, screen } from "@testing-library/react";
import { RecoverySweepPanel } from "./RecoverySweepPanel";
import { wallet } from "../app/wallet";

afterEach(() => { cleanup(); vi.restoreAllMocks(); });

const SRC = "rspc1sourceaddr";
const DST = "rspc1freshdest";
const QID = "ef".repeat(32);

describe("RecoverySweepPanel — unsigned disaster recovery preview", () => {
  it("quotes an evacuation batch and displays the operator terminal command", async () => {
    const spy = vi.spyOn(wallet, "previewrecoverysweep").mockResolvedValueOnce({
      network: "regtest",
      account: 0,
      source: SRC,
      tip: 420,
      tip_hash: "aa".repeat(32),
      expiry_height: 2436,
      quote_id: QID,
      input_slots: [7],
      inputs: ["bb".repeat(32)],
      outputs: [{ address: DST, minimum_units: 49_990_000 }],
      fee_ceiling_units: 10_000,
      remaining_inputs: 0,
      pending_inputs: 0,
      known_recovery_leaves: 0,
      account_recovery_observed: false,
      recorded_payments: [],
    });

    render(<RecoverySweepPanel />);
    fireEvent.change(screen.getByPlaceholderText(/scanned address/), { target: { value: SRC } });
    fireEvent.change(screen.getByPlaceholderText(/fresh receiving address/), { target: { value: DST } });
    fireEvent.click(screen.getByRole("button", { name: /Preview recovery sweep/ }));

    expect(await screen.findByText(QID)).toBeTruthy();
    expect(spy).toHaveBeenCalledWith(SRC, DST);
    expect(screen.getByText(/49\.99 SPC → rspc1freshdest/)).toBeTruthy();
    expect(screen.getByText(new RegExp(`signrecoverysweep "${SRC}" "${DST}" "${QID}"`))).toBeTruthy();

    // Medium #3 regression: editing destination invalidates the quote and CLI command immediately.
    fireEvent.change(screen.getByPlaceholderText(/fresh receiving address/), { target: { value: '"; rm -rf /' } });
    expect(screen.queryByText(QID)).toBeNull();
    expect(screen.queryByText(/signrecoverysweep/)).toBeNull();
  });

  it("surfaces daemon refusal when destination belongs to the recovered seed", async () => {
    vi.spyOn(wallet, "previewrecoverysweep").mockRejectedValueOnce(
      new Error("RECOVERY_DESTINATION_OWNED: choose a destination independent of the recovered seed"),
    );

    render(<RecoverySweepPanel />);
    fireEvent.change(screen.getByPlaceholderText(/scanned address/), { target: { value: SRC } });
    fireEvent.change(screen.getByPlaceholderText(/fresh receiving address/), { target: { value: SRC } });
    fireEvent.click(screen.getByRole("button", { name: /Preview recovery sweep/ }));

    expect(await screen.findByText(/RECOVERY_DESTINATION_OWNED/)).toBeTruthy();
  });
});
