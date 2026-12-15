// Tests for the node status pill and trust note on the Balance screen.
// The pill states what the node reports (peers, synced, initial block download, under-peered,
// unreachable, wrong network) rather than an unconditional "synced", and the trust sentence
// sits beside the balance. Runs the real component with getinfo mocked.
import { afterEach, describe, expect, it, vi } from "vitest";
import { cleanup, render, screen, waitFor } from "@testing-library/react";
import { Balance } from "./Balance";
import { wallet } from "../app/wallet";
import type { WalletInfo } from "../rpc/types";

afterEach(() => { cleanup(); vi.restoreAllMocks(); });

const TRUST = "Confirmations are reported by your node; this wallet verifies no proof-of-work. Treat a received payment as final only if the node is your own, fully synced and peered, or you have verified it independently (an explorer, or the reserve-verification page).";
function info(node: Partial<WalletInfo["node"]>): WalletInfo {
  return {
    network: "rspc", node_endpoint: "127.0.0.1:18443", tip: 1000, backend: "walletd", scanned_height: 1000, syncing: false,
    node: { endpoint: "127.0.0.1:18443", loopback: true, known: true, ibd: false, blocks: 1000, headers: 1000, connections: 8, min_peers: 3, network_synced: true, trust: TRUST, ...node },
  } as WalletInfo;
}

describe("Balance node pill + trust note", () => {
  it("states the node's reported posture, not an unconditional 'synced'", async () => {
    vi.spyOn(wallet, "backendIsReal", "get").mockReturnValue(true);
    vi.spyOn(wallet, "getinfo").mockResolvedValue(info({ connections: 1, network_synced: false }));
    render(<Balance onNav={() => {}} />);
    const pill = await screen.findByTestId("node-pill");
    await waitFor(() => expect(pill.textContent).toMatch(/1 peer · under-peered/));
    expect(pill.className).toMatch(/warn/);
    expect(pill.textContent).not.toMatch(/my node · synced/);
    expect((await screen.findByTestId("trust-note")).textContent).toBe(TRUST);
  });

  it("shows synced + peers for a healthy node, and warns on IBD / unreachable", async () => {
    vi.spyOn(wallet, "backendIsReal", "get").mockReturnValue(true);
    const gi = vi.spyOn(wallet, "getinfo").mockResolvedValue(info({}));
    const { unmount } = render(<Balance onNav={() => {}} />);
    const pill = await screen.findByTestId("node-pill");
    await waitFor(() => expect(pill.textContent).toMatch(/8 peers · synced/));
    expect(pill.className).not.toMatch(/warn/);
    unmount();
    gi.mockResolvedValue(info({ ibd: true, blocks: 900, network_synced: false }));
    const r2 = render(<Balance onNav={() => {}} />);
    await waitFor(() => expect(r2.getByTestId("node-pill").textContent).toMatch(/syncing \(IBD\)/));
    r2.unmount();
    gi.mockResolvedValue(info({ known: false, network_synced: false }));
    const r3 = render(<Balance onNav={() => {}} />);
    await waitFor(() => expect(r3.getByTestId("node-pill").textContent).toMatch(/node: unreachable/));
    expect(r3.getByTestId("node-pill").className).toMatch(/warn/);
  });

  it("warns 'wrong network' when the node's chain differs from the wallet's configured chain", async () => {
    vi.spyOn(wallet, "backendIsReal", "get").mockReturnValue(true);
    vi.spyOn(wallet, "getinfo").mockResolvedValue(info({ chain: "main", expected_chain: "regtest", chain_mismatch: true }));
    render(<Balance onNav={() => {}} />);
    const pill = await screen.findByTestId("node-pill");
    await waitFor(() => expect(pill.textContent).toMatch(/wrong network: node on main, wallet on regtest/));
    expect(pill.className).toMatch(/warn/);
    expect(pill.textContent).not.toMatch(/8 peers · synced/);
  });
});
