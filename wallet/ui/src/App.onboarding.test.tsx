// Tests the onboarding latch, the lock override and backup resume in the App gate.
// Onboarding stays mounted until its own completion callback, even though createwallet flips
// needs_setup and markbackupdone clears backup_pending well before the last steps. Only a daemon
// reporting LOCKED overrides the latch: Unlock replaces onboarding and drops the phrase, and the
// durable backup_pending flag then decides whether to resume. The unlock passphrase never leaves
// the Unlock screen, so a resumed backup asks for it again.
// Runs over the real App with a fake clock; INFO_POLL_MS is advanced explicitly.
import { afterEach, beforeEach, describe, expect, it, vi } from "vitest";
import { act, cleanup, fireEvent, render, screen } from "@testing-library/react";
import App from "./App";
import { wallet } from "./app/wallet";
import { INFO_POLL_MS } from "./app/consts";
import type { WalletInfo } from "./rpc/types";

afterEach(() => { cleanup(); vi.restoreAllMocks(); vi.useRealTimers(); });
beforeEach(() => { vi.useFakeTimers({ shouldAdvanceTime: true }); });
const flush = (ms = 0) => act(async () => { await vi.advanceTimersByTimeAsync(ms); });
const poll = () => flush(INFO_POLL_MS + 100);

const PHRASE = Array(12).fill("ridge").join(" ");
const NO_WALLET: WalletInfo = { network: "rspc", node_endpoint: "127.0.0.1:18443", tip: 10, backend: "walletd", locked: true, lockable: true, needs_setup: true, backup_pending: false } as WalletInfo;

function daemon(init: Partial<WalletInfo>) {
  const d = { ...NO_WALLET, ...init };
  vi.spyOn(wallet, "backendIsReal", "get").mockReturnValue(true);
  vi.spyOn(wallet, "getinfo").mockImplementation(async () => ({ ...d }));
  vi.spyOn(wallet, "createwallet").mockImplementation(async () => { d.needs_setup = false; d.locked = false; d.backup_pending = true; return { mnemonic: PHRASE, words: 12, address: "rspc1x" } as never; });
  vi.spyOn(wallet, "walletunlock").mockImplementation(async () => { d.locked = false; return { unlocked: true } as never; });
  vi.spyOn(wallet, "exportmnemonic").mockResolvedValue({ mnemonic: PHRASE } as never);
  vi.spyOn(wallet, "markbackupdone").mockImplementation(async () => { d.backup_pending = false; return { backup_pending: false } as never; });
  return d;
}
const createToPhrase = async () => {
  fireEvent.click(screen.getByRole("button", { name: /Create a new wallet/i }));
  fireEvent.change(screen.getByPlaceholderText(/^Passphrase/), { target: { value: "hunter2!!" } });
  fireEvent.change(screen.getByPlaceholderText("Confirm passphrase"), { target: { value: "hunter2!!" } });
  fireEvent.click(screen.getByRole("button", { name: /Create wallet/i }));
  await flush();
  expect(screen.getByText(/Your recovery phrase/i)).toBeTruthy();
};
const confirmBackup = async () => {
  fireEvent.click(screen.getByRole("button", { name: /written it down/i }));
  for (const el of screen.getAllByPlaceholderText(/^word \d+$/)) fireEvent.change(el, { target: { value: "ridge" } });
  fireEvent.click(screen.getByRole("button", { name: /Confirm & continue/i }));
  await flush();
  expect(screen.getByText(/Set up your vault/i)).toBeTruthy();
};
const resumeToPhrase = async () => {
  expect(screen.queryByRole("button", { name: /Create a new wallet/i })).toBeNull();
  expect(screen.getByText(/Finish your backup/i)).toBeTruthy();
  fireEvent.change(screen.getByPlaceholderText("Passphrase"), { target: { value: "hunter2!!" } });
  fireEvent.click(screen.getByRole("button", { name: /Show my recovery phrase/i }));
  await flush();
  expect(wallet.exportmnemonic).toHaveBeenCalledWith("hunter2!!");
  expect(screen.getByText(/Your recovery phrase/i)).toBeTruthy();
};

describe("onboarding latch, lock override, resume", () => {
  it("fresh: no-wallet (needs_setup+locked) is onboarding, and it survives every poll until completion", async () => {
    daemon({});
    render(<App />); await flush();
    expect(screen.queryByText(/Wallet locked/i)).toBeNull();
    await createToPhrase();
    await poll();
    expect(screen.queryByText(/Your recovery phrase/i)).toBeTruthy();
    await confirmBackup();
    await poll();
    expect(screen.queryByText(/Set up your vault/i)).toBeTruthy();
  });

  it("resume: unlocked+backup_pending asks for the passphrase, re-exports, and stays mounted past the confirmation; completion releases only after the re-read", async () => {
    const d = daemon({ needs_setup: false, locked: false, backup_pending: true });
    render(<App />); await flush();
    await resumeToPhrase();
    await confirmBackup();
    await poll();
    expect(screen.queryByText(/Set up your vault/i)).toBeTruthy();
    d.backup_pending = false;
    fireEvent.click(screen.getByRole("checkbox"));
    fireEvent.click(screen.getByRole("button", { name: /^Continue$/i }));
    await flush();
    expect(screen.getByText(/How Specie is different/i)).toBeTruthy();
    expect(screen.getByText(/point of no return/i)).toBeTruthy();
    expect(screen.getByText(/expires and the coins return to you/i)).toBeTruthy();
    let release: (v: WalletInfo) => void = () => {};
    vi.spyOn(wallet, "getinfo").mockImplementation(() => new Promise<WalletInfo>((r) => { release = r; }));
    fireEvent.click(screen.getByRole("button", { name: /Open wallet/i }));
    await flush();
    expect(screen.queryByText(/Finish your backup/i)).toBeNull();
    expect(screen.getByText(/How Specie is different/i)).toBeTruthy();
    await act(async () => { release({ ...d }); });
    await flush();
    expect(screen.queryByText(/How Specie is different/i)).toBeNull();
    expect(screen.queryByText(/Finish your backup/i)).toBeNull();
  });

  it("lock override: the daemon locking while the phrase is shown replaces onboarding with Unlock (phrase gone); the unlock resumes via backup_pending and asks for the passphrase again", async () => {
    const d = daemon({});
    render(<App />); await flush();
    await createToPhrase();
    expect(screen.getAllByText("ridge").length).toBe(12);
    d.locked = true;
    await poll();
    expect(screen.getByText(/Wallet locked/i)).toBeTruthy();
    expect(screen.queryByText(/Your recovery phrase/i)).toBeNull();
    expect(screen.queryAllByText("ridge").length).toBe(0);
    fireEvent.change(screen.getByPlaceholderText("Passphrase"), { target: { value: "hunter2!!" } });
    fireEvent.click(screen.getByRole("button", { name: /^Unlock$/i }));
    await flush();
    expect(wallet.exportmnemonic).not.toHaveBeenCalled();
    await resumeToPhrase();
  });

  it("ordinary unlock with the backup done goes to the shell — no onboarding, no export", async () => {
    daemon({ needs_setup: false, locked: true, backup_pending: false });
    render(<App />); await flush();
    fireEvent.change(screen.getByPlaceholderText("Passphrase"), { target: { value: "hunter2!!" } });
    fireEvent.click(screen.getByRole("button", { name: /^Unlock$/i }));
    await flush();
    expect(screen.queryByText(/Wallet locked/i)).toBeNull();
    expect(screen.queryByText(/Finish your backup/i)).toBeNull();
    expect(screen.queryByText(/Welcome/i)).toBeNull();
    expect(wallet.exportmnemonic).not.toHaveBeenCalled();
  });

  it("a failed markbackupdone keeps the verify step (the daemon still reports backup_pending)", async () => {
    daemon({ needs_setup: false, locked: false, backup_pending: true });
    vi.spyOn(wallet, "markbackupdone").mockRejectedValue(new Error("wallet is locked"));
    render(<App />); await flush();
    await resumeToPhrase();
    fireEvent.click(screen.getByRole("button", { name: /written it down/i }));
    for (const el of screen.getAllByPlaceholderText(/^word \d+$/)) fireEvent.change(el, { target: { value: "ridge" } });
    fireEvent.click(screen.getByRole("button", { name: /Confirm & continue/i }));
    await flush();
    expect(screen.getByText(/Could not record the backup/i)).toBeTruthy();
    expect(screen.getByText(/Confirm your backup/i)).toBeTruthy();
  });
});
