// Checks the Copy component's clipboard handling.
// A secret copy (such as a seed phrase) writes the text, then wipes the clipboard after the timeout.
// A non-secret copy (address, invoice) never wipes the clipboard.
import { afterEach, beforeEach, describe, expect, it, vi } from "vitest";
import { cleanup, fireEvent, render, screen, waitFor } from "@testing-library/react";
import { Copy } from "./ui";

let writeText: ReturnType<typeof vi.fn>;

beforeEach(() => {
  writeText = vi.fn().mockResolvedValue(undefined);
  Object.defineProperty(navigator, "clipboard", { value: { writeText }, configurable: true });
});
afterEach(() => cleanup());

describe("Copy — secret clipboard auto-clear (#3)", () => {
  it("a SECRET copy writes the text, then wipes the clipboard after clearAfterMs", async () => {
    render(<Copy text="SEED PHRASE HERE" secret clearAfterMs={30} />);
    fireEvent.click(screen.getByRole("button"));
    await waitFor(() => expect(writeText).toHaveBeenCalledWith("SEED PHRASE HERE"));
    await waitFor(() => expect(writeText).toHaveBeenCalledWith(""), { timeout: 500 });
  });

  it("clears a copied phrase when the view closes", async () => {
    const view = render(<Copy text="example phrase" secret />);
    fireEvent.click(screen.getByRole("button"));
    await screen.findByText("Copied — auto-clears");
    view.unmount();
    expect(writeText).toHaveBeenLastCalledWith("");
  });

  it("clears a secret when its pending write completes after navigation", async () => {
    let finish!: () => void;
    writeText.mockImplementationOnce(() => new Promise<void>((resolve) => { finish = resolve; }));
    const view = render(<Copy text="example phrase" secret />);
    fireEvent.click(screen.getByRole("button"));
    view.unmount();
    finish();
    await waitFor(() => expect(writeText).toHaveBeenLastCalledWith(""));
  });

  it("a NON-secret copy writes the text and NEVER wipes the clipboard", async () => {
    render(<Copy text="rspc1qaddress" clearAfterMs={30} />);
    fireEvent.click(screen.getByRole("button"));
    await waitFor(() => expect(writeText).toHaveBeenCalledWith("rspc1qaddress"));
    await new Promise((r) => setTimeout(r, 120));
    expect(writeText).not.toHaveBeenCalledWith("");
  });
});
