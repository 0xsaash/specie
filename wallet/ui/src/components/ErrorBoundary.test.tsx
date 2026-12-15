// Checks that the root ErrorBoundary turns a child render crash into a recoverable UI.
// The fallback shows the error with "Try again" and "Reload interface" instead of a blank window,
// and "Try again" re-renders the children once the fault clears.
import { afterEach, beforeEach, describe, expect, it, vi } from "vitest";
import { cleanup, fireEvent, render, screen } from "@testing-library/react";
import { ErrorBoundary } from "./ErrorBoundary";

function Boom({ boom }: { boom: { current: boolean } }) {
  if (boom.current) throw new Error("kaboom in a screen");
  return <div>screen is fine</div>;
}

let errSpy: ReturnType<typeof vi.spyOn>;
beforeEach(() => {
  errSpy = vi.spyOn(console, "error").mockImplementation(() => {});
});
afterEach(() => {
  errSpy.mockRestore();
  cleanup();
});

describe("ErrorBoundary — root crash recovery", () => {
  it("catches a child render crash and shows the recoverable fallback instead of unmounting to blank", () => {
    const boom = { current: true };
    render(
      <ErrorBoundary>
        <Boom boom={boom} />
      </ErrorBoundary>,
    );
    expect(screen.getByRole("alert")).toBeTruthy();
    expect(screen.getByText("Something went wrong")).toBeTruthy();
    expect(screen.getByText(/kaboom in a screen/)).toBeTruthy();
    expect(screen.getByText("Try again")).toBeTruthy();
    expect(screen.getByText("Reload interface")).toBeTruthy();
  });

  it("'Try again' resets the boundary and re-renders the children once the fault clears", () => {
    const boom = { current: true };
    render(
      <ErrorBoundary>
        <Boom boom={boom} />
      </ErrorBoundary>,
    );
    expect(screen.getByText("Something went wrong")).toBeTruthy();
    boom.current = false;
    fireEvent.click(screen.getByText("Try again"));
    expect(screen.getByText("screen is fine")).toBeTruthy();
    expect(screen.queryByText("Something went wrong")).toBeNull();
  });
});
