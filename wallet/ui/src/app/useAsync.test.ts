// Tests for useAsync polling.
// useAsync(fn, deps, pollMs) re-runs fn on the interval so long-lived status views stay live.
// Without pollMs it fetches exactly once, on mount. Background polls are quiet: they never set
// loading back to true. Uses fake timers; waitFor deadlocks under them, so tests flush explicitly.
import { afterEach, beforeEach, describe, expect, it, vi } from "vitest";
import { act, renderHook } from "@testing-library/react";
import { useAsync } from "./useAsync";

beforeEach(() => vi.useFakeTimers());
afterEach(() => vi.useRealTimers());

const flush = (ms = 0) => act(async () => { await vi.advanceTimersByTimeAsync(ms); });

describe("useAsync polling", () => {
  it("pollMs > 0 re-runs fn on the interval and updates data in place", async () => {
    let n = 0;
    const fn = vi.fn(() => Promise.resolve(n++));
    const { result } = renderHook(() => useAsync(fn, [], 1000));
    await flush();
    expect(result.current.data).toBe(0);
    await flush(1000);
    expect(result.current.data).toBe(1);
    await flush(1000);
    expect(result.current.data).toBe(2);
    expect(fn).toHaveBeenCalledTimes(3);
  });

  it("pollMs omitted (default 0) fetches exactly once — no interval (flip-verify)", async () => {
    const fn = vi.fn(() => Promise.resolve("x"));
    renderHook(() => useAsync(fn, []));
    await flush();
    expect(fn).toHaveBeenCalledTimes(1);
    await flush(60_000);
    expect(fn).toHaveBeenCalledTimes(1);
  });

  it("background polls are QUIET — they don't flip loading back to true (no spinner flash)", async () => {
    const fn = vi.fn(() => Promise.resolve(1));
    const { result } = renderHook(() => useAsync(fn, [], 1000));
    await flush();
    expect(result.current.loading).toBe(false);
    await flush(1000);
    expect(result.current.loading).toBe(false);
  });
});
