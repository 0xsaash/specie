// Test that the HTTP transport carries the per-session CSRF token in X-Specie-Session.
// The custom header forces a CORS preflight on cross-origin POSTs, which the proxy refuses, and
// the proxy also validates the token. With no token configured the header is omitted.
import { afterEach, describe, expect, it, vi } from "vitest";
import { HttpTransport } from "./httpTransport";

afterEach(() => { vi.unstubAllGlobals(); vi.restoreAllMocks(); });

function mockFetch() {
  const fn = vi.fn(async () => ({ ok: true, status: 200, json: async () => ({ jsonrpc: "2.0", id: 1, result: {} }) }) as unknown as Response);
  vi.stubGlobal("fetch", fn);
  return fn;
}
const headersOf = (fn: ReturnType<typeof mockFetch>) => {
  const call = fn.mock.calls[0] as unknown as [string, RequestInit];
  return call[1].headers as Record<string, string>;
};

describe("HttpTransport CSRF session token", () => {
  it("sends X-Specie-Session when a token is configured", async () => {
    const fetchSpy = mockFetch();
    await new HttpTransport("/rpc", "deadbeef-token").call("getinfo");
    expect(headersOf(fetchSpy)["x-specie-session"]).toBe("deadbeef-token");
  });

  it("omits the token header when none is configured", async () => {
    const fetchSpy = mockFetch();
    await new HttpTransport("/rpc").call("getinfo");
    expect(headersOf(fetchSpy)["x-specie-session"]).toBeUndefined();
  });
});
