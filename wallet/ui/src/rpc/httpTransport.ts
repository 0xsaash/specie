// HTTP transport: POSTs JSON-RPC to a same-origin endpoint (default /rpc) that a proxy forwards
// to the local walletd with cookie auth.
//
// Used for browser-based end-to-end tests against the real walletd, where the Tauri invoke path
// is unavailable. Selected via VITE_WALLETD_HTTP.
import { RpcError, type RpcTransport } from "./transport";

/** Transport that sends JSON-RPC over fetch, with an optional session token header. */
export class HttpTransport implements RpcTransport {
  readonly isReal = true;
  readonly label: string;

  constructor(private url: string, private sessionToken: string = "") {
    this.label = `walletd(http)@${url}`;
  }

  async call<T>(method: string, params: Record<string, unknown> = {}): Promise<T> {
    let res: Response;
    const headers: Record<string, string> = { "content-type": "application/json" };
    // The custom header forces a CORS preflight, so other origins cannot drive /rpc.
    if (this.sessionToken) headers["x-specie-session"] = this.sessionToken;
    try {
      res = await fetch(this.url, {
        method: "POST",
        headers,
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
      });
    } catch (e) {
      throw new RpcError(-32000, `walletd http transport: ${(e as Error)?.message ?? e}`);
    }
    if (!res.ok) throw new RpcError(-32000, `walletd http ${res.status}`);
    const j = (await res.json()) as { result?: T; error?: { code?: number; message?: string } };
    if (j.error) throw new RpcError(j.error.code ?? -32000, j.error.message ?? "walletd error");
    return j.result as T;
  }
}
