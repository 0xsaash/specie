// DEV transport: routes JSON-RPC calls to the in-process fixture walletd.
//
// This makes the build a standalone demo with no node and no Tauri. Everything it returns is
// fabricated, and the UI badges it as DEV.

import { fixtureCall } from "../fixture/walletd";
import { RpcError, type RpcTransport } from "./transport";

/** Transport that answers calls from the fixture walletd with simulated latency. */
export class DevTransport implements RpcTransport {
  readonly label = "DEV fixture";
  readonly isReal = false;

  async call<T>(method: string, params: Record<string, unknown> = {}): Promise<T> {
    await new Promise((r) => setTimeout(r, 90));
    const res = fixtureCall(method, params);
    if (res && typeof res === "object" && "__rpc_error" in (res as object)) {
      const e = res as { __rpc_error: { code: number; message: string } };
      throw new RpcError(e.__rpc_error.code, e.__rpc_error.message);
    }
    return res as T;
  }
}
