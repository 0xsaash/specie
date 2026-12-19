// Tauri transport: the real path from the wallet UI to the local specie-walletd.
// It proxies JSON-RPC through the Rust `walletd_rpc` command, which holds the cookie and does the
// HTTP. The client and screens above it see only the RpcTransport interface.
// Console logging is development-only, and secret-bearing methods are redacted.

import { RpcError, type RpcTransport } from "./transport";

// Methods whose params or response carry a passphrase or BIP39 mnemonic; never log these.
const SECRET_METHODS: ReadonlySet<string> = new Set([
  "walletunlock",
  "createwallet",
  "importmnemonic",
  "exportmnemonic",
  "vaultsetlocation",
  "retirehandoff",
  "activatehandoff",
  "generatemnemonic",
  "walletpassphrasechange",
]);

/** Returns a value safe to log: a redaction marker for secret-bearing methods, else the payload. */
export function logSafe(method: string, payload: unknown): unknown {
  return SECRET_METHODS.has(method) ? "[redacted]" : payload;
}

/** RpcTransport that forwards every call to walletd through the Tauri `walletd_rpc` command. */
export class TauriTransport implements RpcTransport {
  readonly isReal = true;
  readonly label: string;

  constructor(endpoint: string, _cookiePath: string) {
    this.label = `walletd@${endpoint}`;
  }

  async call<T>(method: string, params: Record<string, unknown> = {}): Promise<T> {
    const { invoke } = await import("@tauri-apps/api/core");
    const t0 = performance.now();
    if (import.meta.env.DEV) console.debug(`[walletd] -> ${method}`, logSafe(method, params));
    try {
      const res = (await invoke<T>("walletd_rpc", { method, params })) as T;
      if (import.meta.env.DEV)
        console.debug(`[walletd] <- ${method} ok (${Math.round(performance.now() - t0)}ms)`, logSafe(method, res));
      return res;
    } catch (e) {
      const msg = typeof e === "string" ? e : (e as Error)?.message ?? "walletd error";
      console.error(`[walletd] <- ${method} FAILED (${Math.round(performance.now() - t0)}ms): ${msg}`);
      throw new RpcError(-32000, msg);
    }
  }
}
