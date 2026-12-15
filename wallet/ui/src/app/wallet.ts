// The single WalletClient the whole UI uses; transport selection happens here and nowhere else.
// Under the Tauri desktop shell it talks to the local specie-walletd over secure IPC. In a plain
// browser it uses an HTTP proxy if configured, or the in-process fixture in a dev build.
// No screen changes with the transport.

import { WalletClient } from "./../rpc/client";
import { DevTransport } from "./../rpc/devTransport";
import { HttpTransport } from "./../rpc/httpTransport";
import { TauriTransport } from "./../rpc/tauriTransport";
import type { RpcTransport } from "./../rpc/transport";

const WALLETD_ENDPOINT = import.meta.env.VITE_WALLETD_ENDPOINT ?? "127.0.0.1:18645";
const WALLETD_COOKIE = import.meta.env.VITE_WALLETD_COOKIE ?? "";

const WALLETD_HTTP = import.meta.env.VITE_WALLETD_HTTP ?? "";

export type Backend = "http" | "tauri" | "dev" | "none";

/** Picks the wallet backend: Tauri first, then HTTP proxy, then dev fixture, else none. */
export function selectBackend(inputs: { http: boolean; underTauri: boolean; dev: boolean }): Backend {
  if (inputs.underTauri) return "tauri";
  if (inputs.http) return "http";
  if (inputs.dev) return "dev";
  return "none";
}

function makeTransport(): RpcTransport {
  const underTauri =
    typeof window !== "undefined" && ("__TAURI_INTERNALS__" in window || "__TAURI__" in window);
  switch (selectBackend({ http: WALLETD_HTTP.length > 0, underTauri, dev: import.meta.env.DEV })) {
    case "http":
      return new HttpTransport(WALLETD_HTTP, import.meta.env.VITE_WALLETD_HTTP_TOKEN ?? "");
    case "tauri":
      return new TauriTransport(WALLETD_ENDPOINT, WALLETD_COOKIE);
    case "dev":
      return new DevTransport();
    case "none":
      throw new Error(
        "no wallet backend: not running under Tauri, no walletd HTTP proxy, and the DEV fixture is unavailable in a production build",
      );
  }
}

export const wallet = new WalletClient(makeTransport());
