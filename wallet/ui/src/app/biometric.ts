// Biometric (Touch ID) unlock: a thin TypeScript wrapper over the Tauri commands in the desktop shell.
// The passphrase is stored in the OS keychain and flows from the shell to walletd; it never enters
// the webview. Only available under the Tauri shell with a real backend; in the browser or fixture
// build every call is a no-op.

import type { UnlockResult } from "../rpc/types";

const COOKIE = import.meta.env.VITE_WALLETD_COOKIE ?? "";

function underTauri(): boolean {
  return typeof window !== "undefined" && ("__TAURI_INTERNALS__" in window || "__TAURI__" in window) && COOKIE.length > 0;
}

async function inv<T>(cmd: string, args?: Record<string, unknown>): Promise<T> {
  const { invoke } = await import("@tauri-apps/api/core");
  return invoke<T>(cmd, args);
}

/** Biometric unlock operations: availability, stored-secret check, remember, forget and unlock. */
export const biometric = {
  available: async () => (underTauri() ? inv<boolean>("biometric_supported") : false),
  hasSecret: async () => (underTauri() ? inv<boolean>("biometric_has_secret") : false),
  remember: (passphrase: string) => inv<void>("biometric_remember", { passphrase }),
  forget: () => inv<void>("biometric_forget"),
  unlock: () => inv<UnlockResult>("biometric_unlock"),
};
