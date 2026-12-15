/// <reference types="vite/client" />
// Type declarations for the Vite environment of the wallet UI.
// Declares the optional VITE_WALLETD_ENDPOINT and VITE_WALLETD_COOKIE variables that point the
// UI at a walletd instance and supply its auth cookie.

interface ImportMetaEnv {
  readonly VITE_WALLETD_ENDPOINT?: string;
  readonly VITE_WALLETD_COOKIE?: string;
}
interface ImportMeta {
  readonly env: ImportMetaEnv;
}
