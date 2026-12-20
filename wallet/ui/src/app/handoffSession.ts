import type { RetiredHandoffPackage } from "../rpc/types";

// In-memory store so a retired activation package survives the Settings -> Unlock transition
// when walletd locks the retired source on the next getinfo poll.
let retiredPackage: RetiredHandoffPackage | null = null;

export function setRetiredHandoffPackage(pkg: RetiredHandoffPackage | null) {
  retiredPackage = pkg;
}

export function getRetiredHandoffPackage(): RetiredHandoffPackage | null {
  return retiredPackage;
}
