// Navigation model of the wallet UI.
// Primary sidebar stays focused on everyday actions; Coins (UTXOs) and Consolidate remain
// reachable from Settings -> Advanced and direct routes without cluttering top-level navigation.

export type View = "balance" | "send" | "receive" | "history" | "bridge" | "settings" | "utxos" | "consolidate";

export const NAV: { id: View; label: string }[] = [
  { id: "balance", label: "Home" },
  { id: "send", label: "Send" },
  { id: "receive", label: "Receive" },
  { id: "history", label: "Activity" },
  { id: "bridge", label: "Bridge" },
  { id: "settings", label: "Settings" },
];

export const ALL_VIEWS: View[] = ["balance", "send", "receive", "history", "bridge", "settings", "utxos", "consolidate"];

export const TITLES: Record<View, string> = {
  balance: "Home",
  send: "Send",
  receive: "Receive",
  history: "Activity",
  bridge: "Bridge",
  settings: "Settings",
  utxos: "Coins",
  consolidate: "Combine coins",
};
