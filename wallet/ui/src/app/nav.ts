// Navigation model of the wallet UI.
// Defines the set of top-level views, the sidebar entries in display order, and the page title
// shown for each view.

export type View = "balance" | "send" | "bridge" | "receive" | "history" | "utxos" | "consolidate" | "settings";

export const NAV: { id: View; label: string }[] = [
  { id: "balance", label: "Balance" },
  { id: "send", label: "Send" },
  { id: "bridge", label: "Bridge" },
  { id: "receive", label: "Receive" },
  { id: "history", label: "History" },
  { id: "utxos", label: "UTXOs" },
  { id: "consolidate", label: "Consolidate" },
  { id: "settings", label: "Settings" },
];

export const TITLES: Record<View, string> = {
  balance: "Balance",
  send: "Send",
  bridge: "Bridge out",
  receive: "Receive",
  history: "History",
  utxos: "UTXOs",
  consolidate: "Consolidation",
  settings: "Settings",
};
