// Wallet sidebar: brand mark, everyday navigation, and network/lock footer.
// Collapses to an icon rail on narrow desktop windows.

import { networkLabel } from "../app/format";
import { NAV, type View } from "../app/nav";
import {
  IconBalance,
  IconBridge,
  IconConsolidate,
  IconHistory,
  IconLock,
  IconReceive,
  IconSend,
  IconSettings,
  IconUtxos,
} from "./icons";

const ICONS: Record<View, (p: { width?: number }) => JSX.Element> = {
  balance: IconBalance,
  send: IconSend,
  bridge: IconBridge,
  receive: IconReceive,
  history: IconHistory,
  utxos: IconUtxos,
  consolidate: IconConsolidate,
  settings: IconSettings,
};

export function Sidebar({
  view,
  setView,
  network,
  lockable,
  onLock,
}: {
  view: View;
  setView: (v: View) => void;
  network: string;
  lockable?: boolean;
  onLock?: () => void;
}) {
  const netName = networkLabel(network);
  const isTest = netName !== "Mainnet";

  return (
    <aside className="sidebar">
      <div className="brand">
        <span className="mark">
          Spe<b>cie</b>
        </span>
      </div>

      <nav className="nav" aria-label="Wallet">
        {NAV.map((n) => {
          const Icon = ICONS[n.id];
          const active = view === n.id || (n.id === "settings" && (view === "utxos" || view === "consolidate"));
          return (
            <button
              key={n.id}
              className={active ? "active" : ""}
              aria-current={active ? "page" : undefined}
              title={n.label}
              onClick={() => setView(n.id)}
            >
              <Icon />
              <span className="nav-label">{n.label}</span>
            </button>
          );
        })}
      </nav>

      <div className="sidefoot">
        {lockable && onLock && (
          <button className="lockbtn" onClick={onLock} title="Lock wallet">
            <IconLock width={15} />
            <span className="lock-label">Lock wallet</span>
          </button>
        )}
        <span className={`netpill${isTest ? " test" : ""}`} title={`Connected network: ${netName}`}>
          <span className="dot" />
          <span className="netpill-text">{netName}</span>
        </span>
      </div>
    </aside>
  );
}
