// Wallet sidebar: brand mark, navigation buttons for each view, and a footer.
// The footer holds an optional lock button and a pill showing the connected network.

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
  return (
    <aside className="sidebar">
      <div className="brand">
        <span className="mark">
          Spe<b>cie</b>
        </span>
      </div>

      <nav className="nav">
        {NAV.map((n) => {
          const Icon = ICONS[n.id];
          return (
            <button key={n.id} className={view === n.id ? "active" : ""} onClick={() => setView(n.id)}>
              <Icon />
              {n.label}
            </button>
          );
        })}
      </nav>

      <div className="sidefoot">
        {lockable && onLock && (
          <button className="lockbtn" onClick={onLock}>
            <IconLock width={14} /> Lock wallet
          </button>
        )}
        <span className="netpill">
          <span className="dot" /> {network}
        </span>
      </div>
    </aside>
  );
}
