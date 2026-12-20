// Coins (UTXO) control screen — reachable from Settings -> Advanced.
// Lets power users pick specific unspent coins for Send; leave unchecked for automatic selection.

import { useState } from "react";
import type { View } from "../app/nav";
import { coins, coinsExact, shortHash, ticker } from "../app/format";
import { feeFor } from "../app/coinControlSend";
import { selection, useSelection } from "../app/selection";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";
import type { CoinEntry } from "../rpc/types";
import { Panel } from "../components/ui";
import { coinStatusExplain, coinStatusPill } from "./coinStatus";

export function Utxos({ onNav, network }: { onNav: (v: View) => void; network?: string }) {
  const unit = ticker(network);
  const list = useAsync(() => wallet.listcoins(), []);
  const sel = useSelection();
  const rows = list.data ?? [];
  const [openExplain, setOpenExplain] = useState<string | null>(null);

  const selectable = (c: CoinEntry) => c.status === "spendable";
  const selTotal = sel.reduce((s, c) => s + Number(c.value), 0);
  const selFee = sel.length ? feeFor(sel.length, 2) : 0;

  return (
    <div className="stagger">
      <Panel title={`Coins · ${rows.length}`}>
        <p className="k" style={{ marginBottom: 14 }}>
          Select specific coins to spend, or leave everything unchecked to let Send choose automatically.
          Fewer, larger coins cost less in fees.
        </p>
        {rows.length === 0 && <div className="muted">No coins in this wallet yet.</div>}
        {rows.map((c) => {
          const on = selection.has(c.coinId);
          const can = selectable(c);
          return (
            <label key={c.coinId} className={`coin-row${on ? " sel" : ""}${can ? "" : " disabled"}`}>
              <input type="checkbox" checked={on} disabled={!can} onChange={() => selection.toggle(c)} />
              <div>
                <div className="coin-amt" title={`${coinsExact(Number(c.value))} ${unit}`}>
                  {coins(Number(c.value))} <span className="faint">{unit}</span>
                </div>
                <div className="coin-meta">{shortHash(c.commitment, 10)}</div>
              </div>
              <div style={{ textAlign: "right" }}>
                <div className="k">Block {c.height.toLocaleString()}</div>
                <div style={{ marginTop: 5 }}>
                  {can ? (
                    <span className="pill in">{coinStatusPill(c)}</span>
                  ) : (
                    <button
                      type="button"
                      className="pill out pill-btn"
                      title="Why this coin is not spendable yet"
                      onClick={(e) => {
                        e.preventDefault();
                        setOpenExplain(openExplain === c.coinId ? null : c.coinId);
                      }}
                    >
                      {coinStatusPill(c)} <span className="pill-q">ⓘ</span>
                    </button>
                  )}
                </div>
              </div>
              {openExplain === c.coinId && !can && (
                <div className="coin-explain" onClick={(e) => e.preventDefault()}>
                  {coinStatusExplain(c)}
                </div>
              )}
            </label>
          );
        })}
      </Panel>

      {sel.length > 0 && (
        <div className="select-bar">
          <div className="sum">
            <span><b>{sel.length}</b> selected</span>
            <span>Total <b>{coins(selTotal)} {unit}</b></span>
            <span>Est. fee <b>{coinsExact(selFee)} {unit}</b></span>
          </div>
          <div className="actions">
            <button className="btn ghost" onClick={() => selection.clear()}>Clear</button>
            <button className="btn primary" onClick={() => onNav("send")}>Send selected →</button>
          </div>
        </div>
      )}
    </div>
  );
}
