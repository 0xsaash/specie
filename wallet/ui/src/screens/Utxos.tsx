import { useState } from "react";
import type { View } from "../app/nav";
import { coins, shortHash } from "../app/format";
import { feeFor } from "../app/coinControlSend";
import { selection, useSelection } from "../app/selection";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";
import type { CoinEntry } from "../rpc/types";
import { Panel } from "../components/ui";
import { coinStatusExplain, coinStatusPill } from "./coinStatus";

// Coin-control screen: lists the wallet's unspent outputs (UTXOs) as a spending surface.
// Ticking coins selects exactly those to spend; they are passed as coins[] to Send.
// Only spendable coins can be ticked; maturing, settling, in-flight and unlocking coins are
// disabled, and a tap on their pill explains why. A footer summarises the selection (count,
// total, estimated fee) and hands it to the Send screen.
/** Lists spendable outputs with checkboxes and forwards the chosen set to the Send screen. */
export function Utxos({ onNav }: { onNav: (v: View) => void }) {
  const list = useAsync(() => wallet.listcoins(), []);
  const sel = useSelection();
  const rows = list.data ?? [];
  const [openExplain, setOpenExplain] = useState<string | null>(null);
  const explainText = coinStatusExplain;

  const selectable = (c: CoinEntry) => c.status === "spendable";
  const selTotal = sel.reduce((s, c) => s + Number(c.value), 0);
  const selFee = sel.length ? feeFor(sel.length, 2) : 0;

  const statusPill = coinStatusPill;

  return (
    <div className="stagger">
      <Panel title={`Spendable outputs · ${rows.length}`}>
        <p className="notice" style={{ marginBottom: 16 }}>
          Tick coins to spend exactly those — fee tracks input count (each xmss-root signature is ~7 KB),
          so fewer, larger coins are cheaper. Leave all unticked and Send will auto-select.
        </p>
        {rows.length === 0 && <div className="muted">No outputs.</div>}
        {rows.map((c) => {
          const on = selection.has(c.coinId);
          const can = selectable(c);
          return (
            <label key={c.coinId} className={`coin-row${on ? " sel" : ""}${can ? "" : " disabled"}`}>
              <input type="checkbox" checked={on} disabled={!can} onChange={() => selection.toggle(c)} />
              <div>
                <div className="coin-amt">
                  {coins(Number(c.value))} <span className="faint">spec</span>
                </div>
                <div className="coin-meta">{shortHash(c.commitment, 10)}</div>
              </div>
              <div style={{ textAlign: "right" }}>
                <div className="k">block {c.height.toLocaleString()}</div>
                <div style={{ marginTop: 6 }}>
                  {can ? (
                    <span className="pill in">{statusPill(c)}</span>
                  ) : (
                    <button
                      type="button"
                      className="pill out pill-btn"
                      title="Tap for why this coin isn't spendable"
                      onClick={(e) => {
                        e.preventDefault();
                        setOpenExplain(openExplain === c.coinId ? null : c.coinId);
                      }}
                    >
                      {statusPill(c)} <span className="pill-q">ⓘ</span>
                    </button>
                  )}
                </div>
              </div>
              {openExplain === c.coinId && !can && (
                <div className="coin-explain" onClick={(e) => e.preventDefault()}>
                  {explainText(c)}
                </div>
              )}
            </label>
          );
        })}
      </Panel>

      {sel.length > 0 && (
        <div className="select-bar">
          <div className="sum">
            <span>
              <b>{sel.length}</b> selected
            </span>
            <span>
              total <b>{coins(selTotal)}</b>
            </span>
            <span>
              est. fee <b>{coins(selFee)}</b>
            </span>
          </div>
          <div className="actions">
            <button className="btn ghost" onClick={() => selection.clear()}>
              Clear
            </button>
            <button className="btn primary" onClick={() => onNav("send")}>
              Send selected →
            </button>
          </div>
        </div>
      )}
    </div>
  );
}
