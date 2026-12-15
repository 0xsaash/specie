// Balance screen of the wallet UI.
// Shows the spendable-now amount, coins still unlocking, pending outgoing value, the maturing
// coinbase strip, recent activity, and a pill reporting the node's sync and network posture.
// On a regtest backend it also offers a faucet that mines past coinbase maturity.

import { useState } from "react";
import type { View } from "../app/nav";
import { coins, monthDay, shortHash, splitAmount } from "../app/format";
import { COINBASE_MATURITY, INFO_POLL_MS } from "../app/consts";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";
import type { HistoryEntry, MineResult } from "../rpc/types";
import { IconConsolidate, IconReceive, IconSend } from "../components/icons";
import { ErrText } from "../components/ui";

const MATURITY = COINBASE_MATURITY;
const MINE_BLOCKS = COINBASE_MATURITY + 1;

function describe(h: HistoryEntry, tip: number) {
  const coinbase = h.direction === "in" && h.counterparty === "coinbase";
  const desc = coinbase
    ? `Coinbase · block ${h.height.toLocaleString()}`
    : h.direction === "in"
      ? `Received · ${shortHash(h.counterparty, 4)}`
      : `Sent · ${shortHash(h.counterparty, 4)}`;
  const maturing = coinbase ? Math.min(MATURITY, tip - h.height) : MATURITY;
  return { desc, sign: h.direction === "in" ? "+" : "−", mature: maturing >= MATURITY, maturing };
}

export function Balance({ onNav }: { onNav: (v: View) => void }) {
  const bal = useAsync(() => wallet.getbalance(), []);
  const mat = useAsync(() => wallet.listmaturing(), []);
  const spendable = useAsync(() => wallet.listcoins(), []);
  const hist = useAsync(() => wallet.gethistory(), []);
  const info = useAsync(() => wallet.getinfo(), [], INFO_POLL_MS);

  const [mining, setMining] = useState(false);
  const [mined, setMined] = useState<MineResult>();
  const [mineErr, setMineErr] = useState<string>();

  const mine = async () => {
    setMining(true);
    setMineErr(undefined);
    try {
      const r = await wallet.minetowallet(MINE_BLOCKS);
      setMined(r);
      bal.reload();
      mat.reload();
      spendable.reload();
      hist.reload();
    } catch (e) {
      setMineErr((e as Error).message);
    } finally {
      setMining(false);
    }
  };

  const tip = bal.data?.tip ?? 0;
  const availableNow = bal.data?.available_units ?? bal.data?.confirmed_units ?? 0;
  const unlocking = bal.data?.unlocking_units ?? 0;
  const unlockSoon = bal.data?.unlocking_soonest_blocks;
  const amt = splitAmount(availableNow);
  const outputs = spendable.data?.length ?? 0;
  const soon = mat.data?.length ? mat.data.reduce((a, b) => (a.maturity >= b.maturity ? a : b)) : null;
  const rows = hist.data?.slice(0, 4) ?? [];

  return (
    <div className="stagger">
      <div className="hero-top">
        {(() => {
          const n = info.data?.node;
          const real = wallet.backendIsReal;
          const warn = real && (!n || !n.known || !n.network_synced || !!n.chain_mismatch);
          const label = !real ? "dev fixture"
            : !n || !n.known ? "node: unreachable"
            : n.chain_mismatch ? `wrong network: node on ${n.chain || "?"}, wallet on ${n.expected_chain || "?"}`
            : `${n.connections} peer${n.connections === 1 ? "" : "s"} · ${n.network_synced ? "synced" : n.ibd ? "syncing (IBD)" : n.headers !== n.blocks ? "behind its headers" : "under-peered"}`;
          return (
            <span className={`node-pill${!real ? " dev" : warn ? " warn" : ""}`} data-testid="node-pill">
              <span className="dot" />
              {label} · tip {tip.toLocaleString()}
        </span>
          );
        })()}
      </div>

      <div className="hero-amt">
        {amt.whole}
        {(amt.frac || amt.zeros) && (
          <span className="frac">
            .{amt.frac}
            <span className="zeros">{amt.zeros}</span>
          </span>
        )}
        <span className="unit">spec</span>
      </div>
      <div className="hero-sub">
        Available now · {outputs} spendable output{outputs === 1 ? "" : "s"}
      </div>
      {unlocking > 0 && (
        <div className="hero-sub" style={{ color: "var(--gold)" }}>
          ⟳ {coins(unlocking)} spec unlocking
          {typeof unlockSoon === "number" && unlockSoon > 0
            ? ` · spendable in ~${unlockSoon} block${unlockSoon === 1 ? "" : "s"}`
            : ""}
        </div>
      )}
      {!!(bal.data?.pending_out_units && bal.data.pending_out_units > 0) && (
        <div className="hero-sub" style={{ color: "var(--gold)" }}>
          − {coins(bal.data.pending_out_units)} spec pending out (unconfirmed — mine a block to settle)
        </div>
      )}
      <ErrText msg={bal.err} />

      {info.data?.node?.trust && (
        <div className="hero-sub muted trust-note" data-testid="trust-note">{info.data.node.trust}</div>
      )}
      <hr className="rule" />

      {soon && (
        <>
          <div className="mat-head">
            <span className="section-label">Maturing Coinbase</span>
            <span className="mat-count">
              {soon.maturity} <span className="of">/ {MATURITY}</span>
            </span>
          </div>
          <div className="mat-bar">
            <i style={{ width: `${(soon.maturity / MATURITY) * 100}%` }} />
          </div>
          <div className="mat-sub">
            {coins(soon.amount_units)} unlocks in ~{soon.blocks_remaining} blocks
          </div>
          <hr className="rule" />
        </>
      )}

      <div className="actions">
        <button className="action primary" onClick={() => onNav("send")}>
          <IconSend /> Send
        </button>
        <button className="action outline" onClick={() => onNav("receive")}>
          <IconReceive /> Receive
        </button>
        <button className="action outline" onClick={() => onNav("consolidate")}>
          <IconConsolidate /> Consolidate
        </button>
      </div>

      {wallet.backendIsReal && (
        <div className="faucet">
          <button className="lockbtn" onClick={mine} disabled={mining} title="Regtest demo funding — mine coinbase to your own owner, past maturity">
            {mining ? "Mining…" : "＋ Mine to wallet (regtest)"}
          </button>
          {mined && (
            <div className="hero-sub" style={{ marginTop: 6 }}>
              Mined to tip {mined.height.toLocaleString()} · {mined.blocks.length} block(s).
            </div>
          )}
          <ErrText msg={mineErr} />
        </div>
      )}

      <div className="activity">
        <div className="activity-head">
          <span className="section-label">Recent Activity</span>
          <button className="view-all" onClick={() => onNav("history")}>
            View all
          </button>
        </div>
        {rows.length === 0 && <div className="hero-sub">No activity yet.</div>}
        {rows.map((h, i) => {
          const d = describe(h, tip);
          return (
            <div className="act-row" key={`${h.direction}-${h.txid}-${i}`}>
              <span className="act-date">{monthDay(h.time)}</span>
              <span className="act-desc">{d.desc}</span>
              <span className="act-right">
                <span className={`act-amt ${d.sign === "+" ? "pos" : "neg"}`}>
                  {d.sign}
                  {coins(h.amount_units)}
                </span>
                {d.mature ? <span className="check">✓</span> : <span className="mat-tag">{d.maturing}/{MATURITY}</span>}
              </span>
            </div>
          );
        })}
      </div>
    </div>
  );
}
