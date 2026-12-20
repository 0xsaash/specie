// Home (Balance) screen of the wallet UI.
// Presents the spendable balance with 3-decimal clarity and a network-aware ticker (SPC / tSPC / rSPC),
// Send and Receive primary actions, node sync posture, maturing rewards, and recent activity.

import { useState } from "react";
import type { View } from "../app/nav";
import { coins, coinsExact, monthDay, shortHash, splitAmount, ticker } from "../app/format";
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
    ? "Mining reward"
    : h.direction === "in"
      ? `Received · ${shortHash(h.counterparty, 4)}`
      : h.kind === "bridge"
        ? "Bridged out"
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

  const unit = ticker(info.data?.network);
  const tip = bal.data?.tip ?? 0;
  const availableNow = bal.data?.available_units ?? bal.data?.confirmed_units ?? 0;
  const unlocking = bal.data?.unlocking_units ?? 0;
  const unlockSoon = bal.data?.unlocking_soonest_blocks;
  const pendingOut = bal.data?.pending_out_units ?? 0;
  const amt = splitAmount(availableNow);
  const outputs = spendable.data?.length ?? 0;
  const soon = mat.data?.length ? mat.data.reduce((a, b) => (a.maturity >= b.maturity ? a : b)) : null;
  const rows = hist.data?.slice(0, 5) ?? [];

  const n = info.data?.node;
  const real = wallet.backendIsReal;
  const warn = real && (!n || !n.known || !n.network_synced || !!n.chain_mismatch);
  const nodeLabel = !real
    ? "Demo mode"
    : !n || !n.known
      ? "node: unreachable"
      : n.chain_mismatch
        ? `wrong network: node on ${n.chain || "?"}, wallet on ${n.expected_chain || "?"}`
        : `${n.connections} peer${n.connections === 1 ? "" : "s"} · ${
            n.network_synced
              ? "synced"
              : n.ibd
                ? "syncing (IBD)"
                : n.headers !== n.blocks
                  ? "behind its headers"
                  : "under-peered"
          }`;

  return (
    <div className="stagger">
      <div className="hero-card">
        <div className="hero-top">
          <span className="hero-label">Available balance</span>
          <span
            className={`node-pill${!real ? " dev" : warn ? " warn" : ""}`}
            data-testid="node-pill"
            title={`Block height ${tip.toLocaleString()}`}
          >
            <span className="dot" />
            {nodeLabel}
          </span>
        </div>

        <div className="hero-amt" title={`${coinsExact(availableNow)} ${unit}`}>
          {amt.whole}
          {amt.frac && <span className="frac">.{amt.frac}</span>}
          <span className="unit">{unit}</span>
        </div>

        {unlocking > 0 && (
          <div className="hero-sub pending" title={`${coinsExact(unlocking)} ${unit}`}>
            {coins(unlocking)} {unit} confirming
            {typeof unlockSoon === "number" && unlockSoon > 0
              ? ` · ready in ~${unlockSoon} block${unlockSoon === 1 ? "" : "s"}`
              : ""}
          </div>
        )}
        {pendingOut > 0 && (
          <div className="hero-sub pending" title={`${coinsExact(pendingOut)} ${unit}`}>
            −{coins(pendingOut)} {unit} pending confirmation
          </div>
        )}
        <ErrText msg={bal.err} />

        <div className="actions">
          <button className="action primary" onClick={() => onNav("send")}>
            <IconSend /> Send
          </button>
          <button className="action outline" onClick={() => onNav("receive")}>
            <IconReceive /> Receive
          </button>
          {outputs > 5 && (
            <button className="action outline" onClick={() => onNav("consolidate")}>
              <IconConsolidate /> Combine {outputs} coins
            </button>
          )}
        </div>

        {info.data?.node?.trust && (
          <div className="trust-note" data-testid="trust-note">
            {info.data.node.trust}
          </div>
        )}
      </div>

      {soon && (
        <div className="mat-card">
          <div className="mat-head">
            <span className="section-label">Maturing mining reward</span>
            <span className="mat-count">
              {soon.maturity} <span className="of">/ {MATURITY}</span>
            </span>
          </div>
          <div className="mat-bar">
            <i style={{ width: `${(soon.maturity / MATURITY) * 100}%` }} />
          </div>
          <div className="mat-sub" title={`${coinsExact(soon.amount_units)} ${unit}`}>
            {coins(soon.amount_units)} {unit} unlocks in ~{soon.blocks_remaining} blocks
          </div>
        </div>
      )}

      {wallet.backendIsReal && (info.data?.network === "regtest" || info.data?.network === "rspc") && (
        <div className="faucet">
          <button
            className="btn ghost"
            style={{ fontSize: 13, padding: "7px 13px" }}
            onClick={mine}
            disabled={mining}
            title="Regtest demo funding — mine coinbase past maturity"
          >
            {mining ? "Mining…" : "+ Mine test blocks (regtest)"}
          </button>
          {mined && (
            <span className="k">
              Mined {mined.blocks.length} block(s) to #{mined.height.toLocaleString()}
            </span>
          )}
          <ErrText msg={mineErr} />
        </div>
      )}

      <div className="activity">
        <div className="activity-head">
          <span className="section-label">Recent activity</span>
          <button className="view-all" onClick={() => onNav("history")}>
            View all
          </button>
        </div>
        <div className="act-card">
          {rows.length === 0 && <div className="hero-sub" style={{ padding: "14px 0" }}>No activity yet.</div>}
          {rows.map((h, i) => {
            const d = describe(h, tip);
            return (
              <div className="act-row" key={`${h.direction}-${h.txid}-${i}`}>
                <span className="act-date">{monthDay(h.time)}</span>
                <span className="act-desc">{d.desc}</span>
                <span className="act-right">
                  <span
                    className={`act-amt ${d.sign === "+" ? "pos" : "neg"}`}
                    title={`${coinsExact(h.amount_units)} ${unit}`}
                  >
                    {d.sign}
                    {coins(h.amount_units)} {unit}
                  </span>
                  {d.mature ? <span className="check" title="Confirmed">✓</span> : <span className="mat-tag">{d.maturing}/{MATURITY}</span>}
                </span>
              </div>
            );
          })}
        </div>
      </div>
    </div>
  );
}
