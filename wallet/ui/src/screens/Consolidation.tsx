// Combine coins (Consolidation) screen — reachable from Settings -> Advanced or Home when fragmented.
// Merges many small unspent coins into one larger coin to lower future fees.

import { useState } from "react";
import { coinsExact, ticker } from "../app/format";
import { MAX_INPUTS } from "../app/consts";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";
import type { ConsolidationStatus } from "../rpc/types";
import { ErrText, Panel, Stat } from "../components/ui";

export function Consolidation({ network }: { network?: string }) {
  const unit = ticker(network);
  const st = useAsync(() => wallet.consolidationstatus(), []);
  const [busy, setBusy] = useState(false);
  const [done, setDone] = useState<ConsolidationStatus>();
  const [err, setErr] = useState<string>();

  const run = async () => {
    setBusy(true);
    setErr(undefined);
    try {
      setDone(await wallet.consolidate());
      st.reload();
    } catch (e) {
      setErr((e as Error).message);
    } finally {
      setBusy(false);
    }
  };

  const s = done ?? st.data;

  return (
    <div className="stagger">
      <Panel title="Combine small coins">
        <p className="k" style={{ marginBottom: 16, lineHeight: 1.55 }}>
          Merges smaller coins into a single coin so future payments are simpler and cheaper. Each transaction
          combines up to {MAX_INPUTS} coins at a time across consecutive blocks.
        </p>
        <Stat k="Spendable coins" v={s ? s.coin_count : "—"} />
        <Stat k="Blocks needed" v={s ? s.rounds : "—"} />
        <Stat k="Transactions" v={s ? s.txs : "—"} />
        <Stat k="Estimated fee" v={s ? `${coinsExact(s.total_fee_units)} ${unit}` : "—"} />
        <Stat k="Final coin count" v={s ? s.projected_coin_count : "—"} />
        <ErrText msg={err ?? st.err} />
        <div style={{ marginTop: 18 }}>
          <button className="btn primary" onClick={run} disabled={busy || (s ? s.coin_count <= 1 : true)}>
            {busy ? "Combining…" : "Combine coins now"}
          </button>
        </div>
      </Panel>
    </div>
  );
}
