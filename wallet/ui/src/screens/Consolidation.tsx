// Consolidation screen: shows how the wallet's spendable coins can be merged into one.
// Reports coin count, rounds, transactions, total fee and projected final coin count, and lets
// the user trigger consolidation. Fan-in per transaction is bounded, so many coins merge as a tree
// across blocks.

import { useState } from "react";
import { coins } from "../app/format";
import { MAX_INPUTS } from "../app/consts";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";
import type { ConsolidationStatus } from "../rpc/types";
import { ErrText, Panel, Stat } from "../components/ui";

export function Consolidation() {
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
      <Panel title="Consolidation status">
        <p className="notice" style={{ marginBottom: 18 }}>
          Fan-in is bounded to {MAX_INPUTS} inputs/tx, so more than {MAX_INPUTS} coins consolidate as a{" "}
          {MAX_INPUTS}-ary tree across blocks (intra-block chaining is prohibited).
        </p>
        <Stat k="Spendable coins" v={s ? s.coin_count : "—"} />
        <Stat k="Rounds to one coin" v={s ? s.rounds : "—"} />
        <Stat k="Transactions" v={s ? s.txs : "—"} />
        <Stat k="Total fee" v={s ? `${coins(s.total_fee_units)} spec` : "—"} />
        <Stat k="Projected final coins" v={s ? s.projected_coin_count : "—"} />
        <ErrText msg={err ?? st.err} />
        <div style={{ marginTop: 16 }}>
          <button className="btn primary" onClick={run} disabled={busy || (s ? s.coin_count <= 1 : true)}>
            {busy ? "Planning…" : "Consolidate now"}
          </button>
        </div>
      </Panel>
    </div>
  );
}
