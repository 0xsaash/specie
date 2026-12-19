import { useState } from "react";
import { coins } from "../app/format";
import { wallet } from "../app/wallet";
import { Copy, ErrText, Panel, Spinner, Stat } from "./ui";
import type { RecoverySweepQuote } from "../rpc/types";

// Unsigned disaster-recovery sweep preview: quotes one evacuation batch without allocating leaves.
// Signing requires the operator terminal (`specie-walletd --recovery-console`).
export function RecoverySweepPanel() {
  const [source, setSource] = useState("");
  const [destination, setDestination] = useState("");
  const [quote, setQuote] = useState<RecoverySweepQuote>();
  const [busy, setBusy] = useState(false);
  const [err, setErr] = useState<string>();

  const runPreview = async () => {
    setBusy(true);
    setErr(undefined);
    setQuote(undefined);
    try {
      const r = await wallet.previewrecoverysweep(source.trim(), destination.trim());
      setQuote(r);
    } catch (e) {
      setErr((e as Error).message);
    } finally {
      setBusy(false);
    }
  };

  const quotedDest = quote?.outputs[0]?.address;
  const cliCmd =
    quote?.quote_id && quotedDest
      ? `specie-wallet-cli signrecoverysweep "${quote.source}" "${quotedDest}" "${quote.quote_id}"`
      : "";

  return (
    <Panel title="Disaster recovery sweep">
      <p className="notice" style={{ marginBottom: 14 }}>
        Quote an unsigned evacuation batch from a scanned wallet address to an <b>independently controlled receiving
        address</b> (from a fresh wallet with its own backed-up seed). Quoting allocates no one-time leaves and
        authorizes no spend. Signing requires running <span className="mono">specie-walletd --recovery-console</span> on
        the operator terminal. If an earlier recovery journal was lost, check recorded batches for exact replay first;
        the console requires an explicit <span className="mono">REPEAT</span> confirmation acknowledging unseen-leaf
        collision risk before drawing a fresh leaf from the remaining disaster band.
      </p>

      <div className="k" style={{ marginBottom: 6 }}>Source wallet address</div>
      <input
        value={source}
        onChange={(e) => { setSource(e.target.value); setQuote(undefined); setErr(undefined); }}
        placeholder="scanned address to evacuate"
        spellCheck={false}
        style={{ width: "100%", marginBottom: 10, fontFamily: "var(--mono, monospace)" }}
      />

      <div className="k" style={{ marginBottom: 6 }}>Independent destination address</div>
      <input
        value={destination}
        onChange={(e) => { setDestination(e.target.value); setQuote(undefined); setErr(undefined); }}
        onKeyDown={(e) => { if (e.key === "Enter" && source.trim() && destination.trim() && !busy) runPreview(); }}
        placeholder="fresh receiving address (independent seed)"
        spellCheck={false}
        style={{ width: "100%", marginBottom: 12, fontFamily: "var(--mono, monospace)" }}
      />

      <button className="btn primary" onClick={runPreview} disabled={busy || !source.trim() || !destination.trim()}>
        {busy ? <><Spinner /> Quoting…</> : "Preview recovery sweep"}
      </button>

      {quote && (
        <div style={{ marginTop: 14 }}>
          <Stat k="Network · tip" v={`${quote.network} · #${quote.tip.toLocaleString()}`} />
          <Stat k="Selected inputs" v={`${quote.inputs.length} (remaining ${quote.remaining_inputs}, pending ${quote.pending_inputs})`} />
          <Stat k="Fee ceiling" v={`${coins(quote.fee_ceiling_units)} SPC`} />
          <Stat k="Known recovery leaves" v={String(quote.known_recovery_leaves)} />
          {quote.expiry_height != null && <Stat k="Expiry height" v={quote.expiry_height.toLocaleString()} />}

          {quote.outputs.length > 0 ? (
            <div style={{ marginTop: 10 }}>
              <div className="k">Evacuation outputs (minimum after fee ceiling)</div>
              {quote.outputs.map((o, i) => (
                <div key={i} className="hash" style={{ marginTop: 6, wordBreak: "break-all" }}>
                  {coins(o.minimum_units)} SPC → {o.address}
                </div>
              ))}
            </div>
          ) : (
            <div className="notice" style={{ marginTop: 10 }}>
              No eligible confirmed inputs are currently available to quote for this source address.
            </div>
          )}

          {quote.quote_id && (
            <div className="notice" style={{ marginTop: 12 }}>
              <div className="k">Reviewed quote ID</div>
              <div className="hash" style={{ margin: "4px 0 8px", wordBreak: "break-all" }}>{quote.quote_id}</div>
              <div className="k">Sign on operator terminal (--recovery-console)</div>
              <div className="hash" style={{ margin: "4px 0 8px", wordBreak: "break-all" }}>{cliCmd}</div>
              <Copy text={cliCmd} />
            </div>
          )}

          {quote.recorded_payments.length > 0 && (
            <div style={{ marginTop: 12 }}>
              <div className="k">Recorded recovery batches ({quote.recorded_payments.length})</div>
              {quote.recorded_payments.map((p) => (
                <div key={p.txid} className="hash" style={{ marginTop: 6, wordBreak: "break-all" }}>
                  leaf {p.leaf} · {p.status} · {p.txid}
                </div>
              ))}
            </div>
          )}
        </div>
      )}

      <ErrText msg={err} />
    </Panel>
  );
}
