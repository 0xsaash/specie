// Send screen: compose, review, then confirm.
// Review calls buildtx (authoritative, works while locked); confirm calls send (needs unlock).
// Honours a coin selection made on the Coins screen; an empty selection means auto-select.
// Pays a specie: invoice URI; the invoice salt is kept only while the form still matches it.

import { useState } from "react";
import type { View } from "../app/nav";
import { coins, coinsExact, coinsPlain, shortHash, ticker, toUnits } from "../app/format";
import { errorCode, selectionSummary } from "../app/coinControlSend";
import { selection, useSelection } from "../app/selection";
import { wallet } from "../app/wallet";
import type { SendResult, TxPreview } from "../rpc/types";
import { ErrText, Field, Panel, Signing, Spinner } from "../components/ui";

type Phase = "compose" | "review" | "done";

export function Send({ onNav, network }: { onNav: (v: View) => void; network?: string }) {
  const unit = ticker(network);
  const sel = useSelection();
  const [phase, setPhase] = useState<Phase>("compose");
  const [to, setTo] = useState("");
  const [amount, setAmount] = useState("");
  const [uri, setUri] = useState("");
  const [preview, setPreview] = useState<TxPreview>();
  const [result, setResult] = useState<SendResult>();
  const [busy, setBusy] = useState(false);
  const [err, setErr] = useState<string>();
  const [ackRisk, setAckRisk] = useState(false);
  const [invoice, setInvoice] = useState<{ address: string; amount_units: number; salt: string }>();

  const amountUnits = toUnits(amount);
  const invoiceSalt = invoice && invoice.address === to.trim() && invoice.amount_units === amountUnits ? invoice.salt : undefined;
  const invoiceDropped = !!invoice && !invoiceSalt;
  const coinIds = sel.length ? sel.map((c) => c.coinId) : undefined;
  const summary = sel.length ? selectionSummary(sel, Number.isFinite(amountUnits) ? amountUnits : 0) : null;

  const fail = (e: unknown) => {
    const msg = (e as Error).message;
    const code = errorCode(msg);
    setErr(code ? `${code} — ${msg.replace(`${code}: `, "")}` : msg);
  };

  const pasteUri = async () => {
    setErr(undefined);
    try {
      const d = await wallet.decodeinvoice(uri.trim());
      setTo(d.address);
      setInvoice(/^[0-9a-fA-F]{96}$/.test(d.salt ?? "") ? { address: d.address, amount_units: d.amount_units, salt: d.salt } : undefined);
      if (d.amount_units) setAmount(coinsPlain(d.amount_units));
    } catch (e) {
      fail(e);
    }
  };

  const review = async () => {
    if (!Number.isFinite(amountUnits) || amountUnits <= 0) {
      setErr("Enter a valid amount (e.g. 1.5 or 0.021).");
      return;
    }
    setBusy(true);
    setErr(undefined);
    try {
      setPreview(await wallet.buildtx(to.trim(), amountUnits, { coins: coinIds, salt: invoiceSalt }));
      setPhase("review");
    } catch (e) {
      fail(e);
    } finally {
      setBusy(false);
    }
  };

  const confirm = async () => {
    if (!preview) return;
    setBusy(true);
    setErr(undefined);
    try {
      setResult(await wallet.send(to.trim(), amountUnits, {
        coins: coinIds,
        allowRecoveryRisk: !!preview.recovery_warning && ackRisk,
        salt: invoiceSalt,
        expectedTxid: preview.txidPreview,
      }));
      selection.clear();
      setPhase("done");
    } catch (e) {
      if (/TX_PREVIEW_MISMATCH/.test((e as Error).message)) {
        setPreview(undefined);
        setPhase("compose");
      }
      fail(e);
    } finally {
      setBusy(false);
    }
  };

  const reset = () => {
    setPhase("compose");
    setPreview(undefined);
    setResult(undefined);
    setTo("");
    setAmount("");
    setUri("");
    setInvoice(undefined);
    setErr(undefined);
  };

  if (phase === "done" && result) {
    return (
      <div className="stagger">
        <Panel title="Payment submitted">
          <div className="amt" style={{ fontSize: 30, marginBottom: 12 }} title={`${coinsExact(amountUnits)} ${unit}`}>
            {coins(amountUnits)} <span className="coinunit">{unit} broadcast</span>
          </div>
          <p className="k" style={{ marginBottom: 14, lineHeight: 1.55 }}>
            Signed and handed to the node. It is pending until a block includes it and final about an hour after
            that; Activity shows its status. If it is not mined within its validity window (about two weeks) it
            expires and the coins return to your balance.
          </p>
          <div className="preview-line">
            <span className="kind">Transaction ID</span>
            <span className="hash">{shortHash(result.txid, 12)}</span>
          </div>
          <div className="preview-line">
            <span className="kind">Status</span>
            <span className="v">{result.status}</span>
          </div>
          <div style={{ display: "flex", gap: 10, marginTop: 20 }}>
            <button className="btn primary" onClick={() => onNav("history")}>
              View activity
            </button>
            <button className="btn ghost" onClick={reset}>
              New payment
            </button>
          </div>
        </Panel>
      </div>
    );
  }

  if (phase === "review" && preview) {
    const feeNum = Number(preview.fee);
    const changeNum = Number(preview.change);
    return (
      <div className="stagger">
        <Panel title="Review transaction">
          <div className="amt" style={{ fontSize: 30, marginBottom: 6 }} title={`${coinsExact(amountUnits)} ${unit}`}>
            {coins(amountUnits)} <span className="coinunit">{unit}</span>
          </div>
          <div className="hash" style={{ marginBottom: 16 }}>To {shortHash(to.trim(), 12)}</div>

          <div className="preview-tot">
            <span className="k">Fee ceiling</span>
            <span className="v">{coinsExact(feeNum)} {unit}</span>
          </div>
          <div className="preview-tot">
            <span className="k">Change returning to you</span>
            <span className="v" title={`${coinsExact(changeNum)} ${unit}`}>{coins(changeNum)} {unit}</span>
          </div>
          {preview.expiry_window_blocks != null && (
            <div className="preview-tot">
              <span className="k">Valid for inclusion</span>
              <span className="v">
                {preview.expiry_window_blocks.toLocaleString()} blocks
                {preview.expiry_height != null && (
                  <span className="faint"> · until about block {preview.expiry_height.toLocaleString()}</span>
                )}
              </span>
            </div>
          )}

          <p className="k" style={{ marginTop: 10, lineHeight: 1.5 }}>
            The signature covers exactly what is shown: recipient, amount, fee ceiling, change and the validity window.
            If not mined within the window it expires and your coins return automatically.
          </p>

          {preview.invoice_commitment && (
            <div className="preview-line" style={{ marginTop: 10 }}>
              <span className="k">Pays invoice</span>
              <span className="hash">{preview.invoice_commitment}</span>
            </div>
          )}
          {invoiceDropped && (
            <div className="notice warning" style={{ marginTop: 10 }}>
              The address or amount changed after the invoice was decoded, so this payment will NOT match the
              invoice&apos;s commitment. Decode it again to pay the invoice exactly.
            </div>
          )}
          {preview.warnings.length > 0 && (
            <div style={{ marginTop: 12 }}>
              {preview.warnings.map((w) => (
                <span className="warn" key={w}>⚠ {w}</span>
              ))}
            </div>
          )}

          {preview.recovery_warning && (
            <div className="notice danger" style={{ marginTop: 14 }}>
              <strong>⚠ Restored-wallet risk</strong>
              <p style={{ margin: "6px 0 10px", fontSize: 13 }}>{preview.recovery_warning}</p>
              <label className="optin" style={{ marginTop: 0 }}>
                <input type="checkbox" checked={ackRisk} onChange={(e) => setAckRisk(e.target.checked)} />
                <span>I am certain I never spent these coins on another device.</span>
              </label>
            </div>
          )}

          <details className="raw">
            <summary>Transaction details ({preview.inputs.length} input{preview.inputs.length === 1 ? "" : "s"}, {preview.vsize.toLocaleString()} vB)</summary>
            <div style={{ marginTop: 10 }}>
              <div className="preview-tot">
                <span className="k">Selected inputs total</span>
                <span className="v">{coinsExact(Number(preview.selectedTotal))} {unit}</span>
              </div>
              {preview.inputs.map((i) => (
                <div className="preview-line" key={i.coinId}>
                  <span className="hash">{shortHash(i.coinId, 10)}</span>
                  <span className="v">{coinsExact(Number(i.value))} {unit}</span>
                </div>
              ))}
              {preview.outputs.map((o, i) => (
                <div className="preview-line" key={i}>
                  <span>
                    <span className="kind">{o.kind}</span>{" "}
                    <span className="hash">{shortHash(o.address, 8)}</span>
                  </span>
                  <span className="v">{coinsExact(Number(o.amount))} {unit}</span>
                </div>
              ))}
              {preview.rawHex && <div className="rawhex" style={{ marginTop: 10 }}>{preview.rawHex}</div>}
            </div>
          </details>

          <ErrText msg={err} />
          {busy ? (
            <Signing
              label="Signing payment…"
              sub="Signing with the next unused one-time key and handing to your node."
            />
          ) : (
            <div style={{ display: "flex", gap: 10, marginTop: 20 }}>
              <button className="btn primary" onClick={confirm} disabled={!!preview.recovery_warning && !ackRisk}>
                Confirm &amp; broadcast
              </button>
              <button className="btn ghost" onClick={() => { setAckRisk(false); setPhase("compose"); }}>
                Back
              </button>
            </div>
          )}
        </Panel>
      </div>
    );
  }

  return (
    <div className="stagger">
      <Panel title="Send payment">
        <Field label="Recipient address">
          <input value={to} onChange={(e) => setTo(e.target.value)} placeholder="rspc1…" spellCheck={false} />
        </Field>
        <Field label={`Amount (${unit})`}>
          <input value={amount} onChange={(e) => setAmount(e.target.value)} inputMode="decimal" placeholder="0.0" />
        </Field>

        {summary && (
          <div className="notice" style={{ marginBottom: 16 }}>
            <div className="row" style={{ marginBottom: 4 }}>
              <span className="k">Custom coin selection · {summary.count} coin{summary.count === 1 ? "" : "s"}</span>
              <button className="linkbtn" style={{ fontSize: 13 }} onClick={() => selection.clear()}>
                Reset to automatic
              </button>
            </div>
            <div className="v" style={{ fontSize: 13 }}>
              Total {coins(summary.total)} {unit} · fee ~{coinsExact(summary.fee)} {unit} ·{" "}
              {summary.covers ? (
                <span className="pos">covers ✓ · change {coins(Math.max(0, summary.change))} {unit}</span>
              ) : (
                <span className="neg">short {coins(Math.max(0, summary.amount + summary.fee - summary.total))} {unit}</span>
              )}
              {summary.dustChange && <span className="neg"> · change below minimum floor</span>}
            </div>
          </div>
        )}

        <div className="row" style={{ justifyContent: "flex-start", gap: 12 }}>
          <button className="btn primary" onClick={review} disabled={busy || !to || !amount}>
            {busy ? <><Spinner /> Building…</> : "Review"}
          </button>
        </div>
        <ErrText msg={err} />

        <details className="raw" style={{ marginTop: 18 }}>
          <summary>Pay from a payment link (specie: URI)</summary>
          <div className="row" style={{ alignItems: "flex-end", gap: 10, marginTop: 10 }}>
            <div style={{ flex: 1 }}>
              <Field label="Paste specie: link">
                <input value={uri} onChange={(e) => setUri(e.target.value)} placeholder="specie:rspc1…?amount=&salt=" />
              </Field>
            </div>
            <button className="btn ghost" style={{ marginBottom: 16 }} onClick={pasteUri} disabled={!uri}>
              Decode
            </button>
          </div>
        </details>
      </Panel>
    </div>
  );
}
