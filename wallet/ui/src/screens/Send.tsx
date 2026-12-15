// Send screen: compose, review, then confirm.
// Review calls buildtx (authoritative, works while locked); confirm calls send (needs unlock).
// Honours a coin selection made on the Coins screen; an empty selection means auto-select.
// Pays a specie: invoice URI; the invoice salt is kept only while the form still matches it.

import { useState } from "react";
import type { View } from "../app/nav";
import { coins, coinsPlain, shortHash, toUnits } from "../app/format";
import { errorCode, selectionSummary } from "../app/coinControlSend";
import { selection, useSelection } from "../app/selection";
import { wallet } from "../app/wallet";
import type { SendResult, TxPreview } from "../rpc/types";
import { ErrText, Field, Panel, Signing, Spinner } from "../components/ui";

type Phase = "compose" | "review" | "done";

export function Send({ onNav }: { onNav: (v: View) => void }) {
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
      setErr("Enter a valid amount — digits with up to 6 decimals, no thousands separators.");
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
        // Pins the exact reviewed tx; the daemon refuses with TX_PREVIEW_MISMATCH if state moved.
        // Confirm must not pass an explicit fee: that takes a different planning path than review.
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
        <Panel title="Broadcast">
          <div className="amt" style={{ fontSize: 30, marginBottom: 14 }}>
            {coins(amountUnits)} <span className="coinunit">spec broadcast</span>
          </div>
          <p className="k" style={{ marginBottom: 12 }}>
            Signed and handed to the node. It is pending until a block includes it and final about an hour after
            that; History shows its state. If it is not mined within its validity window (about two weeks) it
            expires and the coins return to your balance — nothing is lost, and nothing can be re-signed.
          </p>
          <div className="preview-line">
            <span className="kind">txid</span>
            <span className="hash">{result.txid}</span>
          </div>
          <div className="preview-line">
            <span className="kind">status</span>
            <span className="v">{result.status}</span>
          </div>
          <div style={{ display: "flex", gap: 10, marginTop: 20 }}>
            <button className="btn primary" onClick={() => onNav("history")}>
              View in history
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
    return (
      <div className="stagger">
        <Panel title="Review transaction">
          <div className="k" style={{ marginBottom: 8 }}>
            Inputs · {preview.inputs.length}
          </div>
          {preview.inputs.map((i) => (
            <div className="preview-line" key={i.coinId}>
              <span className="hash">{shortHash(i.coinId, 10)}</span>
              <span className="v">{coins(Number(i.value))}</span>
            </div>
          ))}

          <div className="k" style={{ margin: "18px 0 8px" }}>
            Outputs · {preview.outputs.length}
          </div>
          {preview.outputs.map((o, i) => (
            <div className="preview-line" key={i}>
              <span>
                <span className="kind">{o.kind}</span>{" "}
                <span className="hash">{shortHash(o.address, 8)}</span>
              </span>
              <span className="v">{coins(Number(o.amount))}</span>
            </div>
          ))}

          <div style={{ marginTop: 16 }}>
            <div className="preview-tot">
              <span className="k">Selected total</span>
              <span className="v">{coins(Number(preview.selectedTotal))} spec</span>
            </div>
            <div className="preview-tot">
              <span className="k">Fee · {preview.vsize.toLocaleString()} vbytes</span>
              <span className="v">{coins(Number(preview.fee))} spec</span>
            </div>
            <div className="preview-tot">
              <span className="k">Change</span>
              <span className="v">{coins(Number(preview.change))} spec</span>
            </div>
            {preview.expiry_window_blocks != null && (
              <div className="preview-tot">
                <span className="k">Valid for inclusion</span>
                <span className="v">
                  {preview.expiry_window_blocks.toLocaleString()} blocks
                  {preview.expiry_height != null && <span className="faint"> · until about block {preview.expiry_height.toLocaleString()}</span>}
                </span>
              </div>
            )}
          </div>
          <div className="k faint" style={{ marginTop: 8 }}>
            The signature covers exactly what is shown: recipient, amount, fee ceiling, change and the validity window.
            If the payment is not mined inside the window it expires and the coins return to your balance.
          </div>

          {preview.invoice_commitment && (
            <div className="preview-line"><span className="k">Pays invoice</span><span className="v mono" style={{ fontSize: 12 }}>{preview.invoice_commitment}</span></div>
          )}
          {invoiceDropped && (
            <div className="notice" style={{ marginTop: 10 }}>
              The address or amount changed after the invoice was decoded, so this payment will NOT match the invoice&apos;s commitment. Decode it again to pay the invoice exactly.
            </div>
          )}
          {preview.warnings.length > 0 && (
            <div style={{ marginTop: 12 }}>
              {preview.warnings.map((w) => (
                <span className="warn" key={w}>
                  ⚠ {w}
                </span>
              ))}
            </div>
          )}

          {preview.recovery_warning && (
            <div
              className="recovery-warn"
              style={{ marginTop: 14, padding: 12, border: "1px solid #c0392b", borderRadius: 8, background: "rgba(192,57,43,0.08)" }}
            >
              <strong>⚠ Restored-wallet risk</strong>
              <p style={{ margin: "6px 0 10px", fontSize: 13, lineHeight: 1.4 }}>{preview.recovery_warning}</p>
              <label style={{ display: "flex", gap: 8, alignItems: "center", fontSize: 13 }}>
                <input type="checkbox" checked={ackRisk} onChange={(e) => setAckRisk(e.target.checked)} />
                I am certain I never spent these coins on another device.
              </label>
            </div>
          )}

          <details className="raw" style={{ marginTop: 16 }}>
            <summary>Inspect raw bytes</summary>
            <div className="rawhex">{preview.rawHex}</div>
          </details>

          <ErrText msg={err} />
          {busy ? (
            <Signing label="Signing transaction…" sub="The wallet is signing with the next unused leaf of your XMSS address and broadcasting to the node." />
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
      <Panel title="Pay from invoice / URI">
        <div className="row" style={{ alignItems: "flex-end", gap: 12 }}>
          <div style={{ flex: 1 }}>
            <Field label="Paste specie: URI (or scan QR)">
              <input value={uri} onChange={(e) => setUri(e.target.value)} placeholder="specie:rspc1…?amount=&salt=" />
            </Field>
          </div>
          <button className="btn ghost" style={{ marginBottom: 18 }} onClick={pasteUri} disabled={!uri}>
            Decode
          </button>
        </div>
      </Panel>

      <Panel title="Send">
        <Field label="Recipient address">
          <input value={to} onChange={(e) => setTo(e.target.value)} placeholder="rspc1…" />
        </Field>
        <Field label="Amount (coins)">
          <input value={amount} onChange={(e) => setAmount(e.target.value)} inputMode="decimal" placeholder="0.0" />
        </Field>

        {summary ? (
          <div className="notice" style={{ marginBottom: 16 }}>
            <div className="row" style={{ marginBottom: 6 }}>
              <span className="k">Coin control · {summary.count} selected</span>
              <button className="linkbtn" style={{ fontSize: 13 }} onClick={() => selection.clear()}>
                use auto-select
              </button>
            </div>
            <div className="mono" style={{ fontSize: 13 }}>
              total {coins(summary.total)} · fee {coins(summary.fee)} ·{" "}
              {summary.covers ? (
                <span className="pos">covers ✓ · change {coins(Math.max(0, summary.change))}</span>
              ) : (
                <span className="neg">short {coins(Math.max(0, summary.amount + summary.fee - summary.total))} ✗</span>
              )}
              {summary.dustChange && <span className="neg"> · dust change (&lt; floor) — add inputs or lower the amount; the build will be rejected</span>}
            </div>
          </div>
        ) : (
          <p className="notice" style={{ marginBottom: 16 }}>
            Auto-select — the wallet picks coins for you. To spend specific coins, tick them on the
            Coins screen.
          </p>
        )}

        <button className="btn primary" onClick={review} disabled={busy || !to || !amount}>
          {busy ? <><Spinner /> Building…</> : "Review"}
        </button>
        <ErrText msg={err} />
      </Panel>
    </div>
  );
}
