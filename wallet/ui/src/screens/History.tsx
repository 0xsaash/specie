// Activity (Transaction history) screen: one row per payment with a clear status pill,
// plain explanation, 3-decimal amount with network-aware ticker (6-decimal hover tooltip),
// and safe byte-identical Resend when eligible.

import { useState } from "react";
import { coins, coinsExact, shortHash, ticker } from "../app/format";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";
import { ErrText, Panel } from "../components/ui";
import type { HistoryEntry } from "../rpc/types";

/** Short status label for a history row, including depth for confirming and maturing states. */
export function statusPill(e: HistoryEntry): string {
  switch (e.status) {
    case "pending": return "pending";
    case "dropped": return "dropped";
    case "confirming": return `confirming ${e.depth ?? 0}`;
    case "settled": return "settled";
    case "expired": return "expired";
    case "replaced": return "replaced";
    case "maturing": return `maturing ${e.depth ?? 0}`;
    case "unknown": return "unknown";
    default: return e.direction === "in" ? "received" : "sent";
  }
}

/** Plain-language explanation of what a history row's status means in chain terms. */
export function statusExplain(e: HistoryEntry): string {
  switch (e.status) {
    case "pending":
      return e.in_mempool === undefined
        ? "Signed and broadcast. The node could not be reached to confirm it is still queued; you can resend it safely."
        : `Signed and broadcast, waiting in the node's queue${e.expiry_height ? ` (valid until block ${e.expiry_height.toLocaleString()})` : ""}.`;
    case "dropped":
      return "The node no longer holds this payment. Resend it — the same signed transaction is replayed, nothing is re-signed.";
    case "confirming":
      return `In block ${e.height.toLocaleString()}; final after a few more blocks.`;
    case "settled":
      return `Final. In block ${e.height.toLocaleString()}${e.depth != null ? `, ${e.depth.toLocaleString()} blocks deep` : ""}.`;
    case "expired":
      return `Not included before its expiry${e.expiry_height ? ` (block ${e.expiry_height.toLocaleString()})` : ""}. The coins it used return to your balance at block ${(e.release_height ?? 0).toLocaleString()} and can then be spent again.`;
    case "replaced":
      return "Its coins were spent by a later transaction after this one expired; this one can no longer confirm.";
    case "maturing":
      return "Mining reward — spendable once it is deep enough.";
    case "unknown":
      return "Recorded by an earlier version of the wallet; its state is not tracked.";
    default:
      return "";
  }
}

export function History({ network }: { network?: string }) {
  const h = useAsync(() => wallet.gethistory(), []);
  const [busy, setBusy] = useState<string | null>(null);
  const [note, setNote] = useState<string>("");
  const unit = ticker(network);

  const exportReceipt = async (txid: string) => {
    try {
      const r = await wallet.getreceipt(txid);
      const blob = new Blob([JSON.stringify({ v: 1, ...r }, null, 2)], { type: "application/json" });
      const a = document.createElement("a");
      a.href = URL.createObjectURL(blob);
      a.download = `receipt-${txid.slice(0, 12)}.json`;
      a.click();
      URL.revokeObjectURL(a.href);
    } catch (e) {
      alert((e as Error).message);
    }
  };

  const resend = async (txid: string) => {
    setBusy(txid);
    setNote("");
    try {
      const r = await wallet.rebroadcast(txid);
      const st = r[0]?.status;
      setNote(
        st === "resent"
          ? "Resent to the node."
          : st === "confirmed"
            ? "Already confirmed."
            : st === "expired"
              ? "This payment has expired; the node refused it."
              : st === "abandoned"
                ? `Rejected by the node: ${r[0]?.error ?? "structural error"}.`
                : st === "pending"
                  ? "The node already holds it."
                  : `Resend failed: ${r[0]?.error ?? "unknown error"}.`
      );
      await h.reload();
    } catch (e) {
      setNote((e as Error).message);
    } finally {
      setBusy(null);
    }
  };

  return (
    <div className="stagger">
      <Panel title="Transactions">
        <ErrText msg={h.err} />
        {note && <div className="notice" style={{ marginBottom: 14 }}>{note}</div>}
        <div className="list">
          {h.data && h.data.length === 0 && (
            <div className="muted" style={{ padding: "12px 0" }}>No transactions yet.</div>
          )}
          {h.data?.map((e, i) => {
            const canResend =
              e.direction === "out" &&
              e.resendable === true &&
              (e.status === "dropped" || (e.status === "pending" && e.in_mempool === undefined));
            const explain = statusExplain(e);
            const title = e.direction === "in" && e.counterparty === "coinbase"
              ? "Mining reward"
              : e.kind === "bridge"
                ? "Bridged out"
                : e.direction === "in"
                  ? `From ${shortHash(e.counterparty, 6)}`
                  : `To ${shortHash(e.counterparty, 6)}`;
            return (
              <div className="item" key={`${e.direction}-${e.txid}-${i}`}>
                <div style={{ display: "flex", alignItems: "flex-start", gap: 12 }}>
                  <span className={`pill ${e.direction}`} title={explain}>{statusPill(e)}</span>
                  <div>
                    <div className="v" title={`${coinsExact(e.amount_units)} ${unit}`}>
                      <span className={e.direction === "in" ? "pos" : "neg"}>
                        {e.direction === "in" ? "+" : "−"}
                        {coins(e.amount_units)} {unit}
                      </span>
                      <span className="faint" style={{ fontWeight: 400, marginLeft: 8 }}>{title}</span>
                    </div>
                    {explain && <div className="k" style={{ marginTop: 4 }}>{explain}</div>}
                  </div>
                </div>
                <div style={{ textAlign: "right", flex: "none" }}>
                  <div className="hash" style={{ fontSize: 11 }} title={e.txid}>{shortHash(e.txid, 6)}</div>
                  <div style={{ display: "flex", gap: 6, justifyContent: "flex-end", marginTop: 8 }}>
                    {canResend && (
                      <button
                        className="btn primary"
                        style={{ padding: "5px 11px", fontSize: 12.5 }}
                        disabled={busy === e.txid}
                        onClick={() => resend(e.txid)}
                      >
                        {busy === e.txid ? "Resending…" : "Resend"}
                      </button>
                    )}
                    {e.direction === "out" && (
                      <button
                        className="btn ghost"
                        style={{ padding: "5px 11px", fontSize: 12.5 }}
                        onClick={() => exportReceipt(e.txid)}
                      >
                        Receipt
                      </button>
                    )}
                  </div>
                </div>
              </div>
            );
          })}
        </div>
      </Panel>
    </div>
  );
}
