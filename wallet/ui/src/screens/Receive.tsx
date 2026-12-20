// Receive screen: show or rotate the receiving address, or build a payment request (invoice).
// Default view is the payment request or address toggled cleanly via segmented tabs.

import { useState } from "react";
import { ticker, toUnits } from "../app/format";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";
import type { AddressResult, InvoiceResult } from "../rpc/types";
import { Copy, ErrText, Field, Panel, Qr } from "../components/ui";
import { INFO_POLL_MS } from "../app/consts";

export function Receive({ network }: { network?: string }) {
  const info = useAsync(() => wallet.getinfo(), [], INFO_POLL_MS);
  const unit = ticker(network ?? info.data?.network);
  const [tab, setTab] = useState<"invoice" | "address">("invoice");
  const addr = useAsync(() => wallet.getaddress(), []);

  const [rotated, setRotated] = useState<AddressResult>();
  const [rotating, setRotating] = useState(false);
  const [rotErr, setRotErr] = useState<string>();
  const current = rotated ?? addr.data;

  const newAddress = async () => {
    setRotErr(undefined);
    setRotating(true);
    try {
      setRotated(await wallet.rotateaddress());
    } catch (e) {
      setRotErr((e as Error).message);
    } finally {
      setRotating(false);
    }
  };

  const [amount, setAmount] = useState("1");
  const [inv, setInv] = useState<InvoiceResult>();
  const [err, setErr] = useState<string>();

  const make = async () => {
    setErr(undefined);
    const units = toUnits(amount);
    if (!Number.isFinite(units) || units <= 0) {
      setErr("Enter a valid amount (e.g. 1.5 or 0.021).");
      return;
    }
    try {
      const invoice = await wallet.createinvoice(units);
      setInv(invoice);
      setRotated(undefined);
      await addr.reload();
    } catch (e) {
      setErr((e as Error).message);
    }
  };

  return (
    <div className="stagger">
      <div className="seg-tabs">
        <button
          aria-pressed={tab === "invoice"}
          className={`seg-tab${tab === "invoice" ? " active" : ""}`}
          onClick={() => setTab("invoice")}
        >
          Request payment
        </button>
        <button
          aria-pressed={tab === "address"}
          className={`seg-tab${tab === "address" ? " active" : ""}`}
          onClick={() => setTab("address")}
        >
          Receiving address
        </button>
      </div>

      {tab === "invoice" && (
        <Panel title="Request a specific amount">
          <p className="k" style={{ marginBottom: 16 }}>
            Create a shareable QR code and payment link for an exact amount. Your wallet automatically detects
            when it is paid.
          </p>
          <div className="grid2">
            <div>
              <Field label={`Amount (${unit})`}>
                <input value={amount} onChange={(e) => setAmount(e.target.value)} inputMode="decimal" />
              </Field>
              <button className="btn primary" onClick={make}>
                Create invoice
              </button>
              <ErrText msg={err} />
              {inv && (
                <div style={{ marginTop: 18 }}>
                  <div className="k">Pay-to URI</div>
                  <div className="hash" style={{ margin: "6px 0 10px" }}>{inv.uri}</div>
                  <Copy text={inv.uri} />
                  {inv.commitment && (
                    <details className="raw">
                      <summary>Technical details</summary>
                      <div className="k" style={{ marginTop: 6 }}>Watched commitment</div>
                      <div className="hash" style={{ marginTop: 4 }}>{inv.commitment}</div>
                    </details>
                  )}
                </div>
              )}
            </div>
            <div style={{ display: "grid", placeItems: "center" }}>
              {inv && <Qr value={inv.uri} size={188} />}
            </div>
          </div>
        </Panel>
      )}

      {tab === "address" && (
        <Panel title="Receiving address">
          <p className="k" style={{ marginBottom: 16 }}>
            {current?.at_reserve
              ? "This address has reached its signing-key reserve. Choose New address for future payments."
              : <>Share this address to receive {unit}. For stronger privacy, choose <b>New address</b> after receiving a payment.</>}
          </p>
          <div className="grid2">
            <div>
              <div className="k">
                Active address {current && <span className="muted">· #{current.address_index}</span>}
              </div>
              <div className="hash" style={{ margin: "8px 0 12px" }}>{current?.address ?? "—"}</div>
              {info.data?.node?.trust && (
                <div className="trust-note" style={{ marginBottom: 12 }} data-testid="trust-note">
                  {info.data.node.trust}
                </div>
              )}
              <div className="row" style={{ justifyContent: "flex-start", gap: 10 }}>
                {current && <Copy text={current.address} />}
                <button className="btn primary" onClick={newAddress} disabled={rotating}>
                  {rotating ? "Generating…" : "New address"}
                </button>
              </div>
              <ErrText msg={addr.err ?? rotErr} />
            </div>
            <div style={{ display: "grid", placeItems: "center" }}>
              {current && !current.at_reserve && <Qr value={current.address} size={188} />}
            </div>
          </div>
        </Panel>
      )}
    </div>
  );
}
