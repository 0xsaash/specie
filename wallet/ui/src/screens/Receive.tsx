// Receive screen: build an invoice for an amount, or show and rotate the receiving address.
// An invoice uses a recipient-chosen salt, so the wallet precomputes one commitment to watch for.
// The New address button rotates to the next address through the daemon.

import { useState } from "react";
import { toUnits } from "../app/format";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";
import type { AddressResult, InvoiceResult } from "../rpc/types";
import { Copy, ErrText, Field, Panel, Qr } from "../components/ui";
import { INFO_POLL_MS } from "../app/consts";

export function Receive() {
  const info = useAsync(() => wallet.getinfo(), [], INFO_POLL_MS);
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
      setErr("Enter a valid amount — digits with up to 6 decimals, no thousands separators.");
      return;
    }
    try {
      const invoice = await wallet.createinvoice(units);
      setInv(invoice);
      // Issuing an invoice can retire the active address.
      setRotated(undefined);
      await addr.reload();
    } catch (e) {
      setErr((e as Error).message);
    }
  };

  return (
    <div className="stagger">
      <div className="row" style={{ justifyContent: "flex-start", gap: 8, marginBottom: 4 }}>
        <button className={`btn ${tab === "invoice" ? "primary" : "ghost"}`} onClick={() => setTab("invoice")}>
          Invoice
        </button>
        <button className={`btn ${tab === "address" ? "primary" : "ghost"}`} onClick={() => setTab("address")}>
          Receiving address
        </button>
      </div>

      {tab === "invoice" && (
        <Panel title="Invoice builder">
          <p className="notice" style={{ marginBottom: 18 }}>
            The recipient-chosen salt is the pivot: the wallet precomputes one commitment and watches for it —
            no out-of-band note needed.
          </p>
          <div className="grid2">
            <div>
              <Field label="Amount (coins)">
                <input value={amount} onChange={(e) => setAmount(e.target.value)} inputMode="decimal" />
              </Field>
              <button className="btn primary" onClick={make}>
                Create invoice
              </button>
              <ErrText msg={err} />
              {inv && (
                <div style={{ marginTop: 18 }}>
                  <div className="k">Pay-to URI</div>
                  <div className="hash" style={{ margin: "8px 0" }}>
                    {inv.uri}
                  </div>
                  <Copy text={inv.uri} />
                  <div className="k" style={{ marginTop: 16 }}>Watched commitment</div>
                  <div className="hash">{inv.commitment}</div>
                </div>
              )}
            </div>
            <div style={{ display: "grid", placeItems: "center" }}>{inv && <Qr value={inv.uri} size={188} />}</div>
          </div>
        </Panel>
      )}

      {tab === "address" && (
        <Panel title="Receiving address">
          <p className="notice" style={{ marginBottom: 18 }}>
            {current?.at_reserve
              ? "This address has reached its signing-key reserve. Choose New address for future payments."
              : <>You can receive multiple payments at this address. For more privacy, choose <b>New address</b> after a payment appears on chain.</>}
          </p>
          <div className="grid2">
            <div>
              <div className="k">Address {current && <span className="muted">· #{current.address_index}</span>}</div>
              <div className="hash" style={{ margin: "8px 0" }}>{current?.address ?? "—"}</div>
              {info.data?.node?.trust && <div className="muted trust-note" data-testid="trust-note">{info.data.node.trust}</div>}
              {current && <Copy text={current.address} />}
              <div className="row" style={{ gap: 8, marginTop: 12 }}>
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
