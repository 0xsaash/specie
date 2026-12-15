// Bridge-out screen: permanently locks coins in an unspendable output bound to a destination chain.
// The value is minted on that chain against a mint commitment. Supply is unchanged on this chain.
// Flow: compose, then review (a non-broadcasting dry run showing the mint commitment, fee and change),
// then confirm, which pins the reviewed commitment so the wallet daemon refuses if it changed.
// Fields start empty: the lock is irreversible, so the destination is entered deliberately.

import { useState } from "react";
import type { View } from "../app/nav";
import { coins, shortHash, toUnits } from "../app/format";
import { wallet } from "../app/wallet";
import type { BridgePreview, BridgeResult } from "../rpc/types";
import { ErrText, Field, Panel, Signing } from "../components/ui";

type Phase = "compose" | "review" | "done";

const isHex96 = (s: string) => /^[0-9a-fA-F]{96}$/.test(s.trim());
const KB_P = 0x7f000001;
// A Word is 12 little-endian u32 limbs, each below the KoalaBear prime. The node rejects others,
// and signing precedes broadcast, so a non-canonical Word would burn a one-time key leaf.
export const isCanonicalWordHex = (s: string) => {
  const h = s.trim();
  if (!/^[0-9a-fA-F]{96}$/.test(h)) return false;
  for (let i = 0; i < 12; i++) {
    const b = h.slice(i * 8, i * 8 + 8);
    const limb = parseInt(b.slice(6, 8) + b.slice(4, 6) + b.slice(2, 4) + b.slice(0, 2), 16);
    if (limb >= KB_P) return false;
  }
  return true;
};
const U32_MAX = 0xffffffff;
// Chain id is a uint32 input encoded into the chain_id Word; mint selector is a canonical
// KoalaBear field element (< KB_P) encoded as u32 in the signed commitment.
const inU32 = (s: string) => /^\d+$/.test(s.trim()) && Number(s.trim()) <= U32_MAX;
const inFieldPrime = (s: string) => /^\d+$/.test(s.trim()) && Number(s.trim()) < KB_P;

export function Bridge({ onNav }: { onNav: (v: View) => void }) {
  const [phase, setPhase] = useState<Phase>("compose");
  const [amount, setAmount] = useState("");
  const [chainId, setChainId] = useState("");
  const [mintSelector, setMintSelector] = useState("");
  const [dest, setDest] = useState("");
  const [ack, setAck] = useState(false);
  const [busy, setBusy] = useState(false);
  const [err, setErr] = useState<string>();
  const [preview, setPreview] = useState<BridgePreview>();
  const [result, setResult] = useState<BridgeResult>();

  const amountUnits = toUnits(amount);
  const composeValid =
    Number.isFinite(amountUnits) && amountUnits > 0 &&
    inU32(chainId) && inFieldPrime(mintSelector) && isHex96(dest) && isCanonicalWordHex(dest);

  const review = async () => {
    if (!composeValid) return;
    setBusy(true);
    setErr(undefined);
    try {
      const p = (await wallet.bridgelock(amountUnits, Number(chainId.trim()), Number(mintSelector.trim()),
        dest.trim().toLowerCase(), { preview: true })) as BridgePreview;
      setPreview(p);
      setAck(false);
      setPhase("review");
    } catch (e) {
      setErr((e as Error).message);
    } finally {
      setBusy(false);
    }
  };

  const confirm = async () => {
    if (!preview) return;
    setBusy(true);
    setErr(undefined);
    try {
      const r = (await wallet.bridgelock(amountUnits, Number(chainId.trim()), Number(mintSelector.trim()),
        dest.trim().toLowerCase(), { expectedMintCommitment: preview.mint_commitment })) as BridgeResult;
      setResult(r);
      setPhase("done");
    } catch (e) {
      const msg = (e as Error).message;
      if (/BRIDGE_PREVIEW_MISMATCH/.test(msg)) { setPreview(undefined); setPhase("compose"); }
      setErr(msg);
    } finally {
      setBusy(false);
    }
  };

  const reset = () => {
    setPhase("compose");
    setPreview(undefined);
    setResult(undefined);
    setAck(false);
    setErr(undefined);
  };

  if (phase === "done" && result) {
    return (
      <div className="stagger">
        <Panel title="Bridged out">
          <div className="amt" style={{ fontSize: 30, marginBottom: 14 }}>
            {coins(amountUnits)} <span className="coinunit">spec locked</span>
          </div>
          <div className="preview-line">
            <span className="kind">txid</span>
            <span className="hash">{result.txid}</span>
          </div>
          <div className="preview-line">
            <span className="kind">mint commitment</span>
            <span className="hash">{result.mint_commitment}</span>
          </div>
          <div className="preview-line">
            <span className="kind">status</span>
            <span className="v">{result.status}</span>
          </div>
          <p className="notice" style={{ marginTop: 16 }}>
            {coins(result.locked_units)} spec is now locked and bound to the destination chain (a signed
            wire field — there is no burn coin). Its value is minted on the destination chain by the bridge
            operator against the mint commitment above.
          </p>
          <div style={{ display: "flex", gap: 10, marginTop: 20 }}>
            <button className="btn primary" onClick={() => onNav("history")}>
              View in history
            </button>
            <button className="btn ghost" onClick={reset}>
              New bridge-out
            </button>
          </div>
        </Panel>
      </div>
    );
  }

  if (phase === "review" && preview) {
    return (
      <div className="stagger">
        <Panel title="Review bridge-out — this is irreversible">
          <div className="amt" style={{ fontSize: 28, marginBottom: 6 }}>
            {coins(preview.locked_units)} <span className="coinunit">spec leaves this chain</span>
          </div>
          <p className="notice" style={{ marginBottom: 16 }}>
            These coins are locked <b>against the mint commitment below</b> and minted on the destination
            chain. There is no way to unlock them on Specie. Check the destination carefully.
          </p>

          <div className="preview-line">
            <span className="kind">destination chain / mint selector</span>
            <span className="v">{chainId.trim()} / {mintSelector.trim()}</span>
          </div>
          <div className="preview-line">
            <span className="kind">destination address</span>
            <span className="hash">{shortHash(dest.trim().toLowerCase(), 10)}</span>
          </div>
          <div className="preview-line">
            <span className="kind">mint commitment</span>
            <span className="hash">{preview.mint_commitment}</span>
          </div>

          <div style={{ marginTop: 16 }}>
            <div className="preview-tot">
              <span className="k">Amount locked</span>
              <span className="v">{coins(preview.locked_units)} spec</span>
            </div>
            <div className="preview-tot">
              <span className="k">Fee</span>
              <span className="v">{coins(preview.fee_units)} spec</span>
            </div>
            <div className="preview-tot">
              <span className="k">Change (returns to you)</span>
              <span className="v">{coins(preview.change_units)} spec</span>
            </div>
            <div className="preview-tot">
              <span className="k">Inputs</span>
              <span className="v">{preview.inputs}</span>
            </div>
          </div>

          {preview.recovery_warning && (
            <div className="recovery-warn" style={{ marginTop: 14, padding: 12, border: "1px solid #c0392b", borderRadius: 8, background: "rgba(192,57,43,0.08)" }}>
              <strong>⚠ Restored-wallet risk</strong>
              <p style={{ margin: "6px 0 0", fontSize: 13, lineHeight: 1.4 }}>{preview.recovery_warning}</p>
            </div>
          )}

          <label className="row" style={{ gap: 10, alignItems: "center", margin: "16px 0 4px", cursor: "pointer" }}>
            <input type="checkbox" checked={ack} onChange={(e) => setAck(e.target.checked)} style={{ width: "auto" }} />
            <span className="k">I understand this permanently locks the coins on Specie (irreversible; the value moves to the destination chain)</span>
          </label>

          <ErrText msg={err} />
          {busy ? (
            <Signing label="Signing bridge-out…" sub="Signing the lock with the next unused leaf of your XMSS address and broadcasting to the node." />
          ) : (
            <div style={{ display: "flex", gap: 10, marginTop: 20 }}>
              <button className="btn primary" onClick={confirm} disabled={!ack}>
                Confirm &amp; lock — permanent
              </button>
              <button className="btn ghost" onClick={() => { setAck(false); setErr(undefined); setPhase("compose"); }}>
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
      <Panel title="Bridge out (lock-and-mint · tx v2)">
        <p className="notice" style={{ marginBottom: 16 }}>
          Permanently <b>locks</b> the coins in an unspendable on-chain UTXO, bound to a destination chain
          via a <span className="mono">mint_commitment</span> where the value is minted. The coins aren't
          destroyed (supply is unchanged) — they just can never be spent on Specie again. Irreversible.
        </p>

        <Field label="Amount (coins)">
          <input value={amount} onChange={(e) => setAmount(e.target.value)} inputMode="decimal" placeholder="0.0" />
        </Field>
        <div className="row" style={{ gap: 12 }}>
          <div style={{ flex: 1 }}>
            <Field label="Destination chain id">
              <input value={chainId} onChange={(e) => setChainId(e.target.value)} inputMode="numeric" placeholder="1" />
            </Field>
            {chainId.trim() && !inU32(chainId) && <span className="warn">⚠ chain id must be 0–4294967295</span>}
          </div>
          <div style={{ flex: 1 }}>
            <Field label="Mint selector">
              <input value={mintSelector} onChange={(e) => setMintSelector(e.target.value)} inputMode="numeric" placeholder="7" />
            </Field>
            {mintSelector.trim() && !inFieldPrime(mintSelector) && (
              <span className="warn">⚠ mint selector must be 0–2130706432 (&lt; field prime P)</span>
            )}
          </div>
        </div>
        <Field label="Destination address (48-byte hex)">
          <input value={dest} onChange={(e) => setDest(e.target.value)} spellCheck={false} placeholder="96 hex chars" />
        </Field>
        {dest && !isHex96(dest) && <span className="warn">⚠ destination must be 96 hex chars</span>}

        <button className="btn primary" onClick={review} disabled={busy || !composeValid} style={{ marginTop: 8 }}>
          {busy ? "Building…" : "Review"}
        </button>
        <ErrText msg={err} />
      </Panel>
    </div>
  );
}
