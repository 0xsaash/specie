// Bridge screen: permanently locks coins on Specie for minting on a registered spend layer.
// Flow: compose -> dry-run review pinning mint_commitment -> irreversible confirm.

import { useState } from "react";
import type { View } from "../app/nav";
import { coins, coinsExact, shortHash, ticker, toUnits } from "../app/format";
import { wallet } from "../app/wallet";
import type { BridgePreview, BridgeResult } from "../rpc/types";
import { ErrText, Field, Panel, Signing } from "../components/ui";

type Phase = "compose" | "review" | "done";

const isHex96 = (s: string) => /^[0-9a-fA-F]{96}$/.test(s.trim());
const KB_P = 0x7f000001;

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
const inU32 = (s: string) => /^\d+$/.test(s.trim()) && Number(s.trim()) <= U32_MAX;
const inFieldPrime = (s: string) => /^\d+$/.test(s.trim()) && Number(s.trim()) < KB_P;

export function Bridge({ onNav, network }: { onNav: (v: View) => void; network?: string }) {
  const unit = ticker(network);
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
      const p = (await wallet.bridgelock(
        amountUnits,
        Number(chainId.trim()),
        Number(mintSelector.trim()),
        dest.trim().toLowerCase(),
        { preview: true }
      )) as BridgePreview;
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
      const r = (await wallet.bridgelock(
        amountUnits,
        Number(chainId.trim()),
        Number(mintSelector.trim()),
        dest.trim().toLowerCase(),
        { expectedMintCommitment: preview.mint_commitment }
      )) as BridgeResult;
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
        <Panel title="Locked for spend layer">
          <div className="amt" style={{ fontSize: 30, marginBottom: 12 }} title={`${coinsExact(amountUnits)} ${unit}`}>
            {coins(amountUnits)} <span className="coinunit">{unit} locked</span>
          </div>
          <p className="k" style={{ marginBottom: 14, lineHeight: 1.55 }}>
            {coins(result.locked_units)} {unit} is locked in the destination layer&apos;s segregated reserve pool.
            Present the mint commitment below on the destination layer once confirmed.
          </p>
          <div className="preview-line">
            <span className="kind">Transaction ID</span>
            <span className="hash">{shortHash(result.txid, 12)}</span>
          </div>
          <div className="preview-line">
            <span className="kind">Mint commitment</span>
            <span className="hash">{result.mint_commitment}</span>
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
              New bridge lock
            </button>
          </div>
        </Panel>
      </div>
    );
  }

  if (phase === "review" && preview) {
    return (
      <div className="stagger">
        <Panel title="Review bridge lock — irreversible">
          <div className="amt" style={{ fontSize: 28, marginBottom: 8 }} title={`${coinsExact(preview.locked_units)} ${unit}`}>
            {coins(preview.locked_units)} <span className="coinunit">{unit} locked</span>
          </div>
          <p className="notice warning" style={{ marginBottom: 16 }}>
            These coins move into the destination spend layer&apos;s reserve pool and cannot be unlocked directly
            on Specie without a valid burn proof from that layer. Double-check the destination carefully.
          </p>

          <div className="preview-tot">
            <span className="k">Amount locked</span>
            <span className="v">{coins(preview.locked_units)} {unit}</span>
          </div>
          <div className="preview-tot">
            <span className="k">Fee ceiling</span>
            <span className="v">{coinsExact(preview.fee_units)} {unit}</span>
          </div>
          <div className="preview-tot">
            <span className="k">Change returning to you</span>
            <span className="v">{coins(preview.change_units)} {unit}</span>
          </div>

          <div className="preview-line" style={{ marginTop: 10 }}>
            <span className="kind">Destination layer / selector</span>
            <span className="v">{chainId.trim()} / {mintSelector.trim()}</span>
          </div>
          <div className="preview-line">
            <span className="kind">Destination recipient</span>
            <span className="hash">{shortHash(dest.trim().toLowerCase(), 10)}</span>
          </div>
          <div className="preview-line">
            <span className="kind">Mint commitment</span>
            <span className="hash">{preview.mint_commitment}</span>
          </div>

          {preview.recovery_warning && (
            <div className="notice danger" style={{ marginTop: 14 }}>
              <strong>⚠ Restored-wallet risk</strong>
              <p style={{ margin: "6px 0 0", fontSize: 13 }}>{preview.recovery_warning}</p>
            </div>
          )}

          <label className="optin" style={{ margin: "16px 0 6px" }}>
            <input type="checkbox" checked={ack} onChange={(e) => setAck(e.target.checked)} />
            <span>I understand this lock is irreversible on Specie and moves value into the destination spend layer.</span>
          </label>

          <ErrText msg={err} />
          {busy ? (
            <Signing label="Signing bridge lock…" sub="Signing with the next unused one-time key and handing to your node." />
          ) : (
            <div style={{ display: "flex", gap: 10, marginTop: 18 }}>
              <button className="btn primary" onClick={confirm} disabled={!ack}>
                Confirm &amp; lock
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
      <Panel title="Move to a spend layer">
        <p className="k" style={{ marginBottom: 16, lineHeight: 1.55 }}>
          Lock {unit} into a registered spend layer&apos;s segregated reserve pool so you can mint and spend
          privately on that layer. Locking is irreversible until redeemed back with a burn proof.
        </p>

        <Field label={`Amount (${unit})`}>
          <input value={amount} onChange={(e) => setAmount(e.target.value)} inputMode="decimal" placeholder="0.0" />
        </Field>
        <div className="grid2">
          <div>
            <Field label="Destination layer ID">
              <input value={chainId} onChange={(e) => setChainId(e.target.value)} inputMode="numeric" placeholder="1" />
            </Field>
            {chainId.trim() && !inU32(chainId) && <span className="warn">⚠ chain id must be 0–4294967295</span>}
          </div>
          <div>
            <Field label="Mint selector">
              <input value={mintSelector} onChange={(e) => setMintSelector(e.target.value)} inputMode="numeric" placeholder="7" />
            </Field>
            {mintSelector.trim() && !inFieldPrime(mintSelector) && (
              <span className="warn">⚠ mint selector must be 0–2130706432 (&lt; field prime P)</span>
            )}
          </div>
        </div>
        <Field label="Destination recipient (96-character hex)">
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
