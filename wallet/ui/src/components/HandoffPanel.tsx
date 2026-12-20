import { useState } from "react";
import { setRetiredHandoffPackage } from "../app/handoffSession";
import { wallet } from "../app/wallet";
import { Copy, ErrText, Panel, Spinner, Stat } from "./ui";
import type { HandoffPreview, HandoffStageResult, RetiredHandoffPackage } from "../rpc/types";

// Planned single-signer handoff (source side): preview receiver scope, stage an encrypted snapshot,
// then permanently retire this signing installation to produce the activation package for the receiver.
export function HandoffPanel() {
  const [destId, setDestId] = useState("");
  const [receiverReq, setReceiverReq] = useState("");
  const [preview, setPreview] = useState<HandoffPreview>();
  const [staged, setStaged] = useState<HandoffStageResult>();
  const [retired, setRetired] = useState<RetiredHandoffPackage>();
  const [retirePw, setRetirePw] = useState("");
  const [retireAck, setRetireAck] = useState(false);
  const [busy, setBusy] = useState<"preview" | "stage" | "retire" | null>(null);
  const [err, setErr] = useState<string>();

  const resetProgress = () => {
    setPreview(undefined);
    setStaged(undefined);
    setRetired(undefined);
    setRetireAck(false);
    setErr(undefined);
  };

  const runPreview = async () => {
    setBusy("preview");
    setErr(undefined);
    setStaged(undefined);
    setRetired(undefined);
    try {
      const r = await wallet.previewhandoff(destId.trim(), receiverReq.trim() || undefined);
      setPreview(r);
    } catch (e) {
      setErr((e as Error).message);
    } finally {
      setBusy(null);
    }
  };

  const runStage = async () => {
    setBusy("stage");
    setErr(undefined);
    setRetired(undefined);
    try {
      const r = await wallet.stagehandoff(destId.trim(), receiverReq.trim());
      setStaged(r);
      setRetireAck(false);
    } catch (e) {
      setErr((e as Error).message);
    } finally {
      setBusy(null);
    }
  };

  const runRetire = async () => {
    if (!staged) return;
    setBusy("retire");
    setErr(undefined);
    try {
      const r = await wallet.retirehandoff(retirePw, destId.trim(), receiverReq.trim(), staged.transfer_id);
      setRetiredHandoffPackage(r);
      setRetired(r);
    } catch (e) {
      setErr((e as Error).message);
    } finally {
      setRetirePw("");
      setBusy(null);
    }
  };

  const pkgJson = retired ? JSON.stringify(retired, null, 2) : "";

  return (
    <Panel title="Move wallet (Planned handoff)">
      <p className="notice" style={{ marginBottom: 14 }}>
        Specie enforces <b>one active signing installation per recovery phrase</b>. To move this wallet to a new
        machine without risking key reuse: prepare the receiver on the new device (<b>Restore → Prepare handoff
        receiver</b>), paste its destination ID and receiver request below, preview, stage, and retire this source.
      </p>

      <div className="k" style={{ marginBottom: 6 }}>Receiver destination ID</div>
      <input
        value={destId}
        onChange={(e) => { setDestId(e.target.value); resetProgress(); }}
        placeholder="destination_id from the prepared receiving device"
        spellCheck={false}
        style={{ width: "100%", marginBottom: 10 }}
      />

      <div className="k" style={{ marginBottom: 6 }}>Receiver request (hex)</div>
      <input
        value={receiverReq}
        onChange={(e) => { setReceiverReq(e.target.value); resetProgress(); }}
        placeholder="receiver_request hex from the prepared receiving device"
        spellCheck={false}
        style={{ width: "100%", marginBottom: 12, fontFamily: "var(--mono, monospace)" }}
      />

      <div className="row" style={{ gap: 10, flexWrap: "wrap" }}>
        <button className="btn" onClick={runPreview} disabled={busy !== null || !destId.trim()}>
          {busy === "preview" ? <><Spinner /> Checking…</> : "1. Preview handoff"}
        </button>
        <button
          className="btn primary"
          onClick={runStage}
          disabled={busy !== null || !destId.trim() || !receiverReq.trim() || !preview?.receiver_verified}
        >
          {busy === "stage" ? <><Spinner /> Staging…</> : "2. Stage snapshot"}
        </button>
      </div>

      {preview && (
        <div style={{ marginTop: 14 }}>
          <Stat k="Source ID" v={<span className="mono">{preview.source_id}</span>} />
          <Stat k="Destination ID" v={<span className="mono">{preview.destination_id}</span>} />
          <Stat
            k="Receiver request"
            v={preview.receiver_verified
              ? <span className="pos">verified for {preview.network} · account {preview.account}</span>
              : <span className="neg">unverified — supply receiver request to stage</span>}
          />
          <Stat k="Addresses" v={`${preview.receive_addresses} receive · ${preview.change_addresses} change`} />
          <Stat k="Bound leaves" v={String(preview.bound_leaves)} />
          <Stat
            k="Frozen paths"
            v={`${preview.frozen_branches} branch${preview.frozen_branches === 1 ? "" : "es"} · ${preview.frozen_addresses} address${preview.frozen_addresses === 1 ? "" : "es"}`}
          />
        </div>
      )}

      {staged && !retired && (
        <div className="notice" style={{ marginTop: 14, borderColor: "var(--neg, #c0392b)" }}>
          <b>Snapshot staged</b> (this source is still active until retired).
          <div className="k" style={{ marginTop: 8 }}>Transfer ID</div>
          <div className="hash" style={{ margin: "4px 0 10px", wordBreak: "break-all" }}>{staged.transfer_id}</div>
          <p style={{ margin: "0 0 10px" }}>
            <b className="neg">Step 3 permanently retires this installation as a signer</b> before producing the
            activation package for <span className="mono">{staged.destination_id}</span>. Keep this machine's records
            until the receiver unlocks cleanly.
          </p>
          <label className="optin" style={{ marginBottom: 10 }}>
            <input type="checkbox" checked={retireAck} onChange={(e) => setRetireAck(e.target.checked)} />
            <span>I verified the destination ID and transfer ID and want to permanently retire this signer.</span>
          </label>
          <div className="row" style={{ gap: 10 }}>
            <input
              type="password"
              aria-label="Wallet passphrase to retire source signer"
              autoComplete="current-password"
              value={retirePw}
              onChange={(e) => setRetirePw(e.target.value)}
              onKeyDown={(e) => { if (e.key === "Enter" && retireAck && retirePw && busy === null) runRetire(); }}
              placeholder="Wallet passphrase"
              style={{ flex: 1 }}
            />
            <button
              className="btn primary"
              onClick={runRetire}
              disabled={busy !== null || !retireAck || !retirePw}
            >
              {busy === "retire" ? <><Spinner /> Retiring…</> : "3. Retire source"}
            </button>
          </div>
        </div>
      )}

      {retired && (
        <div className="notice" style={{ marginTop: 14, borderColor: "var(--gold)" }}>
          <b>Source retired.</b> Copy this activation package and paste it into <b>Activate handoff</b> on the
          prepared receiving device (then unlock the receiver). Repeating the same retirement request redelivers this
          exact package if transfer is interrupted.
          <div className="hash" style={{ margin: "10px 0", wordBreak: "break-all", whiteSpace: "pre-wrap" }}>
            {pkgJson}
          </div>
          <div className="row" style={{ gap: 10 }}>
            <Copy text={pkgJson} />
            <button className="btn ghost" onClick={() => { setRetiredHandoffPackage(null); setRetired(undefined); }}>Done</button>
          </div>
        </div>
      )}

      <ErrText msg={err} />
    </Panel>
  );
}
