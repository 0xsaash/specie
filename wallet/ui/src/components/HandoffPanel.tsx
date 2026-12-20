import { useState } from "react";
import { networkLabel } from "../app/format";
import { setRetiredHandoffPackage } from "../app/handoffSession";
import { wallet } from "../app/wallet";
import { Copy, ErrText, Field, Panel, Spinner, Stat } from "./ui";
import type { HandoffPreview, HandoffStageResult, RetiredHandoffPackage } from "../rpc/types";

// Move wallet to a new device (source side): verify the new device's pairing codes, prepare the
// transfer snapshot, then permanently deactivate this device to produce the transfer package.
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
    <Panel title="Move wallet to a new device">
      <p className="k" style={{ marginBottom: 16, lineHeight: 1.55 }}>
        Specie only allows one active device per wallet. To switch computers safely: on your new device, choose{" "}
        <b>Restore → Move from another device</b>, then paste the <b>New device ID</b> and <b>Pairing code</b>{" "}
        it gives you below.
      </p>

      <Field label="New device ID">
        <input
          value={destId}
          onChange={(e) => { setDestId(e.target.value); resetProgress(); }}
          placeholder="Paste New device ID from the new device"
          spellCheck={false}
        />
      </Field>

      <Field label="Pairing code">
        <input
          value={receiverReq}
          onChange={(e) => { setReceiverReq(e.target.value); resetProgress(); }}
          placeholder="Paste Pairing code from the new device"
          spellCheck={false}
          className="mono"
        />
      </Field>

      <div className="row" style={{ justifyContent: "flex-start", gap: 10, flexWrap: "wrap" }}>
        <button className="btn ghost" onClick={runPreview} disabled={busy !== null || !destId.trim()}>
          {busy === "preview" ? <><Spinner /> Checking…</> : "1. Verify new device"}
        </button>
        <button
          className="btn primary"
          onClick={runStage}
          disabled={busy !== null || !destId.trim() || !receiverReq.trim() || !preview?.receiver_verified}
        >
          {busy === "stage" ? <><Spinner /> Preparing…</> : "2. Prepare transfer"}
        </button>
      </div>

      {preview && (
        <div style={{ marginTop: 16 }}>
          <Stat
            k="Verification"
            v={preview.receiver_verified
              ? <span className="pos">Verified · {networkLabel(preview.network)}</span>
              : <span className="neg">Unverified — paste the Pairing code to continue</span>}
          />
          <Stat k="New device ID" v={<span className="mono">{preview.destination_id}</span>} />
          <details className="raw" style={{ marginTop: 8 }}>
            <summary>Technical details</summary>
            <div style={{ marginTop: 8 }}>
              <Stat k="This device ID" v={<span className="mono">{preview.source_id}</span>} />
              <Stat k="Account" v={String(preview.account)} />
              <Stat k="Addresses" v={`${preview.receive_addresses} receive · ${preview.change_addresses} change`} />
              <Stat k="Recorded signatures" v={String(preview.bound_leaves)} />
              <Stat
                k="Frozen paths"
                v={`${preview.frozen_branches} branch${preview.frozen_branches === 1 ? "" : "es"} · ${preview.frozen_addresses} address${preview.frozen_addresses === 1 ? "" : "es"}`}
              />
            </div>
          </details>
        </div>
      )}

      {staged && !retired && (
        <div className="notice danger" style={{ marginTop: 16 }}>
          <b>Transfer ready</b> — this device still works normally until you finish Step 3.
          <div className="k" style={{ marginTop: 10 }}>Transfer ID</div>
          <div className="hash" style={{ margin: "4px 0 10px", wordBreak: "break-all" }}>{staged.transfer_id}</div>
          <p style={{ margin: "0 0 10px" }}>
            <b className="neg">Step 3 permanently turns off sending on this device</b> and creates the transfer
            package for <span className="mono">{staged.destination_id}</span>. Keep this computer's files until
            your new device unlocks cleanly.
          </p>
          <label className="optin" style={{ marginBottom: 10 }}>
            <input type="checkbox" checked={retireAck} onChange={(e) => setRetireAck(e.target.checked)} />
            <span>I checked the New device ID and Transfer ID and want to deactivate this device.</span>
          </label>
          <div className="row" style={{ gap: 10 }}>
            <input
              type="password"
              aria-label="Wallet passphrase to deactivate this device"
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
              {busy === "retire" ? <><Spinner /> Deactivating…</> : "3. Deactivate this device"}
            </button>
          </div>
        </div>
      )}

      {retired && (
        <div className="notice warning" style={{ marginTop: 16 }}>
          <b>This device is now deactivated.</b> Copy the transfer package below, then open{" "}
          <b>Finish device move</b> on your new device's lock screen and paste it there.
          <div className="rawhex" style={{ margin: "10px 0", whiteSpace: "pre-wrap" }}>
            {pkgJson}
          </div>
          <div className="row" style={{ justifyContent: "flex-start", gap: 10 }}>
            <Copy text={pkgJson} />
            <button className="btn ghost" onClick={() => { setRetiredHandoffPackage(null); setRetired(undefined); }}>Done</button>
          </div>
        </div>
      )}

      <ErrText msg={err} />
    </Panel>
  );
}
