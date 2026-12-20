import { useEffect, useState } from "react";
import { biometric } from "../app/biometric";
import { getRetiredHandoffPackage, setRetiredHandoffPackage } from "../app/handoffSession";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";
import type { RetiredHandoffPackage } from "../rpc/types";
import { IconFingerprint, IconLock } from "../components/icons";
import { Copy, ErrText, Spinner } from "../components/ui";
import { Restore } from "./Restore";

// Unlock screen, shown when the backend reports the wallet is locked (seed encrypted at rest).
// Unlocks by passphrase or Touch ID; the key stays in the daemon and is never sent to the node.
// With Touch ID the passphrase stays on the native side (keychain to walletd).
// Also offers switching to Restore, receiver activation, or retired-source package redelivery.
export function Unlock({ onUnlocked }: { onUnlocked: () => void }) {
  const [pw, setPw] = useState("");
  const [busy, setBusy] = useState(false);
  const [err, setErr] = useState<string>();
  const [remember, setRemember] = useState(false);
  const [hasBiometric, setHasBiometric] = useState(false);
  const [bioAvailable, setBioAvailable] = useState(false);
  const [mode, setMode] = useState<"unlock" | "restore" | "activate" | "redeliver">("unlock");
  const [handoffJson, setHandoffJson] = useState("");
  const [activateNotice, setActivateNotice] = useState<string>();
  const [retiredPkg, setRetiredPkg] = useState<RetiredHandoffPackage | null>(() => getRetiredHandoffPackage());
  const [redeliverDest, setRedeliverDest] = useState("");
  const [redeliverReq, setRedeliverReq] = useState("");
  const [redeliverTid, setRedeliverTid] = useState("");
  const info = useAsync(() => wallet.getinfo(), []);

  useEffect(() => {
    let live = true;
    biometric.available().then((ok) => {
      if (!live || !ok) return;
      setBioAvailable(true);
      biometric.hasSecret().then((h) => { if (live) setHasBiometric(h); }).catch(() => {});
    }).catch(() => {});
    return () => { live = false; };
  }, []);

  const switchMode = (next: "unlock" | "restore" | "activate" | "redeliver") => {
    setPw("");
    setErr(undefined);
    setMode(next);
  };

  if (mode === "restore") return <Restore onDone={onUnlocked} onCancel={() => switchMode("unlock")} />;

  const alreadyUnlocked = (msg: string) => /already unlocked|"code":\s*-17/.test(msg);
  const needsDeviceTransfer = !!err && /DEVICE_TRANSFER_REQUIRED/.test(err);
  const needsHandoffActivation = !!err && /HANDOFF_AWAITING_ACTIVATION/.test(err);
  const sourceRetired = !!err && /HANDOFF_SOURCE_RETIRED/.test(err);

  const activateHandoff = async () => {
    setBusy(true);
    setErr(undefined);
    setActivateNotice(undefined);
    try {
      const parsed = JSON.parse(handoffJson.trim()) as Partial<RetiredHandoffPackage>;
      if (!parsed || typeof parsed !== "object" || !parsed.source_id || !parsed.destination_id ||
          !parsed.transfer_id || !parsed.blob_hex || !parsed.authority_hex) {
        throw new Error("Paste the complete JSON object returned by retirehandoff.");
      }
      const r = await wallet.activatehandoff(pw, parsed as RetiredHandoffPackage);
      setHandoffJson("");
      setMode("unlock");
      setActivateNotice(
        r.status === "already_active"
          ? "Handoff already active on this receiver — enter your passphrase to unlock."
          : "Handoff activated — enter your passphrase to unlock the moved signer.",
      );
    } catch (e) {
      setErr((e as Error).message);
    } finally {
      setPw("");
      setBusy(false);
    }
  };

  const redeliverHandoff = async () => {
    setBusy(true);
    setErr(undefined);
    try {
      const r = await wallet.retirehandoff(pw, redeliverDest.trim(), redeliverReq.trim(), redeliverTid.trim());
      setRetiredHandoffPackage(r);
      setRetiredPkg(r);
      setMode("unlock");
    } catch (e) {
      setErr((e as Error).message);
    } finally {
      setPw("");
      setBusy(false);
    }
  };

  if (mode === "activate") {
    return (
      <div className="center">
        <div className="card stagger">
          <div className="unlock-brand"><span className="mark">Spe<b>cie</b></span></div>
          <div className="lock-badge"><IconLock /></div>
          <h1 className="unlock-title">Activate planned handoff</h1>
          <p className="unlock-sub">
            Paste the retirement package JSON produced by the retired source signer and enter this receiver's
            passphrase.
          </p>
          <textarea
            value={handoffJson}
            onChange={(e) => setHandoffJson(e.target.value)}
            placeholder='{"source_id":"...","destination_id":"...","transfer_id":"...","blob_hex":"...","authority_hex":"..."}'
            spellCheck={false}
            rows={5}
            className="input-lg"
            style={{ resize: "vertical", fontFamily: "var(--mono, monospace)", fontSize: 12 }}
            autoFocus
          />
          <input
            type="password"
            value={pw}
            onChange={(e) => setPw(e.target.value)}
            onKeyDown={(e) => { if (e.key === "Enter" && pw && handoffJson.trim() && !busy) activateHandoff(); }}
            placeholder="Receiver passphrase"
            autoComplete="current-password"
            className="input-lg"
            style={{ marginTop: 12 }}
          />
          <button
            className="btn primary btn-full"
            style={{ marginTop: 14 }}
            onClick={activateHandoff}
            disabled={busy || !pw || !handoffJson.trim()}
          >
            {busy ? <><Spinner /> Activating…</> : "Activate handoff"}
          </button>
          <ErrText msg={err} />
          <div className="unlock-foot" style={{ justifyContent: "center" }}>
            <button className="linkbtn" onClick={() => switchMode("unlock")}>Back</button>
          </div>
        </div>
      </div>
    );
  }

  if (mode === "redeliver") {
    return (
      <div className="center">
        <div className="card stagger">
          <div className="unlock-brand"><span className="mark">Spe<b>cie</b></span></div>
          <div className="lock-badge"><IconLock /></div>
          <h1 className="unlock-title">Redeliver activation package</h1>
          <p className="unlock-sub">
            Re-authenticate a retired source installation to retrieve the pinned activation package for the original
            destination and transfer ID.
          </p>
          <input
            value={redeliverDest}
            onChange={(e) => setRedeliverDest(e.target.value)}
            placeholder="Destination ID"
            spellCheck={false}
            className="input-lg"
            autoFocus
          />
          <input
            value={redeliverReq}
            onChange={(e) => setRedeliverReq(e.target.value)}
            placeholder="Receiver request (hex)"
            spellCheck={false}
            className="input-lg"
            style={{ marginTop: 10, fontFamily: "var(--mono, monospace)" }}
          />
          <input
            value={redeliverTid}
            onChange={(e) => setRedeliverTid(e.target.value)}
            placeholder="Transfer ID (hex)"
            spellCheck={false}
            className="input-lg"
            style={{ marginTop: 10, fontFamily: "var(--mono, monospace)" }}
          />
          <input
            type="password"
            value={pw}
            onChange={(e) => setPw(e.target.value)}
            onKeyDown={(e) => {
              if (e.key === "Enter" && pw && redeliverDest.trim() && redeliverReq.trim() && redeliverTid.trim() && !busy)
                redeliverHandoff();
            }}
            placeholder="Source passphrase"
            autoComplete="current-password"
            className="input-lg"
            style={{ marginTop: 10 }}
          />
          <button
            className="btn primary btn-full"
            style={{ marginTop: 14 }}
            onClick={redeliverHandoff}
            disabled={busy || !pw || !redeliverDest.trim() || !redeliverReq.trim() || !redeliverTid.trim()}
          >
            {busy ? <><Spinner /> Retrieving…</> : "Retrieve activation package"}
          </button>
          <ErrText msg={err} />
          <div className="unlock-foot" style={{ justifyContent: "center" }}>
            <button className="linkbtn" onClick={() => switchMode("unlock")}>Back</button>
          </div>
        </div>
      </div>
    );
  }

  const unlockWithPassphrase = async () => {
    setBusy(true);
    setErr(undefined);
    try {
      await wallet.walletunlock(pw);
      if (remember && bioAvailable) {
        try { await biometric.remember(pw); } catch { }
      }
      setPw("");
      onUnlocked();
    } catch (e) {
      const msg = (e as Error).message;
      if (alreadyUnlocked(msg)) { setPw(""); onUnlocked(); return; }
      setErr(msg);
    } finally {
      setBusy(false);
    }
  };

  const unlockWithTouchId = async () => {
    setBusy(true);
    setErr(undefined);
    try {
      await biometric.unlock();
      onUnlocked();
    } catch (e) {
      const msg = (e as Error).message;
      if (alreadyUnlocked(msg)) { onUnlocked(); return; }
      setErr(msg);
    } finally {
      setBusy(false);
    }
  };

  return (
    <div className="center">
      <div className="card stagger">
        <div className="unlock-brand">
          <span className="mark">
            Spe<b>cie</b>
          </span>
        </div>

        <div className="lock-badge">
          <IconLock />
        </div>
        <h1 className="unlock-title">Wallet locked</h1>
        <p className="unlock-sub">Enter your passphrase to sign this session</p>

        <input
          type="password"
          value={pw}
          onChange={(e) => setPw(e.target.value)}
          onKeyDown={(e) => { if (e.key === "Enter" && pw && !busy) unlockWithPassphrase(); }}
          placeholder="Passphrase"
          className="input-lg"
          autoFocus
        />
        <button className="btn primary btn-full" style={{ marginTop: 14 }} onClick={unlockWithPassphrase} disabled={busy || !pw}>
          {busy ? <><Spinner /> Unlocking…</> : "Unlock"}
        </button>

        {bioAvailable && !hasBiometric && (
          <label className="optin">
            <input type="checkbox" checked={remember} onChange={(e) => setRemember(e.target.checked)} />
            <span>Enable Touch ID for next time</span>
          </label>
        )}

        {hasBiometric && (
          <>
            <div className="orline"><span>or</span></div>
            <button className="btn ghost btn-full" onClick={unlockWithTouchId} disabled={busy}>
              <IconFingerprint style={{ width: 26, height: 26, color: "var(--gold)" }} />
              Unlock with Touch ID
            </button>
          </>
        )}

        {retiredPkg && (
          <div className="notice" style={{ marginTop: 12, textAlign: "left", fontSize: 13, borderColor: "var(--gold)" }}>
            <b>Source retired — activation package ready.</b> Copy this JSON and paste it into <b>Activate handoff</b>{" "}
            on the prepared receiving device before dismissing.
            <div className="hash" style={{ margin: "8px 0", wordBreak: "break-all", whiteSpace: "pre-wrap", fontSize: 11 }}>
              {JSON.stringify(retiredPkg, null, 2)}
            </div>
            <div className="row" style={{ gap: 10 }}>
              <Copy text={JSON.stringify(retiredPkg, null, 2)} />
              <button className="btn ghost" onClick={() => { setRetiredHandoffPackage(null); setRetiredPkg(null); }}>
                Dismiss
              </button>
            </div>
          </div>
        )}

        {activateNotice && (
          <div className="notice" style={{ marginTop: 12, textAlign: "left", fontSize: 13 }}>
            {activateNotice}
          </div>
        )}

        {needsDeviceTransfer && (
          <div className="notice" style={{ marginTop: 12, textAlign: "left", fontSize: 13, lineHeight: 1.45, borderColor: "var(--gold)" }}>
            <b>Copied wallet directory refused.</b> Specie allows one active signer per recovery phrase and refuses to
            unlock a copied data directory. To move an active wallet safely, run <b>Planned handoff</b> from the
            original device (prepare a fresh receiver under <b>Restore from backup</b>). If the original device is
            gone, use <b>Restore from backup</b> as your sole device or evacuate with disaster recovery.
          </div>
        )}

        {needsHandoffActivation && (
          <div className="notice" style={{ marginTop: 12, textAlign: "left", fontSize: 13, lineHeight: 1.45, borderColor: "var(--gold)" }}>
            <b>Prepared receiver awaiting activation.</b> Retire the original source signer in its Settings and paste
            the retirement package into{" "}
            <button className="linkbtn" onClick={() => switchMode("activate")}>
              Activate handoff
            </button>.
          </div>
        )}

        {sourceRetired && (
          <div className="notice" style={{ marginTop: 12, textAlign: "left", fontSize: 13, lineHeight: 1.45, borderColor: "var(--gold)" }}>
            <b>This source signer has been retired.</b> Unlocking is permanently disabled here. If delivery to the
            prepared receiver was interrupted, use{" "}
            <button className="linkbtn" onClick={() => switchMode("redeliver")}>
              Redeliver package
            </button>{" "}
            to retrieve the pinned activation package.
          </div>
        )}

        <ErrText msg={err} />

        <div className="unlock-foot">
          <span className="unlock-net">
            <span className="dot" /> {info.data?.network ?? "regtest"} · tip {(info.data?.tip ?? 0).toLocaleString()}
          </span>
          <span className="row" style={{ gap: 12, flexWrap: "wrap", justifyContent: "flex-end" }}>
            <button className="linkbtn" onClick={() => switchMode("activate")}>
              Activate handoff
            </button>
            <button className="linkbtn" onClick={() => switchMode("redeliver")}>
              Redeliver package
            </button>
            <button className="linkbtn" onClick={() => switchMode("restore")}>
              Restore from backup
            </button>
          </span>
        </div>
      </div>
    </div>
  );
}
