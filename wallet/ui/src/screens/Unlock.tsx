import { useEffect, useState } from "react";
import { biometric } from "../app/biometric";
import { networkLabel } from "../app/format";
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
        throw new Error("Paste the complete transfer package produced by your old device.");
      }
      const r = await wallet.activatehandoff(pw, parsed as RetiredHandoffPackage);
      setHandoffJson("");
      setMode("unlock");
      setActivateNotice(
        r.status === "already_active"
          ? "Device move already complete — enter your passphrase to unlock."
          : "Device move complete — enter your passphrase to unlock your wallet.",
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
          <h1 className="unlock-title">Finish device move</h1>
          <p className="unlock-sub">
            Paste the transfer package from your old device and enter the passphrase you set on this device.
          </p>
          <textarea
            value={handoffJson}
            onChange={(e) => setHandoffJson(e.target.value)}
            placeholder='Paste transfer package JSON from your old device'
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
            placeholder="Passphrase for this device"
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
            {busy ? <><Spinner /> Activating…</> : "Complete move"}
          </button>
          <ErrText msg={err} />
          <div className="unlock-foot" style={{ justifyContent: "space-between", flexWrap: "wrap", gap: 8 }}>
            <button className="linkbtn" onClick={() => switchMode("unlock")}>Back</button>
            <button className="linkbtn" onClick={() => switchMode("redeliver")}>
              Re-export package from old device
            </button>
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
          <h1 className="unlock-title">Re-export transfer package</h1>
          <p className="unlock-sub">
            Lost the transfer package after deactivating this device? Re-enter the original move details and
            passphrase to export it again.
          </p>
          <input
            value={redeliverDest}
            onChange={(e) => setRedeliverDest(e.target.value)}
            placeholder="New device ID"
            spellCheck={false}
            className="input-lg"
            autoFocus
          />
          <input
            value={redeliverReq}
            onChange={(e) => setRedeliverReq(e.target.value)}
            placeholder="Pairing code"
            spellCheck={false}
            className="input-lg"
            style={{ marginTop: 10, fontFamily: "var(--mono, monospace)" }}
          />
          <input
            value={redeliverTid}
            onChange={(e) => setRedeliverTid(e.target.value)}
            placeholder="Transfer ID"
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
            placeholder="Passphrase for this device"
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
            {busy ? <><Spinner /> Exporting…</> : "Export transfer package"}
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
          <div className="notice warning" style={{ marginTop: 12, textAlign: "left", fontSize: 13 }}>
            <b>This device is now deactivated — transfer package ready.</b> Copy this package and paste it into{" "}
            <b>Finish device move</b> on your new device before dismissing.
            <div className="rawhex" style={{ margin: "8px 0", whiteSpace: "pre-wrap", fontSize: 11 }}>
              {JSON.stringify(retiredPkg, null, 2)}
            </div>
            <div className="row" style={{ justifyContent: "flex-start", gap: 10 }}>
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
          <div className="notice warning" style={{ marginTop: 12, textAlign: "left", fontSize: 13, lineHeight: 1.45 }}>
            <b>Copied wallet folder refused.</b> Specie only allows one active device per wallet and will not
            unlock a copied folder. To switch computers safely, use <b>Settings → Move wallet</b> on the original
            device (and choose <b>Restore → Move from another device</b> here). If the old device is gone, use{" "}
            <b>Restore wallet</b> instead.
          </div>
        )}

        {needsHandoffActivation && (
          <div className="notice warning" style={{ marginTop: 12, textAlign: "left", fontSize: 13, lineHeight: 1.45 }}>
            <b>Waiting for transfer from your old device.</b> Finish deactivating your old wallet in{" "}
            <b>Settings → Move wallet</b>, then paste the transfer package into{" "}
            <button className="linkbtn" onClick={() => switchMode("activate")}>
              Finish device move
            </button>.
          </div>
        )}

        {sourceRetired && (
          <div className="notice warning" style={{ marginTop: 12, textAlign: "left", fontSize: 13, lineHeight: 1.45 }}>
            <b>This device has been deactivated.</b> Sending is permanently turned off here because your wallet
            was moved to a new device. If you need the transfer package again, click{" "}
            <button className="linkbtn" onClick={() => switchMode("redeliver")}>
              Re-export transfer package
            </button>.
          </div>
        )}

        <ErrText msg={err} />

        <div className="unlock-foot">
          <span className="unlock-net">
            <span className="dot" /> {networkLabel(info.data?.network)} · #{(info.data?.tip ?? 0).toLocaleString()}
          </span>
          <span className="row" style={{ gap: 12, flexWrap: "wrap", justifyContent: "flex-end" }}>
            <button className="linkbtn" onClick={() => switchMode("activate")}>
              Finish device move
            </button>
            <button className="linkbtn" onClick={() => switchMode("restore")}>
              Restore wallet
            </button>
          </span>
        </div>
      </div>
    </div>
  );
}
