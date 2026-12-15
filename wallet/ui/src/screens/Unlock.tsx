import { useEffect, useState } from "react";
import { biometric } from "../app/biometric";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";
import { IconFingerprint, IconLock } from "../components/icons";
import { ErrText, Spinner } from "../components/ui";
import { Restore } from "./Restore";

// Unlock screen, shown when the backend reports the wallet is locked (seed encrypted at rest).
// Unlocks by passphrase or Touch ID; the key stays in the daemon and is never sent to the node.
// With Touch ID the passphrase stays on the native side (keychain to walletd).
// Also offers switching to the Restore flow.
export function Unlock({ onUnlocked }: { onUnlocked: () => void }) {
  const [pw, setPw] = useState("");
  const [busy, setBusy] = useState(false);
  const [err, setErr] = useState<string>();
  const [remember, setRemember] = useState(false);
  const [hasBiometric, setHasBiometric] = useState(false);
  const [bioAvailable, setBioAvailable] = useState(false);
  const [mode, setMode] = useState<"unlock" | "restore">("unlock");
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

  if (mode === "restore") return <Restore onDone={onUnlocked} onCancel={() => setMode("unlock")} />;

  const alreadyUnlocked = (msg: string) => /already unlocked|"code":\s*-17/.test(msg);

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

        <ErrText msg={err} />

        <div className="unlock-foot">
          <span className="unlock-net">
            <span className="dot" /> {info.data?.network ?? "regtest"} · tip {(info.data?.tip ?? 0).toLocaleString()}
          </span>
          <button className="linkbtn" onClick={() => { setErr(undefined); setMode("restore"); }}>
            Restore from backup
          </button>
        </div>
      </div>
    </div>
  );
}
