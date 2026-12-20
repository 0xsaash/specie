import { useRef, useState } from "react";
import { passphraseHint, passphraseOk } from "../app/passphrase";
import { wallet } from "../app/wallet";
import type { ImportMnemonicResult, RescanResult, VaultImport } from "../rpc/types";
import { IconLock } from "../components/icons";
import { Copy, ErrText, Spinner, Stat } from "../components/ui";

function fileBytesToHex(buf: ArrayBuffer): string {
  const bytes = new Uint8Array(buf);
  const text = new TextDecoder("utf-8", { fatal: false }).decode(bytes).trim();
  if (text.length >= 2 && text.length % 2 === 0 && /^[0-9a-fA-F]+$/.test(text)) return text;
  return Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
}

// Restore-from-backup screen: imports a BIP39 recovery phrase, sets a new passphrase, then runs
// a seed-only recovery scan to rediscover the wallet's coins — or prepares a locked receiving
// installation for a planned single-signer handoff.
// Shared by the Unlock screen (locked wallet) and Onboarding (first run, no wallet yet).
export function Restore({ onDone, onCancel }: { onDone: () => void; onCancel: () => void }) {
  const [intent, setIntent] = useState<"restore" | "handoff">("restore");
  const [phrase, setPhrase] = useState("");
  const [pw, setPw] = useState("");
  const [pw2, setPw2] = useState("");
  const [busy, setBusy] = useState(false);
  const [err, setErr] = useState<string>();
  const [phase, setPhase] = useState<"form" | "scanning" | "done" | "handoff_ready">("form");
  const [scan, setScan] = useState<RescanResult>();
  const [scanErr, setScanErr] = useState<string>();
  const [handoffPrep, setHandoffPrep] = useState<ImportMnemonicResult>();
  const [needsOverwrite, setNeedsOverwrite] = useState(false);
  const [overwriteAck, setOverwriteAck] = useState(false);
  const [needsSoleDevice, setNeedsSoleDevice] = useState(false);
  const [soleDeviceAck, setSoleDeviceAck] = useState(false);
  const [vaultImp, setVaultImp] = useState<VaultImport>();
  const [vaultBusy, setVaultBusy] = useState(false);
  const [vaultErr, setVaultErr] = useState<string>();
  const fileInputRef = useRef<HTMLInputElement>(null);

  const importBackupFile = async (file: File) => {
    setVaultBusy(true);
    setVaultErr(undefined);
    setVaultImp(undefined);
    try {
      const hex = fileBytesToHex(await file.arrayBuffer());
      setVaultImp(await wallet.vaultimport(hex));
    } catch (e) {
      setVaultErr((e as Error).message);
    } finally {
      setVaultBusy(false);
      if (fileInputRef.current) fileInputRef.current.value = "";
    }
  };

  const words = phrase.trim().split(/\s+/).filter(Boolean);
  const wordsOk = words.length === 12 || words.length === 24;
  const pwOk = passphraseOk(pw) && pw === pw2;
  const valid = wordsOk && pwOk &&
    (intent === "handoff" || ((!needsOverwrite || overwriteAck) && (!needsSoleDevice || soleDeviceAck)));

  const onPhraseChange = (v: string) => {
    setPhrase(v.toLowerCase());
    if (needsOverwrite || needsSoleDevice) {
      setNeedsOverwrite(false); setOverwriteAck(false);
      setNeedsSoleDevice(false); setSoleDeviceAck(false);
      setErr(undefined);
    }
  };

  const restore = async () => {
    setBusy(true);
    setErr(undefined);
    try {
      if (intent === "handoff") {
        const r = await wallet.importmnemonic(words.join(" "), pw, false, false, { prepareHandoff: true });
        setPhrase("");
        setPw("");
        setPw2("");
        setHandoffPrep(r);
        setPhase("handoff_ready");
        return;
      }
      await wallet.importmnemonic(words.join(" "), pw, needsOverwrite && overwriteAck, needsSoleDevice && soleDeviceAck);
      setPhrase("");
      setPw("");
      setPw2("");
      setPhase("scanning");
      try {
        setScan(await wallet.rescan(true));
      } catch (e) {
        setScanErr((e as Error).message);
      }
      setPhase("done");
    } catch (e) {
      const msg = (e as Error).message;
      const wantOverwrite = /IMPORT_OVERWRITE_NOT_ARMED/.test(msg);
      const wantSole = /SECOND_DEVICE_UNCONFIRMED/.test(msg);
      if (wantOverwrite) { setNeedsOverwrite(true); setOverwriteAck(false); }
      if (wantSole) { setNeedsSoleDevice(true); setSoleDeviceAck(false); }
      setErr(wantOverwrite || wantSole ? undefined : msg);
    } finally {
      setBusy(false);
    }
  };

  const brand = (
    <div className="unlock-brand">
      <span className="mark">Spe<b>cie</b></span>
    </div>
  );

  if (phase === "handoff_ready" && handoffPrep) {
    return (
      <div className="center"><div className="card stagger">
        {brand}
        <div className="lock-badge"><IconLock /></div>
        <h1 className="unlock-title">Ready to move from your old device</h1>
        <p className="unlock-sub">
          This device stays locked until you confirm the move on your old computer. On your old wallet, open{" "}
          <b>Settings → Move wallet</b> and paste these two codes:
        </p>
        <div style={{ marginTop: 14, textAlign: "left" }}>
          <Stat k="Network · account" v={`${handoffPrep.network ?? "—"} · ${handoffPrep.account ?? 0}`} />
          <div className="k" style={{ marginTop: 10 }}>New device ID</div>
          <div className="hash" style={{ margin: "4px 0 8px", wordBreak: "break-all" }}>{handoffPrep.destination_id}</div>
          {handoffPrep.destination_id && <Copy text={handoffPrep.destination_id} />}
          <div className="k" style={{ marginTop: 12 }}>Pairing code</div>
          <div className="hash" style={{ margin: "4px 0 8px", wordBreak: "break-all" }}>{handoffPrep.receiver_request}</div>
          {handoffPrep.receiver_request && <Copy text={handoffPrep.receiver_request} />}
        </div>
        <button className="btn primary btn-full" style={{ marginTop: 20 }} onClick={onCancel}>
          Done — go to unlock screen
        </button>
      </div></div>
    );
  }

  if (phase === "scanning") {
    return (
      <div className="center"><div className="card stagger">
        {brand}
        <div className="lock-badge"><IconLock /></div>
        <h1 className="unlock-title">Finding your coins…</h1>
        <p className="unlock-sub">
          Re-deriving your addresses and scanning the chain on both branches. This can take a moment on
          a long chain.
        </p>
        <div style={{ display: "flex", justifyContent: "center", marginTop: 18 }}><Spinner /></div>
      </div></div>
    );
  }

  if (phase === "done") {
    const found = (scan?.spendable_coins ?? 0) > 0;
    return (
      <div className="center"><div className="card stagger">
        {brand}
        <div className="lock-badge"><IconLock /></div>
        <h1 className="unlock-title">{scanErr ? "Recovery scan pending" : "Wallet restored"}</h1>
        {scanErr ? (
          <p className="unlock-sub">
            Your phrase was imported. The scan stopped ({scanErr}). Retry from <b>Settings → Backup → Refresh balance</b>.
          </p>
        ) : found ? (
          <>
            <p className="unlock-sub">
              Recovered <b>{scan!.spendable_coins}</b> coin{scan!.spendable_coins === 1 ? "" : "s"} —
              balance <b>{scan!.balance}</b>.
            </p>
            {scan!.immature_units > 0 && (
              <p className="unlock-sub" style={{ marginTop: 6 }}>
                (plus maturing coinbase still settling.)
              </p>
            )}
            <div className="notice" style={{ marginTop: 14, textAlign: "left", fontSize: 13, lineHeight: 1.5 }}>
              <b>Restored-wallet safety.</b> Existing coins stay in a short cool-down before their first spend so
              this device doesn't clash with any unconfirmed payment from your old device.
              {scan!.quarantined_coins ? (
                <> {scan!.quarantined_coins} coin{scan!.quarantined_coins === 1 ? "" : "s"} with a pending
                payment {scan!.quarantined_coins === 1 ? "is" : "are"} held until it confirms or expires.</>
              ) : null}
            </div>
          </>
        ) : (
          <p className="unlock-sub">
            No coins found for this phrase yet. If you expected funds, make sure the node is fully
            synced, then run <b>Settings → Backup → Refresh balance</b> again.
          </p>
        )}

        <div className="panel" style={{ marginTop: 16, textAlign: "left", padding: "14px 16px" }}>
          <div style={{ fontWeight: 600, fontSize: 13.5, marginBottom: 4 }}>
            Import backup file <span className="k" style={{ fontWeight: 400 }}>(optional)</span>
          </div>
          <p className="k" style={{ margin: "0 0 10px", lineHeight: 1.5 }}>
            If you saved a backup file (<span className="mono">vault-*.bin</span>) in a cloud folder, select it
            now to restore your signing history and check for conflicts.
          </p>
          <input
            ref={fileInputRef}
            type="file"
            accept=".bin,.txt"
            style={{ display: "none" }}
            onChange={(e) => {
              const f = e.target.files?.[0];
              if (f) void importBackupFile(f);
            }}
          />
          <button
            type="button"
            className="btn ghost"
            disabled={vaultBusy}
            onClick={() => fileInputRef.current?.click()}
          >
            {vaultBusy ? <><Spinner /> Importing…</> : "Choose backup file…"}
          </button>
          {vaultImp && vaultImp.conflicts.length === 0 && (
            <div className="pos" style={{ marginTop: 8, fontSize: 13 }}>
              ✓ Backup imported ({vaultImp.added} added · {vaultImp.bindings} total records)
            </div>
          )}
          {vaultImp && vaultImp.conflicts.length > 0 && (
            <div className="notice danger" style={{ marginTop: 10, fontSize: 13 }}>
              <b className="neg">⚠ Key conflict detected</b> — {vaultImp.conflicts.length} key
              {vaultImp.conflicts.length === 1 ? "" : "s"} signed conflicting payments. Affected coins have been
              frozen for safety.
            </div>
          )}
          <ErrText msg={vaultErr} />
        </div>

        <button className="btn primary btn-full" style={{ marginTop: 18 }} onClick={onDone}>
          Open wallet
        </button>
      </div></div>
    );
  }

  return (
    <div className="center">
      <div className="card stagger">
        {brand}

        <div className="lock-badge"><IconLock /></div>
        <h1 className="unlock-title">
          {intent === "handoff" ? "Move from another device" : "Restore wallet"}
        </h1>
        <div className="seg-tabs" style={{ justifyContent: "center", marginBottom: 14 }}>
          <button
            type="button"
            className={`seg-tab${intent === "restore" ? " active" : ""}`}
            aria-pressed={intent === "restore"}
            onClick={() => { setIntent("restore"); setErr(undefined); }}
          >
            Restore lost device
          </button>
          <button
            type="button"
            className={`seg-tab${intent === "handoff" ? " active" : ""}`}
            aria-pressed={intent === "handoff"}
            onClick={() => { setIntent("handoff"); setNeedsOverwrite(false); setNeedsSoleDevice(false); setErr(undefined); }}
          >
            Move from another device
          </button>
        </div>
        <p className="unlock-sub">
          {intent === "handoff"
            ? "Use this if you still have your old device and want to switch safely to this one. This device stays locked until you confirm the move on your old device."
            : "Use this if your old device is lost or wiped. Enter your 12- or 24-word recovery phrase and set a passphrase to lock this device."}
        </p>

        <textarea
          value={phrase}
          onChange={(e) => onPhraseChange(e.target.value)}
          placeholder="recovery phrase — 12 or 24 words, space-separated"
          spellCheck={false}
          rows={3}
          className="input-lg"
          style={{ resize: "none", fontFamily: "inherit" }}
          autoFocus
        />
        <div className="row" style={{ justifyContent: "space-between", margin: "6px 2px 0" }}>
          <span className="k">{words.length} word{words.length === 1 ? "" : "s"}</span>
          {phrase.trim() && !wordsOk && <span className="warn">⚠ must be 12 or 24 words</span>}
        </div>

        <input type="password" value={pw} onChange={(e) => setPw(e.target.value)}
          placeholder="New passphrase" className="input-lg" style={{ marginTop: 12 }} />
        <input type="password" value={pw2} onChange={(e) => setPw2(e.target.value)}
          onKeyDown={(e) => { if (e.key === "Enter" && valid && !busy) restore(); }}
          placeholder="Confirm passphrase" className="input-lg" style={{ marginTop: 10 }} />
        {passphraseHint(pw) && <span className="warn">⚠ {passphraseHint(pw)}</span>}
        {pw2 && pw !== pw2 && <span className="warn">⚠ passphrases don't match</span>}

        {needsOverwrite && (
          <div className="notice" style={{ marginTop: 14, textAlign: "left", fontSize: 13, lineHeight: 1.45, borderColor: "var(--neg)" }}>
            <b style={{ color: "var(--neg)" }}>A different wallet already exists here.</b> Restoring this phrase
            will <b>permanently replace</b> it — any funds in the existing wallet that you haven't backed up will
            be <b>lost for good</b>. If you meant to keep the existing wallet, tap Back; if a word looks wrong,
            fix the phrase above.
            <label className="optin" style={{ marginTop: 10 }}>
              <input type="checkbox" checked={overwriteAck} onChange={(e) => setOverwriteAck(e.target.checked)} />
              <span>I understand this permanently replaces the existing wallet.</span>
            </label>
          </div>
        )}

        {needsSoleDevice && intent === "restore" && (
          <div className="notice warning" style={{ marginTop: 14, textAlign: "left", fontSize: 13, lineHeight: 1.45 }}>
            <b>Is this your only device with this phrase?</b> Specie only allows one active device per wallet.
            If this phrase is still active on another computer, do <b>not</b> continue here — switch to{" "}
            <b>Move from another device</b> above so you don't risk losing funds.
            <label className="optin" style={{ marginTop: 10 }}>
              <input type="checkbox" checked={soleDeviceAck} onChange={(e) => setSoleDeviceAck(e.target.checked)} />
              <span>This is the only device with this recovery phrase.</span>
            </label>
          </div>
        )}

        <button className="btn primary btn-full" style={{ marginTop: 16 }} onClick={restore} disabled={busy || !valid}>
          {busy ? <><Spinner /> {intent === "handoff" ? "Preparing…" : "Restoring…"}</>
                : intent === "handoff" ? "Generate pairing codes"
                : needsOverwrite ? "Replace wallet & restore"
                : needsSoleDevice ? "Confirm & restore"
                : "Restore wallet"}
        </button>
        <ErrText msg={err} />

        <div className="unlock-foot" style={{ justifyContent: "center" }}>
          <button className="linkbtn" onClick={onCancel}>Back</button>
        </div>
      </div>
    </div>
  );
}
