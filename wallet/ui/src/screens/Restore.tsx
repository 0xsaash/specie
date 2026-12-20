import { useState } from "react";
import { passphraseHint, passphraseOk } from "../app/passphrase";
import { wallet } from "../app/wallet";
import type { ImportMnemonicResult, RescanResult } from "../rpc/types";
import { IconLock } from "../components/icons";
import { Copy, ErrText, Spinner, Stat } from "../components/ui";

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
        <h1 className="unlock-title">Handoff receiver prepared</h1>
        <p className="unlock-sub">
          This installation is locked until the active source retires. On your active wallet, open{" "}
          <b>Settings → Move wallet (Planned handoff)</b> and paste the destination ID and receiver request below.
        </p>
        <div style={{ marginTop: 14, textAlign: "left" }}>
          <Stat k="Network · account" v={`${handoffPrep.network ?? "—"} · ${handoffPrep.account ?? 0}`} />
          <div className="k" style={{ marginTop: 10 }}>Destination ID</div>
          <div className="hash" style={{ margin: "4px 0 8px", wordBreak: "break-all" }}>{handoffPrep.destination_id}</div>
          {handoffPrep.destination_id && <Copy text={handoffPrep.destination_id} />}
          <div className="k" style={{ marginTop: 12 }}>Receiver request (hex)</div>
          <div className="hash" style={{ margin: "4px 0 8px", wordBreak: "break-all" }}>{handoffPrep.receiver_request}</div>
          {handoffPrep.receiver_request && <Copy text={handoffPrep.receiver_request} />}
        </div>
        <button className="btn primary btn-full" style={{ marginTop: 20 }} onClick={onCancel}>
          Back to unlock (activate after source retires)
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
            Your phrase was imported. The scan stopped ({scanErr}). Retry from <b>Settings → Recovery scan</b>.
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
            <div className="notice" style={{ marginTop: 14, textAlign: "left", fontSize: 13, lineHeight: 1.45 }}>
              <b>Recovered-wallet safety.</b> A seed-only restore cannot tell whether an earlier copy signed an
              unpublished transaction, so pre-restore coins stay under a <b>cool-down</b> before their first spend —
              they'll show as <span className="mono">settling</span> on the Coins screen.
              {scan!.quarantined_coins ? (
                <> {scan!.quarantined_coins} coin{scan!.quarantined_coins === 1 ? "" : "s"} with a spend
                already broadcast to the network {scan!.quarantined_coins === 1 ? "is" : "are"} held until
                that spend confirms or expires.</>
              ) : null}{" "}
              You can import a passive backup vault in Settings for exact-replay records and conflict detection
              (passive import never authorizes a second signer).
            </div>
          </>
        ) : (
          <p className="unlock-sub">
            No coins found for this phrase yet. If you expected funds, make sure the node is fully
            synced, then run <b>Settings → Recovery scan</b> again.
          </p>
        )}
        <button className="btn primary btn-full" style={{ marginTop: 20 }} onClick={onDone}>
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
        <h1 className="unlock-title">{intent === "handoff" ? "Prepare handoff receiver" : "Restore from backup"}</h1>
        <div className="row" style={{ gap: 8, justifyContent: "center", marginBottom: 12 }}>
          <button
            type="button"
            className={intent === "restore" ? "btn primary" : "btn ghost"}
            onClick={() => { setIntent("restore"); setErr(undefined); }}
          >
            Standard restore
          </button>
          <button
            type="button"
            className={intent === "handoff" ? "btn primary" : "btn ghost"}
            onClick={() => { setIntent("handoff"); setNeedsOverwrite(false); setNeedsSoleDevice(false); setErr(undefined); }}
          >
            Prepare handoff receiver
          </button>
        </div>
        <p className="unlock-sub">
          {intent === "handoff"
            ? "Seal the recovery phrase on this new device in a locked receiver state, then finish moving signing authority from your active wallet."
            : "Enter your 12- or 24-word recovery phrase and set a new passphrase."}
        </p>
        <p className="k faint" style={{ marginTop: 6 }}>
          The passphrase you set here protects this device only. A phrase that was created in another wallet with an
          extra BIP39 passphrase will not restore here — this wallet always derives without one.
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
          <div className="notice" style={{ marginTop: 14, textAlign: "left", fontSize: 13, lineHeight: 1.45, borderColor: "var(--gold)" }}>
            <b style={{ color: "var(--gold)" }}>Is this your only device with this phrase?</b> This device will
            claim the whole signing key. If the <b>same phrase is still active on another device</b>, do <b>not</b>{" "}
            continue here — two signers would reuse one-time keys and lose your funds. Switch to{" "}
            <b>Prepare handoff receiver</b> above to move signing authority safely, or confirm only if no other
            device holds this phrase.
            <label className="optin" style={{ marginTop: 10 }}>
              <input type="checkbox" checked={soleDeviceAck} onChange={(e) => setSoleDeviceAck(e.target.checked)} />
              <span>This is the only device with this recovery phrase.</span>
            </label>
          </div>
        )}

        <button className="btn primary btn-full" style={{ marginTop: 16 }} onClick={restore} disabled={busy || !valid}>
          {busy ? <><Spinner /> {intent === "handoff" ? "Preparing…" : "Restoring…"}</>
                : intent === "handoff" ? "Prepare handoff receiver"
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
