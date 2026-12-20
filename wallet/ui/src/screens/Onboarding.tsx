import { useEffect, useState } from "react";
import { passphraseHint, passphraseOk } from "../app/passphrase";
import { wallet } from "../app/wallet";
import type { MnemonicResult } from "../rpc/types";
import { IconKey } from "../components/icons";
import { DevBadge, ErrText, Spinner } from "../components/ui";
import { Restore } from "./Restore";

// First-run screens: create a new wallet, restore from a recovery phrase, or resume setup.
// The real flow drives the daemon's wallet creation and mnemonic import, shows the recovery phrase,
// asks the user to confirm selected words, then sets up the vault.
// A development flow with a demo phrase and instant key generation runs when no real daemon backs it.
/** Onboarding entry; real mode is used when the daemon reports that no wallet exists yet. */
export function Onboarding({ onDone, real = false, resume = false }: { onDone: () => void; real?: boolean; resume?: boolean }) {
  return real ? <RealOnboarding onDone={onDone} resume={resume} /> : <DevOnboarding onDone={onDone} />;
}

function DevOnboarding({ onDone }: { onDone: () => void }) {
  const [step, setStep] = useState<"seed" | "keygen" | "restore">("seed");
  if (step === "restore") return <Restore onDone={onDone} onCancel={() => setStep("seed")} />;
  return (
    <div className="center">
      <div className="card stagger">
        <div className="unlock-brand">
          <span className="mark">
            Spe<b>cie</b>
          </span>
        </div>
        {step === "seed"
          ? <Seed onNext={() => setStep("keygen")} onRestore={() => setStep("restore")} />
          : <Keygen onDone={onDone} />}
        {!wallet.backendIsReal && (
          <div className="unlock-foot" style={{ justifyContent: "center" }}>
            <DevBadge label={wallet.backendLabel} />
          </div>
        )}
      </div>
    </div>
  );
}

function pickChallenge(wordCount: number, n: number): number[] {
  const chosen = new Set<number>();
  while (chosen.size < Math.min(n, wordCount)) {
    chosen.add(Math.floor(Math.random() * wordCount));
  }
  return [...chosen].sort((a, b) => a - b);
}

function RealOnboarding({ onDone, resume }: { onDone: () => void; resume: boolean }) {
  const [step, setStep] = useState<"choose" | "create" | "resumepw" | "show" | "verify" | "learn">(
    resume ? "resumepw" : "choose");
  const [resumeErr, setResumeErr] = useState<string>();
  const [resumePw, setResumePw] = useState("");
  const [confirmErr, setConfirmErr] = useState<string>();
  const [restoring, setRestoring] = useState(false);
  const [pw, setPw] = useState("");
  const [pw2, setPw2] = useState("");
  const [len, setLen] = useState<12 | 24>(24);
  const [busy, setBusy] = useState(false);
  const [err, setErr] = useState<string>();
  const [phrase, setPhrase] = useState<string>();
  const [challenge, setChallenge] = useState<number[]>([]);
  const [answers, setAnswers] = useState<Record<number, string>>({});

  if (restoring) return <Restore onDone={onDone} onCancel={() => setRestoring(false)} />;

  const pwOk = passphraseOk(pw) && pw === pw2;
  const create = async () => {
    setBusy(true);
    setErr(undefined);
    try {
      const r = await wallet.createwallet(pw, len);
      setPhrase(r.mnemonic);
      setPw("");
      setPw2("");
      setStep("show");
    } catch (e) {
      setErr((e as Error).message);
    } finally {
      setBusy(false);
    }
  };

  const brand = (
    <div className="unlock-brand">
      <span className="mark">Spe<b>cie</b></span>
    </div>
  );

  if (step === "choose") {
    return (
      <div className="center"><div className="card stagger">
        {brand}
        <div className="medallion"><IconKey /></div>
        <h1 className="unlock-title">Welcome</h1>
        <p className="unlock-sub">Create a new Specie wallet, or restore one from its recovery phrase.</p>
        <button className="btn primary btn-full" style={{ marginTop: 20 }} onClick={() => setStep("create")}>
          Create a new wallet
        </button>
        <button className="btn ghost btn-full" style={{ marginTop: 12 }} onClick={() => setRestoring(true)}>
          Restore wallet
        </button>
      </div></div>
    );
  }

  if (step === "create") {
    return (
      <div className="center"><div className="card stagger">
        {brand}
        <h1 className="unlock-title">Set a passphrase</h1>
        <p className="unlock-sub">It encrypts your wallet on this device. You'll need it to unlock and to back up.</p>
        <input type="password" value={pw} onChange={(e) => setPw(e.target.value)}
          placeholder="Passphrase (min 8 chars)" className="input-lg" autoFocus />
        <input type="password" value={pw2} onChange={(e) => setPw2(e.target.value)}
          onKeyDown={(e) => { if (e.key === "Enter" && pwOk && !busy) create(); }}
          placeholder="Confirm passphrase" className="input-lg" style={{ marginTop: 10 }} />
        {pw2 && pw !== pw2 && <span className="warn">⚠ passphrases don't match</span>}
        {passphraseHint(pw) && <span className="warn">⚠ {passphraseHint(pw)}</span>}
        <label className="row" style={{ gap: 10, alignItems: "center", margin: "14px 0 4px" }}>
          <span className="k">Recovery phrase length</span>
          <span style={{ flex: 1 }} />
          <button className={"btn " + (len === 12 ? "primary" : "ghost")} onClick={() => setLen(12)} style={{ padding: "4px 12px" }}>12</button>
          <button className={"btn " + (len === 24 ? "primary" : "ghost")} onClick={() => setLen(24)} style={{ padding: "4px 12px" }}>24</button>
        </label>
        <button className="btn primary btn-full" style={{ marginTop: 14 }} onClick={create} disabled={busy || !pwOk}>
          {busy ? <><Spinner /> Creating…</> : "Create wallet"}
        </button>
        <ErrText msg={err} />
        <div className="unlock-foot" style={{ justifyContent: "center" }}>
          <button className="linkbtn" onClick={() => setStep("choose")}>Back</button>
        </div>
      </div></div>
    );
  }

  if (step === "resumepw") {
    const reopen = async () => {
      setBusy(true); setResumeErr(undefined);
      try { const r = await wallet.exportmnemonic(resumePw); setPhrase(r.mnemonic); setResumePw(""); setStep("show"); }
      catch (e) { setResumeErr((e as Error).message); }
      finally { setBusy(false); }
    };
    return (
      <div className="center"><div className="card stagger">
        {brand}
        <h1 className="unlock-title">Finish your backup</h1>
        <p className="unlock-sub">This wallet's recovery phrase was never confirmed. Enter your passphrase to show it again and complete the backup.</p>
        <input type="password" value={resumePw} onChange={(e) => setResumePw(e.target.value)}
          placeholder="Passphrase" className="input-lg" autoFocus
          onKeyDown={(e) => { if (e.key === "Enter" && resumePw && !busy) void reopen(); }} />
        {resumeErr && <ErrText msg={`Could not re-open your recovery phrase: ${resumeErr}`} />}
        <button className="btn primary btn-full" style={{ marginTop: 14 }} onClick={reopen} disabled={busy || !resumePw}>
          {busy ? <><Spinner /> Opening…</> : "Show my recovery phrase"}
        </button>
      </div></div>
    );
  }

  const words = (phrase ?? "").split(/\s+/);

  if (step === "show") {
    const toVerify = () => {
      setChallenge(pickChallenge(words.length, 3));
      setAnswers({});
      setStep("verify");
    };
    return (
      <div className="center"><div className="card stagger">
        {brand}
        <h1 className="unlock-title">Your recovery phrase</h1>
        <p className="unlock-sub">
          Write these {words.length} words down and store them offline. They are shown once.
          <br />
          <b>Anyone with this phrase can spend everything</b>, from any device, ignoring every protection in
          this app. Treat it as the money itself.
        </p>
        <div className="words">
          {words.map((w, i) => (
            <div className="word" key={i}><b>{String(i + 1).padStart(2, "0")}</b>{w}</div>
          ))}
        </div>
        <button className="btn primary btn-full" style={{ marginTop: 20 }} onClick={toVerify}>
          I've written it down — continue
        </button>
      </div></div>
    );
  }

  if (step === "learn") return <LearnCard brand={brand} onDone={onDone} />;

  const norm = (s: string) => s.trim().toLowerCase();
  const allMatch = challenge.length > 0 && challenge.every((pos) => norm(answers[pos] ?? "") === words[pos]);
  return (
    <div className="center"><div className="card stagger">
      {brand}
      <h1 className="unlock-title">Confirm your backup</h1>
      <p className="unlock-sub">
        Enter the words at these positions to confirm you wrote your phrase down. There's no way to
        recover funds without it.
      </p>
      <div style={{ marginTop: 8 }}>
        {challenge.map((pos) => (
          <label className="row" key={pos} style={{ gap: 10, alignItems: "center", marginTop: 10 }}>
            <span className="k" style={{ minWidth: 64 }}>Word #{pos + 1}</span>
            <input
              value={answers[pos] ?? ""}
              onChange={(e) => setAnswers((a) => ({ ...a, [pos]: e.target.value }))}
              placeholder={`word ${pos + 1}`}
              spellCheck={false}
              autoCapitalize="off"
              autoCorrect="off"
              className="input-lg"
              style={{ flex: 1, marginTop: 0 }}
              autoFocus={pos === challenge[0]}
            />
          </label>
        ))}
      </div>
      {challenge.some((pos) => (answers[pos] ?? "") !== "") && !allMatch && (
        <span className="warn">⚠ that doesn't match your phrase — check the numbered positions</span>
      )}
      <button
        className="btn primary btn-full"
        style={{ marginTop: 18 }}
        onClick={async () => {
          setConfirmErr(undefined);
          try { await wallet.markbackupdone(); }
          catch (e) { setConfirmErr((e as Error).message); return; }
          setPhrase(undefined); setStep("learn");
        }}
        disabled={!allMatch}
      >
        Confirm & continue
      </button>
      {confirmErr && <ErrText msg={`Could not record the backup: ${confirmErr}`} />}
      <div className="unlock-foot" style={{ justifyContent: "center" }}>
        <button className="linkbtn" onClick={() => setStep("show")}>Show my phrase again</button>
      </div>
    </div></div>
  );
}

function LearnCard({ brand, onDone }: { brand: JSX.Element; onDone: () => void }) {
  return (
    <div className="center"><div className="card stagger">
      {brand}
      <h1 className="unlock-title">How Specie is different</h1>
      <ul className="learn-list">
        <li><b>Signing is the point of no return.</b> Once you confirm a payment, it cannot be cancelled or sped up. If it is not mined within two weeks, it expires and the coins return to you.</li>
        <li><b>Change unlocks after confirmation.</b> After sending, your remaining change needs confirmations before it can be spent again. Your balance shows <i>Available</i> separately from <i>Pending</i>.</li>
        <li><b>One active device per wallet.</b> Keep your recovery phrase offline, and use <b>Settings → Move wallet</b> whenever you switch to a new computer.</li>
      </ul>
      <button className="btn primary btn-full" style={{ marginTop: 20 }} onClick={onDone}>Open wallet</button>
    </div></div>
  );
}

function Seed({ onNext, onRestore }: { onNext: () => void; onRestore: () => void }) {
  const [m, setM] = useState<MnemonicResult>();
  const [err, setErr] = useState<string>();
  useEffect(() => {
    wallet.generatemnemonic().then(setM).catch((e) => setErr(e.message));
  }, []);
  const words = m?.mnemonic.split(/\s+/) ?? [];

  return (
    <>
      <div className="medallion">
        <IconKey />
      </div>
      <div className="step-label">Step 1 of 2</div>
      <h1 className="unlock-title">Recovery phrase</h1>
      <p className="unlock-sub">{m?.note ?? "Generating your recovery phrase…"}</p>

      <div className="words">
        {words.map((w, i) => (
          <div className="word" key={i}>
            <b>{String(i + 1).padStart(2, "0")}</b>
            {w}
          </div>
        ))}
      </div>
      <ErrText msg={err} />
      <button className="btn primary btn-full" style={{ marginTop: 22 }} disabled={!m} onClick={onNext}>
        I've written it down
      </button>
      <button className="btn ghost btn-full" style={{ marginTop: 10 }} onClick={onRestore}>
        Restore from recovery phrase
      </button>
    </>
  );
}

function Keygen({ onDone }: { onDone: () => void }) {
  return (
    <>
      <div className="medallion">
        <IconKey />
      </div>
      <div className="step-label">Step 2 of 2</div>
      <h1 className="unlock-title">Your wallet is ready</h1>
      <p className="unlock-sub">
        Your receiving address is ready to use, and your wallet automatically keeps track of your signing history.
      </p>
      <button className="btn primary btn-full" style={{ marginTop: 22 }} onClick={onDone}>
        Open wallet
      </button>
    </>
  );
}
