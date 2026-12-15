import { useEffect, useState } from "react";
import { passphraseHint, passphraseOk } from "../app/passphrase";
import { useAsync } from "../app/useAsync";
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
  const [step, setStep] = useState<"seed" | "keygen">("seed");
  return (
    <div className="center">
      <div className="card stagger">
        <div className="unlock-brand">
          <span className="mark">
            Spe<b>cie</b>
          </span>
        </div>
        {step === "seed" ? <Seed onNext={() => setStep("keygen")} /> : <Keygen onDone={onDone} />}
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
  const [step, setStep] = useState<"choose" | "create" | "resumepw" | "show" | "verify" | "vaultsetup" | "learn">(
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
        <p className="unlock-sub">Create a new post-quantum wallet, or restore one from its recovery phrase.</p>
        <button className="btn primary btn-full" style={{ marginTop: 20 }} onClick={() => setStep("create")}>
          Create a new wallet
        </button>
        <button className="btn ghost btn-full" style={{ marginTop: 12 }} onClick={() => setRestoring(true)}>
          Restore from backup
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

  if (step === "vaultsetup") return <VaultSetup brand={brand} onNext={() => setStep("learn")} />;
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
          setPhrase(undefined); setStep("vaultsetup");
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

function VaultSetup({ brand, onNext }: { brand: JSX.Element; onNext: () => void }) {
  const loc = useAsync(() => wallet.vaultlocation(), []);
  const [busy, setBusy] = useState(false);
  const [err, setErr] = useState<string>();
  const [ack, setAck] = useState(false);
  const d = loc.data;
  const onCloud = !!d?.candidates.some((c) => c.current);
  const pick = async (dir: string) => {
    setBusy(true);
    setErr(undefined);
    try {
      await wallet.vaultsetlocation(dir);
      await loc.reload();
    } catch (e) {
      setErr((e as Error).message);
    } finally {
      setBusy(false);
    }
  };
  return (
    <div className="center"><div className="card stagger">
      {brand}
      <h1 className="unlock-title">Set up your vault</h1>
      <p className="unlock-sub">
        Your recovery phrase restores your money. The vault restores your wallet's <i>memory</i> — which keys
        already signed. You want both. Put it in a backed-up place so a lost device doesn't force a slow restore.
      </p>
      <div className="k" style={{ marginTop: 16 }}>Vault saves to</div>
      <div className="hash" style={{ margin: "6px 0 14px" }}>{d?.dir ?? "…"}</div>
      {d?.candidates.map((c) => (
        <button
          key={c.dir}
          className={"btn " + (c.current ? "primary" : "ghost") + " btn-full"}
          style={{ marginTop: 8 }}
          disabled={busy}
          onClick={() => pick(c.dir)}
        >
          {c.current ? "✓ " : ""}
          {c.label}
        </button>
      ))}
      {d && d.candidates.length === 0 && (
        <div className="muted" style={{ marginTop: 8 }}>No cloud folders detected — the vault stays on this device.</div>
      )}
      <ErrText msg={err ?? loc.err} />
      {!onCloud && (
        <label className="row" style={{ gap: 10, alignItems: "flex-start", marginTop: 18 }}>
          <input type="checkbox" checked={ack} onChange={(e) => setAck(e.target.checked)} style={{ marginTop: 3 }} />
          <span className="unlock-sub" style={{ margin: 0, textAlign: "left" }}>
            I understand restores without the vault are slow and risky.
          </span>
        </label>
      )}
      <button className="btn primary btn-full" style={{ marginTop: 18 }} onClick={onNext} disabled={!onCloud && !ack}>
        Continue
      </button>
    </div></div>
  );
}

function LearnCard({ brand, onDone }: { brand: JSX.Element; onDone: () => void }) {
  return (
    <div className="center"><div className="card stagger">
      {brand}
      <h1 className="unlock-title">How Specie is different</h1>
      <ul className="learn-list">
        <li><b>Signing is the point of no return.</b> Everything before the confirm step is freely editable; after it there is no undo and no fee bump. A payment that is not mined within its two-week window expires and the coins return to you — that is the only way back.</li>
        <li><b>Change takes ~an hour to unlock.</b> After a payment, your change must confirm on-chain before it can be spent again. Your balance shows <i>Available now</i> separately from what's still <i>unlocking</i>.</li>
        <li><b>The vault file is your wallet's memory.</b> Your recovery phrase restores your money; the vault restores which keys already signed. Keep both — a restore without the vault is slow and risky.</li>
      </ul>
      <button className="btn primary btn-full" style={{ marginTop: 20 }} onClick={onDone}>Open wallet</button>
    </div></div>
  );
}

function Seed({ onNext }: { onNext: () => void }) {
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
        A post-quantum XMSS address — a tree of one-time signatures. Your address is reusable (65,536
        payments), and the wallet tracks which leaf it has signed so a key is never reused.
      </p>
      <button className="btn primary btn-full" style={{ marginTop: 22 }} onClick={onDone}>
        Open wallet
      </button>
    </>
  );
}
