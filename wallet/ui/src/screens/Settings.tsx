// Settings screen: organized into four calm tabs — Backup, Move wallet, Appearance, and Advanced —
// replacing a single long wall of technical controls while preserving every safety feature.

import { useRef, useState } from "react";
import { coins, networkLabel, ticker } from "../app/format";
import type { View } from "../app/nav";
import { useTheme, type ThemeChoice } from "../app/theme";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";
import { HandoffPanel } from "../components/HandoffPanel";
import { Copy, ErrText, Panel, Spinner, Stat } from "../components/ui";
import type { RescanResult, VaultExport, VaultImport, WatchOnlyExport } from "../rpc/types";

type SettingsTab = "backup" | "move" | "appearance" | "advanced";

function hexToBytes(hex: string): Uint8Array {
  const clean = hex.trim();
  const out = new Uint8Array(Math.floor(clean.length / 2));
  for (let i = 0; i < out.length; i++) out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
  return out;
}

function downloadBinary(filename: string, bytes: Uint8Array) {
  const blob = new Blob([bytes.buffer as ArrayBuffer], { type: "application/octet-stream" });
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url;
  a.download = filename;
  a.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

function tierLabel(tier?: number, synced?: boolean): string {
  if (synced) return "Backup verified";
  if (tier === 2) return "Restored without backup (cool-down active)";
  if (tier === 1) return "Backup verified";
  return "Active wallet";
}

export function Settings({ onNav, network }: { onNav?: (v: View) => void; network?: string }) {
  const [tab, setTab] = useState<SettingsTab>("backup");
  const [theme, setTheme] = useTheme();
  const info = useAsync(() => wallet.getinfo(), []);
  const d = info.data;
  const unit = ticker(network ?? d?.network);

  const [scan, setScan] = useState<RescanResult>();
  const [scanBusy, setScanBusy] = useState(false);
  const [scanErr, setScanErr] = useState<string>();
  const rescan = async () => {
    setScanBusy(true);
    setScanErr(undefined);
    try {
      setScan(await wallet.rescan(d?.recovery_scan_pending));
      info.reload();
    } catch (e) {
      setScanErr((e as Error).message);
    } finally {
      setScanBusy(false);
    }
  };

  const [backup, setBackup] = useState<WatchOnlyExport>();
  const [busy, setBusy] = useState(false);
  const [bkErr, setBkErr] = useState<string>();
  const exportBackup = async () => {
    setBusy(true);
    setBkErr(undefined);
    try {
      setBackup(await wallet.exportwatchonly());
    } catch (e) {
      setBkErr((e as Error).message);
    } finally {
      setBusy(false);
    }
  };

  const vstat = useAsync(() => wallet.vaultstatus(), []);
  const [vexp, setVexp] = useState<VaultExport>();
  const [vExpBusy, setVExpBusy] = useState(false);
  const [vExpErr, setVExpErr] = useState<string>();
  const exportVault = async () => {
    setVExpBusy(true);
    setVExpErr(undefined);
    try {
      const r = await wallet.vaultexport();
      downloadBinary("specie-backup.bin", hexToBytes(r.blob_hex));
      setVexp(r);
    } catch (e) {
      setVExpErr((e as Error).message);
    } finally {
      setVExpBusy(false);
    }
  };

  const vloc = useAsync(() => wallet.vaultlocation(), []);
  const [customDir, setCustomDir] = useState("");
  const [locationPassphrase, setLocationPassphrase] = useState("");
  const [locBusy, setLocBusy] = useState(false);
  const [locErr, setLocErr] = useState<string>();
  const setLocation = async (dir: string, passphrase?: string) => {
    if (!dir.trim()) return;
    setLocBusy(true);
    setLocErr(undefined);
    try {
      await wallet.vaultsetlocation(dir.trim(), passphrase);
      setCustomDir("");
      vloc.reload();
      vstat.reload();
    } catch (e) {
      setLocErr((e as Error).message);
    } finally {
      setLocationPassphrase("");
      setLocBusy(false);
    }
  };

  const [vimp, setVimp] = useState<VaultImport>();
  const [vImpBusy, setVImpBusy] = useState(false);
  const [vImpErr, setVImpErr] = useState<string>();
  const vaultFileRef = useRef<HTMLInputElement>(null);
  const importVaultFile = async (file: File) => {
    setVImpBusy(true);
    setVImpErr(undefined);
    setVimp(undefined);
    try {
      const bytes = new Uint8Array(await file.arrayBuffer());
      const text = new TextDecoder("utf-8", { fatal: false }).decode(bytes).trim();
      const hex = text.length >= 2 && text.length % 2 === 0 && /^[0-9a-fA-F]+$/.test(text)
        ? text
        : Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
      const r = await wallet.vaultimport(hex);
      setVimp(r);
      vstat.reload();
      info.reload();
    } catch (e) {
      setVImpErr((e as Error).message);
    } finally {
      if (vaultFileRef.current) vaultFileRef.current.value = "";
      setVImpBusy(false);
    }
  };

  const [revealPw, setRevealPw] = useState("");
  const [phrase, setPhrase] = useState<string>();
  const [revealBusy, setRevealBusy] = useState(false);
  const [revealErr, setRevealErr] = useState<string>();
  const reveal = async () => {
    setRevealBusy(true);
    setRevealErr(undefined);
    try {
      const r = await wallet.exportmnemonic(revealPw);
      setPhrase(r.mnemonic);
    } catch (e) {
      setRevealErr((e as Error).message);
    } finally {
      setRevealPw("");
      setRevealBusy(false);
    }
  };

  return (
    <div className="stagger">
      <div className="seg-tabs" role="tablist">
        {([
          ["backup", "Backup"],
          ["move", "Move wallet"],
          ["appearance", "Appearance"],
          ["advanced", "Advanced"],
        ] as [SettingsTab, string][]).map(([id, label]) => (
          <button
            key={id}
            role="tab"
            aria-selected={tab === id}
            className={`seg-tab${tab === id ? " active" : ""}`}
            onClick={() => setTab(id)}
          >
            {label}
          </button>
        ))}
      </div>

      {tab === "backup" && (
        <>
          <Panel title="Automatic backup">
            <p className="k" style={{ marginBottom: 14, lineHeight: 1.55 }}>
              Specie automatically saves an encrypted record of your signing history after every payment.
              Save it in a cloud-synced folder so a copy survives device loss — the file cannot be used to
              spend your funds.
            </p>
            <Stat
              k="Auto-save"
              v={vstat.data?.autosaved
                ? <span className="pos">Active · saved before broadcast</span>
                : <span className="neg">Off (session-only)</span>}
            />
            <Stat k="Status" v={tierLabel(d?.restore_tier, d?.vault_synced)} />
            <Stat k="Recorded signatures" v={vstat.data ? String(vstat.data.bindings) : "—"} />
            <ErrText msg={vstat.err} />

            <div className="k" style={{ marginTop: 14 }}>Backup folder</div>
            <div className="hash" style={{ margin: "4px 0 12px" }}>{vloc.data?.path ?? "—"}</div>

            {vloc.data && vloc.data.candidates.length > 0 && (
              <div className="row" style={{ justifyContent: "flex-start", gap: 8, flexWrap: "wrap", marginBottom: 12 }}>
                {vloc.data.candidates.map((c) => (
                  <button
                    key={c.dir}
                    className={c.current ? "btn primary" : "btn ghost"}
                    onClick={() => setLocation(c.dir)}
                    disabled={locBusy || c.current}
                    title={c.dir}
                  >
                    {c.current ? "✓ " : ""}{c.label}
                  </button>
                ))}
              </div>
            )}

            <details className="raw">
              <summary>Choose a custom folder or export / import a backup file</summary>
              <div style={{ marginTop: 12 }}>
                <div className="row" style={{ gap: 8, flexWrap: "wrap" }}>
                  <input
                    value={customDir}
                    onChange={(e) => setCustomDir(e.target.value)}
                    onKeyDown={(e) => { if (e.key === "Enter" && customDir.trim() && !locBusy) setLocation(customDir, locationPassphrase); }}
                    placeholder="Custom folder path"
                    spellCheck={false}
                    style={{ flex: 2, minWidth: 180 }}
                  />
                  <input
                    type="password"
                    aria-label="Wallet passphrase for custom backup folder"
                    placeholder="Wallet passphrase"
                    autoComplete="current-password"
                    value={locationPassphrase}
                    onChange={(e) => setLocationPassphrase(e.target.value)}
                    style={{ flex: 1, minWidth: 150 }}
                  />
                  <button className="btn ghost" onClick={() => setLocation(customDir, locationPassphrase)} disabled={locBusy || !customDir.trim()}>
                    {locBusy ? <><Spinner /> Saving…</> : "Use folder"}
                  </button>
                </div>
                <ErrText msg={locErr} />

                <hr className="rule" />

                <div className="row" style={{ justifyContent: "flex-start", gap: 10, flexWrap: "wrap" }}>
                  <button className="btn ghost" onClick={exportVault} disabled={vExpBusy}>
                    {vExpBusy ? <><Spinner /> Saving…</> : "Download backup file"}
                  </button>
                  {vexp && !vExpBusy && (
                    <span className="pos">
                      ✓ Downloaded specie-backup.bin ({vexp.bindings} record{vexp.bindings === 1 ? "" : "s"})
                    </span>
                  )}
                </div>
                <ErrText msg={vExpErr} />

                <div className="k" style={{ marginTop: 16 }}>Import a backup file</div>
                <p className="k" style={{ marginTop: 4, marginBottom: 10 }}>
                  Select a saved backup file (<span className="mono">.bin</span>) to merge past signing records
                  and check for conflicts.
                </p>
                <input
                  ref={vaultFileRef}
                  type="file"
                  accept=".bin"
                  style={{ display: "none" }}
                  onChange={(e) => {
                    const f = e.target.files?.[0];
                    if (f) void importVaultFile(f);
                  }}
                />
                <div className="row" style={{ justifyContent: "flex-start", gap: 10 }}>
                  <button
                    type="button"
                    className="btn ghost"
                    onClick={() => vaultFileRef.current?.click()}
                    disabled={vImpBusy}
                  >
                    {vImpBusy ? <><Spinner /> Importing…</> : "Choose backup file…"}
                  </button>
                  {vimp && !vImpBusy && vimp.conflicts.length === 0 && (
                    <span className={vimp.tier1_enabled === false ? "k" : "pos"}>
                      +{vimp.added} added · {vimp.bindings} total
                    </span>
                  )}
                </div>
                {vimp && vimp.tier1_enabled === false && vimp.note && (
                  <div className="notice warning" style={{ marginTop: 10 }}>
                    <b>Passive backup merged.</b> {vimp.note}
                  </div>
                )}
                {vimp && vimp.conflicts.length > 0 && (
                  <div className="notice danger" style={{ marginTop: 12 }}>
                    <b className="neg">⚠ Key conflict detected</b> — {vimp.conflicts.length} key
                    {vimp.conflicts.length === 1 ? "" : "s"} signed conflicting transactions. Signing is frozen on
                    the affected path; move funds to a fresh wallet using the CLI recovery console.
                  </div>
                )}
                <ErrText msg={vImpErr} />
              </div>
            </details>
          </Panel>

          <Panel title="Recovery phrase">
            <p className="k" style={{ marginBottom: 14, lineHeight: 1.55 }}>
              Your 12 or 24 words are the master secret that can restore funds after device loss. Never share
              them or paste them into prompts or cloud notes.
            </p>
            {!phrase ? (
              <div className="row" style={{ gap: 10 }}>
                <input
                  type="password"
                  value={revealPw}
                  onChange={(e) => setRevealPw(e.target.value)}
                  onKeyDown={(e) => { if (e.key === "Enter" && revealPw && !revealBusy) reveal(); }}
                  placeholder="Enter wallet passphrase"
                  style={{ flex: 1 }}
                />
                <button className="btn primary" onClick={reveal} disabled={revealBusy || !revealPw}>
                  {revealBusy ? "Revealing…" : "Reveal phrase"}
                </button>
              </div>
            ) : (
              <>
                <div className="words">
                  {phrase.split(/\s+/).map((w, i) => (
                    <div className="word" key={i}>
                      <b>{String(i + 1).padStart(2, "0")}</b>
                      {w}
                    </div>
                  ))}
                </div>
                <div className="row" style={{ justifyContent: "flex-start", gap: 10, marginTop: 12 }}>
                  <Copy text={phrase} secret />
                  <button className="btn ghost" onClick={() => setPhrase(undefined)}>Hide</button>
                </div>
              </>
            )}
            <ErrText msg={revealErr} />
          </Panel>

          <Panel title="Refresh balance">
            <p className="k" style={{ marginBottom: 14 }}>
              {d?.recovery_scan_pending
                ? "Your restored wallet has not finished checking for past payments yet. Run a check now to update your balance."
                : "Missing a payment or seeing the wrong balance? Check the network again to update your balance and history."}
            </p>
            <div className="row" style={{ justifyContent: "flex-start", gap: 12 }}>
              <button className="btn ghost" onClick={rescan} disabled={scanBusy || !d}>
                {scanBusy
                  ? <><Spinner /> Checking…</>
                  : d?.recovery_scan_pending
                    ? "Finish recovery check"
                    : "Refresh balance"}
              </button>
              {scan && !scanBusy && (
                <span className="k">
                  Updated · {coins(Number(scan.balance) || 0)} {unit}
                  {scan.immature_units > 0 ? " (+pending)" : ""}
                </span>
              )}
            </div>
            <ErrText msg={scanErr} />
          </Panel>
        </>
      )}

      {tab === "move" && <HandoffPanel />}

      {tab === "appearance" && (
        <Panel title="Theme">
          <p className="k" style={{ marginBottom: 14 }}>
            Follow your system appearance automatically, or choose Light or Dark mode.
          </p>
          <div className="seg-tabs" role="radiogroup" aria-label="Color scheme">
            {([
              ["system", "System"],
              ["light", "Light"],
              ["dark", "Dark"],
            ] as [ThemeChoice, string][]).map(([id, label]) => (
              <button
                key={id}
                role="radio"
                aria-checked={theme === id}
                className={`seg-tab${theme === id ? " active" : ""}`}
                onClick={() => setTheme(id)}
              >
                {label}
              </button>
            ))}
          </div>
        </Panel>
      )}

      {tab === "advanced" && (
        <>
          {onNav && (
            <Panel title="Coin management">
              <p className="k" style={{ marginBottom: 14 }}>
                Inspect individual unspent coins (coin control) or combine fragmented coins into one.
              </p>
              <div className="row" style={{ justifyContent: "flex-start", gap: 10 }}>
                <button className="btn ghost" onClick={() => onNav("utxos")}>Manage coins</button>
                <button className="btn ghost" onClick={() => onNav("consolidate")}>Combine coins</button>
              </div>
            </Panel>
          )}

          <Panel title="Node & wallet details">
            <Stat k="Network" v={networkLabel(d?.network)} />
            <Stat k="Node endpoint" v={<span className="mono">{d?.node_endpoint ?? "—"}</span>} />
            <Stat k="Block height" v={d ? d.tip.toLocaleString() : "—"} />
            <Stat k="Data source" v={<span className={wallet.backendIsReal ? "pos" : "k"}>{wallet.backendLabel}</span>} />
            <ErrText msg={info.err} />
          </Panel>

          <Panel title="Watch-only export">
            <p className="k" style={{ marginBottom: 14 }}>
              Export your public addresses as a watch-only manifest so another device can monitor balances
              without holding spending keys.
            </p>
            {!backup ? (
              <button className="btn ghost" onClick={exportBackup} disabled={busy}>
                {busy ? "Exporting…" : "Export watch-only manifest"}
              </button>
            ) : (
              <>
                <Stat k="Network" v={networkLabel(backup.network)} />
                <Stat k="Addresses" v={backup.roots.length} />
                <div className="hash" style={{ margin: "8px 0 10px" }}>{backup.manifest_hex}</div>
                <div className="row" style={{ justifyContent: "flex-start", gap: 8 }}>
                  <Copy text={backup.manifest_hex} />
                  <button className="btn ghost" onClick={() => setBackup(undefined)}>Done</button>
                </div>
              </>
            )}
            <ErrText msg={bkErr} />
          </Panel>
        </>
      )}
    </div>
  );
}
