import { useState } from "react";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";
import { HandoffPanel } from "../components/HandoffPanel";
import { RecoverySweepPanel } from "../components/RecoverySweepPanel";
import { Copy, ErrText, Panel, Spinner, Stat } from "../components/ui";
import type { RescanResult, VaultExport, VaultImport, WatchOnlyExport } from "../rpc/types";

// Settings screen: node and backend info, recovery rescan, binding vault, planned handoff,
// disaster recovery preview, watch-only backup, and recovery phrase.
// The binding vault records which one-time keys have signed; passive backup export/import
// preserves exact replay and detects conflicts without granting signing authority to a second
// device. The recovery phrase is revealed only after re-entering the passphrase.
/** Label for how a restore ran: vault-assisted (Tier-1) or vault-less (Tier-2). */
function tierLabel(tier?: number, synced?: boolean): string {
  if (synced) return "Tier-1 · vault-assisted";
  if (tier === 2) return "Tier-2 · vault-less (blanket cool-down)";
  if (tier === 1) return "Tier-1 · vault-assisted";
  return "not restored";
}

export function Settings() {
  const info = useAsync(() => wallet.getinfo(), []);
  const d = info.data;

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
      setVexp(await wallet.vaultexport());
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

  const [importHex, setImportHex] = useState("");
  const [vimp, setVimp] = useState<VaultImport>();
  const [vImpBusy, setVImpBusy] = useState(false);
  const [vImpErr, setVImpErr] = useState<string>();
  const importVault = async () => {
    setVImpBusy(true);
    setVImpErr(undefined);
    setVimp(undefined);
    try {
      const r = await wallet.vaultimport(importHex.trim());
      setVimp(r);
      setImportHex("");
      vstat.reload();
      info.reload();
    } catch (e) {
      setVImpErr((e as Error).message);
    } finally {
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
      <Panel title="Node & network">
        <Stat k="Network" v={d?.network ?? "—"} />
        <Stat k="Node endpoint" v={d?.node_endpoint ?? "—"} />
        <Stat k="Tip height" v={d ? d.tip.toLocaleString() : "—"} />
        <ErrText msg={info.err} />
      </Panel>

      <Panel title="Backend">
        <Stat k="Signature scheme" v="XMSS-root (one-time leaf)" />
        <Stat k="Data source" v={<span className={wallet.backendIsReal ? "pos" : "neg"}>{wallet.backendLabel}</span>} />
        {!wallet.backendIsReal && (
          <div className="notice" style={{ marginTop: 12 }}>
            Running on the in-process fixture walletd (browser demo). The real transport (Tauri →
            specie-walletd over cookie-auth JSON-RPC) is wired: launch the desktop shell with
            <span className="mono"> VITE_WALLETD_COOKIE</span> (and optionally
            <span className="mono"> VITE_WALLETD_ENDPOINT</span>) pointing at the local daemon. The screens
            are identical on either transport.
          </div>
        )}
      </Panel>

      <Panel title="Recovery scan">
        <p className="notice" style={{ marginBottom: 14 }}>
          Re-derive your addresses and scan the chain on both branches to rediscover coins — run this
          after restoring from a recovery phrase, or if a balance looks wrong. Safe to run any time.
        </p>
        <div className="row" style={{ gap: 10, alignItems: "center" }}>
          <button className="btn primary" onClick={rescan} disabled={scanBusy || !d}>
            {scanBusy ? <><Spinner /> Scanning…</> : "Rescan wallet"}
          </button>
          {scan && !scanBusy && (
            <span className="k">
              {scan.spendable_coins} coin{scan.spendable_coins === 1 ? "" : "s"} · balance {scan.balance}
              {scan.immature_units > 0 ? " (+maturing)" : ""}
            </span>
          )}
        </div>
        <ErrText msg={scanErr} />
      </Panel>

      <Panel title="Binding vault">
        <p className="notice" style={{ marginBottom: 14 }}>
          An <b>encrypted passive backup of your one-time-key bindings</b> — the record of which key signed which
          transaction. It <b>auto-saves after every payment</b>, preserving exact-replay records and conflict
          detection while carrying <b>no spendable secret</b>. Specie allows only <b>one active signer per recovery
          phrase</b>; importing a passive backup never authorizes a second device to sign.
        </p>
        <Stat k="Bound keys" v={vstat.data ? String(vstat.data.bindings) : "—"} />
        <Stat k="Vault key" v={vstat.data?.vault_key_ready ? `ready · ${vstat.data.vault_key_fp}…` : "unavailable"} />
        <Stat
          k="Auto-save"
          v={vstat.data?.autosaved
            ? <span className="pos">on · saved before broadcast</span>
            : <span className="neg">off (session-only)</span>}
        />
        <Stat k="Restore tier" v={tierLabel(d?.restore_tier, d?.vault_synced)} />
        <ErrText msg={vstat.err} />

        <div className="k" style={{ marginTop: 18 }}>Backup location</div>
        <div className="hash" style={{ margin: "6px 0 10px", wordBreak: "break-all" }}>
          {vloc.data?.path ?? "—"}
        </div>
        <p className="notice" style={{ marginBottom: 10 }}>
          Save the encrypted backup into a folder your <b>iCloud, Google Drive, or Dropbox</b> already syncs so an
          off-machine copy survives device loss. It is encrypted under your recovery phrase, so the storage provider
          never sees a spendable secret.
        </p>
        {vloc.data && vloc.data.candidates.length > 0 && (
          <div className="row" style={{ gap: 8, flexWrap: "wrap", marginBottom: 10 }}>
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
        <div className="row" style={{ gap: 10 }}>
          <input
            value={customDir}
            onChange={(e) => setCustomDir(e.target.value)}
            onKeyDown={(e) => { if (e.key === "Enter" && customDir.trim() && !locBusy) setLocation(customDir, locationPassphrase); }}
            placeholder="…or a custom folder path"
            spellCheck={false}
            style={{ flex: 1 }}
          />
          <input type="password" aria-label="Wallet passphrase for custom backup folder"
            placeholder="Wallet passphrase" autoComplete="current-password" value={locationPassphrase}
            onChange={(e) => setLocationPassphrase(e.target.value)} />
          <button className="btn" onClick={() => setLocation(customDir, locationPassphrase)} disabled={locBusy || !customDir.trim()}>
            {locBusy ? <><Spinner /> Saving…</> : "Use folder"}
          </button>
        </div>
        <ErrText msg={locErr} />

        <p className="notice" style={{ marginTop: 16, marginBottom: 10 }}>
          Or export an encrypted backup copy to archive offline or import for exact replay on the same wallet
          (same recovery phrase only; does not transfer signing authority).
        </p>
        <div className="row" style={{ gap: 10 }}>
          <button className="btn primary" onClick={exportVault} disabled={vExpBusy}>
            {vExpBusy ? <><Spinner /> Sealing…</> : "Export a copy"}
          </button>
          {vexp && !vExpBusy && (
            <span className="k">{vexp.bindings} binding{vexp.bindings === 1 ? "" : "s"} · {vexp.blob_bytes} bytes</span>
          )}
        </div>
        {vexp && (
          <>
            <div className="k" style={{ marginTop: 10 }}>Sealed vault blob (encrypted — store it safely)</div>
            <div className="hash" style={{ margin: "8px 0", wordBreak: "break-all" }}>{vexp.blob_hex}</div>
            <div className="row" style={{ gap: 10 }}>
              <Copy text={vexp.blob_hex} />
              <button className="btn ghost" onClick={() => setVexp(undefined)}>Done</button>
            </div>
          </>
        )}
        <ErrText msg={vExpErr} />

        <div className="k" style={{ marginTop: 20 }}>Import a passive backup</div>
        <p className="notice" style={{ marginTop: 6, marginBottom: 8 }}>
          Merges historical bindings for exact replay and freezes any conflicting key paths. Passive import never
          grants signing authority to a second device — use <b>Move wallet (Planned handoff)</b> below to move the
          active signer.
        </p>
        <textarea
          value={importHex}
          onChange={(e) => setImportHex(e.target.value)}
          placeholder="paste the sealed vault blob hex"
          spellCheck={false}
          style={{ width: "100%", marginTop: 8, minHeight: 64, fontFamily: "var(--mono, monospace)", wordBreak: "break-all" }}
        />
        <div className="row" style={{ gap: 10, marginTop: 8, alignItems: "center" }}>
          <button className="btn" onClick={importVault} disabled={vImpBusy || !importHex.trim()}>
            {vImpBusy ? <><Spinner /> Merging…</> : "Import & merge"}
          </button>
          {vimp && !vImpBusy && vimp.conflicts.length === 0 && (
            <span className={vimp.tier1_enabled === false ? "faint" : "pos"}>
              +{vimp.added} adopted · {vimp.bindings} bound · Tier-{vimp.restore_tier}
            </span>
          )}
        </div>
        {vimp && vimp.tier1_enabled === false && vimp.note && (
          <div className="notice" style={{ marginTop: 10, borderColor: "var(--warn, #c08a2b)" }}>
            <b>Passive backup merged.</b> {vimp.note} Bindings were adopted for exact replay and conflict detection;
            passive import does not arm a second signer or clear pre-restore cool-down.
          </div>
        )}
        {vimp && vimp.conflicts.length > 0 && (
          <div className="notice" style={{ marginTop: 12, borderColor: "var(--neg, #c0392b)" }}>
            <b className="neg">⚠ DOUBLE-SIGN ALARM</b> — {vimp.conflicts.length} key
            {vimp.conflicts.length === 1 ? "" : "s"} signed two different transactions across installations. The
            affected path is frozen; stop ordinary signing and evacuate funds using disaster recovery.
            {vimp.conflicts.map((c, i) => (
              <div key={i} className="hash" style={{ marginTop: 6 }}>path {c.change}/{c.index}</div>
            ))}
          </div>
        )}
        <ErrText msg={vImpErr} />
      </Panel>

      <HandoffPanel />

      <RecoverySweepPanel />

      <Panel title="Backup">
        <p className="notice" style={{ marginBottom: 14 }}>
          Export the <b>public</b> keychain — account, active address index, and owner roots — as a
          checksummed manifest. No secret is included: this is watch-only / restore metadata. Your
          recovery phrase (shown once at setup) is the only secret and is never exported here.
        </p>
        {!backup ? (
          <button className="btn primary" onClick={exportBackup} disabled={busy}>
            {busy ? "Exporting…" : "Export watch-only backup"}
          </button>
        ) : (
          <>
            <Stat k="Network" v={backup.network} />
            <Stat k="Account" v={backup.account} />
            <Stat k="Active index" v={backup.active_index} />
            <Stat k="Owner roots" v={backup.roots.length} />
            <div className="k" style={{ marginTop: 14 }}>Manifest (checksummed, no secret)</div>
            <div className="hash" style={{ margin: "8px 0", wordBreak: "break-all" }}>{backup.manifest_hex}</div>
            <div className="row" style={{ gap: 10 }}>
              <Copy text={backup.manifest_hex} />
              <button className="btn ghost" onClick={() => setBackup(undefined)}>Done</button>
            </div>
          </>
        )}
        <ErrText msg={bkErr} />
      </Panel>

      <Panel title="Recovery phrase">
        <p className="notice" style={{ marginBottom: 14 }}>
          Your <b>secret</b> backup — the 12/24-word phrase restores the wallet on any device. Anyone
          who sees it can spend your funds. Re-enter your passphrase to reveal it, then store it offline.
        </p>
        {!phrase ? (
          <div className="row" style={{ gap: 10 }}>
            <input
              type="password"
              value={revealPw}
              onChange={(e) => setRevealPw(e.target.value)}
              onKeyDown={(e) => { if (e.key === "Enter" && revealPw && !revealBusy) reveal(); }}
              placeholder="Passphrase"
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
            <div className="row" style={{ gap: 10, marginTop: 12 }}>
              <Copy text={phrase} secret />
              <button className="btn ghost" onClick={() => setPhrase(undefined)}>Hide</button>
            </div>
          </>
        )}
        <ErrText msg={revealErr} />
      </Panel>
    </div>
  );
}
