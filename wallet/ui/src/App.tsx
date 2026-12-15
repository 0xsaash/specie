// Root component of the wallet UI: decides which top-level screen to show.
// Gates on the daemon's reported state: onboarding (fresh or resumed backup), Unlock, or the main
// Shell with its navigation views. It polls getinfo, latches onboarding until its completion
// callback, and pings the daemon on real user input so idle auto-lock tracks presence.

import { useEffect, useRef, useState } from "react";
import { ACTIVITY_PING_MS, INFO_POLL_MS } from "./app/consts";
import { NAV, TITLES, type View } from "./app/nav";
import { useAsync } from "./app/useAsync";
import { wallet } from "./app/wallet";
import { Sidebar } from "./components/Sidebar";
import { VaultChip } from "./components/VaultChip";
import { Balance } from "./screens/Balance";
import { Bridge } from "./screens/Bridge";
import { Consolidation } from "./screens/Consolidation";
import { History } from "./screens/History";
import { Onboarding } from "./screens/Onboarding";
import { Receive } from "./screens/Receive";
import { Send } from "./screens/Send";
import { Settings } from "./screens/Settings";
import { Unlock } from "./screens/Unlock";
import { Utxos } from "./screens/Utxos";

const ONBOARD_KEY = "specie_dev_onboarded";

function viewFromHash(): View {
  const h = (typeof location !== "undefined" ? location.hash.slice(1) : "") as View;
  return NAV.some((n) => n.id === h) ? h : "balance";
}

function Shell({ onLocked }: { onLocked: () => void }) {
  const [view, setViewState] = useState<View>(viewFromHash);
  const setView = (v: View) => {
    setViewState(v);
    if (typeof location !== "undefined") location.hash = v;
  };
  const info = useAsync(() => wallet.getinfo(), [], INFO_POLL_MS);
  const network = info.data?.network ?? "regtest";
  const lockable = wallet.backendIsReal && !!info.data?.lockable;

  const lock = async () => {
    try {
      await wallet.walletlock();
    } catch (e) {
      console.error("[ui] walletlock failed — the daemon may still be unlocked:", e);
    }
    onLocked();
  };

  return (
    <div className="app">
      <Sidebar view={view} setView={setView} network={network} lockable={lockable} onLock={lock} />
      <div className="main">
        <div className="topbar">
          <VaultChip onOpen={() => setView("settings")} />
        </div>
        <div className="content">
          {view !== "balance" && <h1 className="screen-title">{TITLES[view]}</h1>}
          {view === "balance" && <Balance onNav={setView} />}
          {view === "send" && <Send onNav={setView} />}
          {view === "bridge" && <Bridge onNav={setView} />}
          {view === "receive" && <Receive />}
          {view === "history" && <History />}
          {view === "utxos" && <Utxos onNav={setView} />}
          {view === "consolidate" && <Consolidation />}
          {view === "settings" && <Settings />}
        </div>
      </div>
    </div>
  );
}

export default function App() {
  const info = useAsync(() => wallet.getinfo(), [], INFO_POLL_MS);
  const [onboarded, setOnboarded] = useState(() => localStorage.getItem(ONBOARD_KEY) === "1");
  const [latched, setLatched] = useState<"fresh" | "resume" | null>(null);
  const real = wallet.backendIsReal;
  const d = info.data;
  const lockedNow = real && !!d?.locked && !d?.needs_setup;
  const derived: "fresh" | "resume" | null = !real || !d ? null : d.needs_setup ? "fresh" : d.backup_pending ? "resume" : null;
  // Onboarding stays latched across polls; only a LOCKED daemon overrides it, which unmounts the
  // recovery phrase from memory.
  const mode = lockedNow ? null : (latched ?? derived);
  useEffect(() => { if (latched !== mode) setLatched(mode); }, [mode, latched]);
  // Release the latch only after getinfo is re-read; releasing first would re-derive resume from a
  // stale backup_pending and flash the resume prompt.
  const finishOnboarding = () => { void info.reload().then(() => setLatched(null)); };
  const unlockedNow = real && !!d && !d.locked && !d.needs_setup;
  const lastPing = useRef(0);
  useEffect(() => {
    if (!unlockedNow) return;
    const onInput = () => {
      const now = Date.now();
      if (now - lastPing.current < ACTIVITY_PING_MS) return;
      lastPing.current = now;
      void wallet.noteactivity().catch(() => { });
    };
    window.addEventListener("pointerdown", onInput);
    window.addEventListener("keydown", onInput);
    return () => { window.removeEventListener("pointerdown", onInput); window.removeEventListener("keydown", onInput); };
  }, [unlockedNow]);

  if (info.loading && !info.data) {
    return <div className="center"><div className="card"><div className="notice">Connecting to walletd…</div></div></div>;
  }
  if (mode) return <Onboarding real resume={mode === "resume"} onDone={finishOnboarding} />;
  if (lockedNow) return <Unlock onUnlocked={() => info.reload()} />;
  if (!wallet.backendIsReal && !onboarded) {
    return (
      <Onboarding
        onDone={() => {
          localStorage.setItem(ONBOARD_KEY, "1");
          setOnboarded(true);
        }}
      />
    );
  }
  return <Shell onLocked={() => info.reload()} />;
}
