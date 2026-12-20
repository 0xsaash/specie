// Small shared UI building blocks for the wallet: panel, field, QR code, stat row, copy button,
// error text, spinner and signing overlay.

import { QRCodeSVG } from "qrcode.react";
import { useEffect, useRef, useState, type ReactNode } from "react";

export function Panel({ title, children }: { title?: string; children: ReactNode }) {
  return (
    <div className="panel">
      {title && <div className="panel-h">{title}</div>}
      {children}
    </div>
  );
}

export function Field({ label, children }: { label: string; children: ReactNode }) {
  return (
    <label className="field">
      <span className="lbl">{label}</span>
      {children}
    </label>
  );
}

export function DevBadge({ label }: { label: string }) {
  return (
    <span className="devbadge" title="All data is fabricated by the in-process fixture walletd">
      <span className="dot" /> {label}
    </span>
  );
}

export function Qr({ value, size = 176 }: { value: string; size?: number }) {
  return (
    <div className="qr">
      <QRCodeSVG value={value} size={size} bgColor="#ffffff" fgColor="#111827" level="M" />
    </div>
  );
}

export function Stat({ k, v }: { k: string; v: ReactNode }) {
  return (
    <div className="row" style={{ padding: "8px 0" }}>
      <span className="k">{k}</span>
      <span className="v">{v}</span>
    </div>
  );
}

/** Copy-to-clipboard button; with `secret` the clipboard is wiped after clearAfterMs. */
export function Copy({ text, secret = false, clearAfterMs = 45_000 }: { text: string; secret?: boolean; clearAfterMs?: number }) {
  const [copied, setCopied] = useState(false);
  const timer = useRef<number | undefined>(undefined);
  const active = useRef(0);
  const secretCopied = useRef(false);
  const clearSecret = () => {
    if (secretCopied.current) {
      secretCopied.current = false;
      navigator.clipboard?.writeText("").catch(() => {});
    }
  };
  useEffect(() => {
    const hide = () => {
      active.current++;
      if (timer.current !== undefined) window.clearTimeout(timer.current);
      clearSecret();
    };
    const onVisibility = () => {
      if (document.hidden) {
        hide();
        setCopied(false);
      }
    };
    document.addEventListener("visibilitychange", onVisibility);
    return () => {
      document.removeEventListener("visibilitychange", onVisibility);
      hide();
    };
  }, [text, secret]);
  async function onCopy() {
    const generation = active.current;
    try {
      if (!navigator.clipboard) return;
      await navigator.clipboard.writeText(text);
    } catch {
      return;
    }
    secretCopied.current = secret;
    if (generation !== active.current) {
      clearSecret();
      return;
    }
    setCopied(true);
    if (timer.current !== undefined) window.clearTimeout(timer.current);
    timer.current = window.setTimeout(() => {
      setCopied(false);
      clearSecret();
    }, secret ? clearAfterMs : 1500);
  }
  return (
    <button className="btn ghost" style={{ padding: "7px 13px", fontSize: 13 }} onClick={onCopy}>
      {copied ? (secret ? "Copied — auto-clears" : "Copied ✓") : "Copy"}
    </button>
  );
}

export function ErrText({ msg }: { msg?: string }) {
  if (!msg) return null;
  return <div className="err" role="alert">⚠ {msg}</div>;
}

/** Spinning ring that inherits the surrounding text color. */
export function Spinner({ size = 16 }: { size?: number }) {
  return <span className="spinner" style={{ width: size, height: size }} role="status" aria-label="working" />;
}

/** Centered busy block with spinner and label for a heavy step such as signing a transaction. */
export function Signing({ label, sub }: { label: string; sub?: string }) {
  return (
    <div className="signing">
      <Spinner size={32} />
      <div className="signing-label">{label}</div>
      {sub && <div className="signing-sub">{sub}</div>}
    </div>
  );
}
