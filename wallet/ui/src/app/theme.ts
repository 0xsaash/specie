// Color-scheme preference store (system / light / dark).
// Updates <meta name="color-scheme"> so CSS light-dark() and native form controls follow it
// without JavaScript-only class hacks, and stays synced across tabs via the storage event.

import { useEffect, useState } from "react";

export type ThemeChoice = "system" | "light" | "dark";

const KEY = "specie_color_scheme";

function readStored(): ThemeChoice {
  try {
    const v = localStorage.getItem(KEY);
    if (v === "light" || v === "dark") return v;
  } catch {}
  return "system";
}

export function applyTheme(choice: ThemeChoice) {
  if (typeof document === "undefined") return;
  let meta = document.querySelector<HTMLMetaElement>('meta[name="color-scheme"]');
  if (!meta) {
    meta = document.createElement("meta");
    meta.name = "color-scheme";
    document.head.appendChild(meta);
  }
  meta.content = choice === "system" ? "light dark" : choice;
}

export function setThemeChoice(choice: ThemeChoice) {
  try {
    if (choice === "system") localStorage.removeItem(KEY);
    else localStorage.setItem(KEY, choice);
  } catch {}
  applyTheme(choice);
}

export function useTheme(): [ThemeChoice, (c: ThemeChoice) => void] {
  const [choice, setChoice] = useState<ThemeChoice>(readStored);
  useEffect(() => {
    applyTheme(choice);
  }, [choice]);
  useEffect(() => {
    const onStorage = (e: StorageEvent) => {
      if (e.key === KEY) setChoice(readStored());
    };
    window.addEventListener("storage", onStorage);
    return () => window.removeEventListener("storage", onStorage);
  }, []);
  const update = (next: ThemeChoice) => {
    setThemeChoice(next);
    setChoice(next);
  };
  return [choice, update];
}
