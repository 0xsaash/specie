# The recovery-phrase clipboard auto-clear runs outside a user gesture and swallows its failure, and the revealed phrase stays on screen with no timeout

**Severity**: Low
**Impact**: After the operator presses "Copy" on the revealed recovery phrase, the phrase can stay in the system clipboard indefinitely (open to every app in the session, clipboard-history tools and, on macOS, Universal Clipboard on the user's other devices) while the UI claims it "auto-clears". The phrase also stays rendered in Settings until the user presses Hide, navigates away or the daemon locks.
**Validation Status**: Plausible
**Location**: `wallet/ui/src/components/ui.tsx:50-100` (`Copy`); `wallet/ui/src/screens/Settings.tsx:116-129, 337-366`; `wallet/ui/src/components/Copy.test.tsx` (mocked clipboard only); `wallet/ui/src/App.tsx:72-125`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#secret-key-material-never-leaves-the-wallet-process-except-as-specified` (item "Mnemonic export is narrowly gated")
**Violates security property:** `security-properties.md#secret-key-material-never-leaves-the-wallet-process-except-as-specified/mnemonic-export-is-narrowly-gated` ("… is not retained in clipboard or UI state beyond that step")
**In scope of audit?** Yes. The property paragraph keeps the Tauri UI in scope "where it reaches … key or passphrase handling", and the sub-property names clipboard and UI retention. Severity is Low because the outcome depends on webview clipboard rules that cannot be exercised here (no webview runtime). It is a verification gap with a concrete failure mechanism.

## Description
`Copy` with `secret` writes the phrase with `navigator.clipboard.writeText(text)` from the click handler (a user gesture). It then tries to clear the clipboard by calling `navigator.clipboard.writeText("")` in three places:
- a `window.setTimeout` callback 45 s later (`ui.tsx:93-96`);
- a `visibilitychange` handler when `document.hidden` becomes true (`ui.tsx:66-72`);
- the effect cleanup on unmount (`ui.tsx:73-76`).

Each call ends in `.catch(() => {})`.

None of these calls runs inside a user activation. The async Clipboard API in WebKit (WKWebView on macOS, the platform the shell targets for remembered passphrases, and WebKitGTK on Linux) refuses `writeText` without transient user activation. Chromium (WebView2 on Windows) refuses it while the document is not focused, which is always the case in the `document.hidden` handler. When the write is refused, the promise rejects, the `catch` swallows it, and the clipboard keeps the phrase. The button has already said "Copied — auto-clears". If the app is quit or killed within the 45 s, no clearing code runs at all. The copy also carries no concealed/transient marker, so clipboard managers and OS clipboard history record it.

The unit tests (`Copy.test.tsx`) replace `navigator.clipboard` with a `vi.fn()` that always resolves, so they cannot detect this.

Separately, `Settings` keeps the revealed phrase in React state (`phrase`, `Settings.tsx:116-124`) and renders all words until the user clicks Hide, leaves Settings, or the daemon reports `locked` (which unmounts the shell, `App.tsx:80-84,118`). The idle lock is off by default (`--idle-lock` defaults to 0, `main.cpp:99,128`), and UI input pings `noteactivity`. On a default install, a phrase revealed and left on screen stays visible indefinitely. Onboarding, by contrast, clears its phrase after the backup check.

## Attack Scenario and Steps
1. The operator opens Settings → Recovery phrase, re-enters the passphrase, and presses Copy (for example to paste into a password manager).
2. The operator switches to another app, or waits. The visibility and timer clears are refused by the webview, and the failure is swallowed.
3. Any app running in the operator's session, a clipboard-history utility, or (macOS) a nearby device signed into the same Apple ID through Universal Clipboard can read the 12/24 words later.

**Attack Requirements and Assumptions:**
- Needs the operator to use the Copy button that the UI offers for the phrase.
- Needs a reader of the user's clipboard: another app in the same session, clipboard history, or a synced device. Another OS user normally cannot read the session clipboard. This is the main reason the severity is not higher.
- Depends on webview clipboard gating, which is well documented for Safari/WebKit and Chromium but not verified here against the pinned Tauri 2.13 / wry runtimes.

## Impact on Users
The recovery phrase, which grants full and permanent spending authority, can outlive the reveal step in the clipboard and on screen, while the UI tells the user it was cleared.

## Technical Details / Code Analysis
`wallet/ui/src/components/ui.tsx:50-100`:
```tsx
export function Copy({ text, secret = false, clearAfterMs = 45_000 }: ...) {
  ...
  const clearSecret = () => {
    if (secretCopied.current) {
      secretCopied.current = false;
      navigator.clipboard?.writeText("").catch(() => {});   // failure swallowed
    }
  };
  useEffect(() => {
    const hide = () => { ...; clearSecret(); };
    const onVisibility = () => { if (document.hidden) { hide(); setCopied(false); } };  // document not focused
    document.addEventListener("visibilitychange", onVisibility);
    return () => { document.removeEventListener("visibilitychange", onVisibility); hide(); };
  }, [text, secret]);
  async function onCopy() {
    ...
    await navigator.clipboard.writeText(text);                // inside the click gesture
    ...
    timer.current = window.setTimeout(() => {                 // 45 s later, no user activation
      setCopied(false);
      clearSecret();
    }, secret ? clearAfterMs : 1200);
  }
```
`wallet/ui/src/screens/Settings.tsx:337-366`: the phrase stays rendered while `phrase` is set. Only the Hide button (`setPhrase(undefined)`) or unmounting clears it.

## Reproduction
None here (no webview runtime). To confirm: build the Tauri shell on macOS. Reveal and Copy a test phrase, wait 45 s (or switch apps), then run `pbpaste` in Terminal. With the bug, the phrase is still there. Repeat on Windows (WebView2) by switching windows and checking `Get-Clipboard`. To rule it out: the clipboard is empty in both cases, or the clear call is shown to resolve (log the rejection instead of swallowing it).

## Recommendations
Clear the clipboard from the Rust side, where no gesture rule applies: add a Tauri command that writes the secret with a concealed/transient marker (`org.nspasteboard.ConcealedType` on macOS; `ExcludeClipboardContentFromMonitorProcessing` / `CanIncludeInClipboardHistory=0` on Windows) and clears it after the timeout, only if the clipboard still holds that value. Alternatively, drop the Copy button for the recovery phrase. Never report "auto-clears" unless the clear succeeded. Auto-hide the revealed phrase after a short timeout and on window blur, as Onboarding does after the backup check.

## Validation Information
