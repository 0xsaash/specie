# The remembered at-rest passphrase is one global keychain item, released to whichever walletd the shell is launched against and never cleared

**Severity**: Low
**Impact**: A passphrase remembered for one wallet (for example mainnet) is released after a Touch ID prompt to any other walletd endpoint the desktop shell is later pointed at, and it survives a passphrase replacement because nothing ever deletes it, so the at-rest passphrase is not scoped to the wallet it protects.
**Validation Status**: Plausible
**Location**: `wallet/ui/src-tauri/src/main.rs:13-14` (`KR_SERVICE`, `KR_USER`), `:23-38` (`kc_*`, `biometric_release` on macOS), `:79-101` (`biometric_remember`, `biometric_forget`, `biometric_unlock`), `:207-236` (`main`); `wallet/ui/src-tauri/src/keychain.rs:33-39` (`identity`); `wallet/ui/src/app/biometric.ts:14-26`; `wallet/ui/src/screens/Unlock.tsx:207-222`; `wallet/ui/src/screens/Restore.tsx` (sets a new passphrase and never touches the keychain item)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Secret key material never exists in cleartext at rest" / "OS-keychain passphrase storage is scoped" (A)
**Violates security property:** `security-properties.md#secret-key-material-never-exists-in-cleartext-at-rest/os-keychain-passphrase-storage-is-scoped`
**In scope of audit?** Yes. The property paragraph exempts the OS-keychain remembered passphrase only as the documented design stores it. The sub-property requires that storage to be "scoped to the wallet". Failure mode "An OS-keychain entry holding the passphrase is unscoped (shared across data directories, networks or installations)" names this pattern exactly.

## Description
The desktop shell stores the remembered at-rest passphrase in a keychain item whose identity is two compile-time constants:

```rust
// wallet/ui/src-tauri/src/main.rs:13-14
const KR_SERVICE: &str = "cash.specie.wallet";
const KR_USER: &str = "seed-passphrase";
```

`keychain::identity(service, account)` (`keychain.rs:33-39`) builds the query from these two strings only: `kSecClassGenericPassword`, `kSecAttrService`, `kSecAttrAccount`. Nothing about the wallet is part of the identity: not the data directory, network, account, seed fingerprint, installation ID or walletd endpoint. The shell can drive different wallets, because the endpoint and cookie come from the launch environment (`VITE_WALLETD_ENDPOINT`, `VITE_WALLETD_COOKIE`, `main.rs:208-209`), and walletd runs one data directory and network per process. All of those wallets share one remembered-passphrase slot.

The shell has three consequences:

1. **Cross-wallet release.** `biometric_unlock` (`main.rs:89-101`) reads the single item and sends it as `walletunlock {passphrase}` to whatever endpoint is in managed state. Nothing checks that the stored passphrase belongs to the wallet behind that endpoint. `biometric_has_secret` returns true for every wallet once any wallet has remembered a passphrase, so the Unlock screen offers Touch ID unlock (`Unlock.tsx:31-38`, `:224-237`).
2. **Overwrite.** `keychain::store` deletes the old item first and then adds the new one (`keychain.rs:42-43`). Remembering the passphrase of wallet B silently replaces wallet A's.
3. **No removal and no update.** `biometric_forget` exists in the shell (`main.rs:84-87`) and in `biometric.ts:24`, but no screen calls it (`grep -rn forget wallet/ui/src` finds only the wrapper). The Restore flow (`Restore.tsx`, `importmnemonic`) sets a new passphrase. Same-seed `importmnemonic` is the wallet's only way to replace a passphrase; walletd registers no `walletpassphrasechange`. Neither path touches the keychain. So after the user replaces a passphrase, the old one stays in the keychain indefinitely and is still offered by Touch ID unlock.

The UI remembers only after a successful `walletunlock` (`Unlock.tsx:211-216`), so the stored value is always a passphrase that was correct for *some* wallet at *some* time. It is not guaranteed to be correct for the wallet the shell is talking to now.

## Attack Scenario and Steps
Scenario A (cross-wallet release, combined with the in-scope loopback adversary):
1. The user runs a mainnet wallet on the default endpoint, ticks "remember" and unlocks, which stores the mainnet passphrase.
2. The user also launches the shell against a second wallet, for example a testnet or regtest walletd on another port set through `VITE_WALLETD_ENDPOINT`. That daemon is often not running, because it is a scratch wallet.
3. The Unlock screen offers Touch ID because `biometric_has_secret` is true. The user approves the OS prompt, which names only the shell. The **mainnet** passphrase is POSTed as `walletunlock` to the second endpoint.
4. If another local user holds that loopback port (the in-scope adversary; see `clients-send-operator-cookie-and-secrets-to-loopback-port-squatter.md`), it receives the mainnet at-rest passphrase. Even without a squatter, the passphrase goes to a different wallet's daemon. If the passphrases differ, that daemon counts a passphrase miss toward its cooldown.

Scenario B (stale passphrase after replacement):
1. The user suspects the at-rest passphrase was observed and restores the same phrase with a new passphrase (Restore screen, `importmnemonic`). That rewrites `seed.enc` under the new passphrase.
2. The keychain still holds the old passphrase. It is offered on every Touch ID unlock, sent to walletd, and fails with a wrong-passphrase error that counts toward the durable cooldown. The UI offers no way to remove it.
3. Any copy of the old `seed.enc` (a user backup of the data directory, a Time Machine snapshot) is still opened by the passphrase the keychain retains. That copy holds the mnemonic.

**Attack Requirements and Assumptions:**
- Scenario A needs a user who runs more than one wallet from the same OS account through the shell, plus either a squatter on the second wallet's port or a willingness to treat sending one wallet's passphrase to another wallet's daemon as a leak. The keychain read is still gated by Touch ID where the gate works (see `macos-keychain-presence-gate-unverified.md`). The user approves a prompt that does not say which wallet the passphrase belongs to.
- Scenario B is a plain user flow and needs no attacker for the stale state. It matters as a leak only when old-passphrase-sealed copies of `seed.enc` exist outside the wallet.
- macOS only; other platforms refuse to remember.

## Impact on Users
A remembered mainnet at-rest passphrase can be delivered to a daemon or socket that is not that wallet's. A passphrase the user meant to retire stays in the keychain, still able to open older sealed copies of the mnemonic. Touch ID unlock keeps failing after a passphrase replacement and burns cooldown attempts, and the UI has no way to clear it. Severity is Low: the keychain read is presence-gated where the gate works, and Scenario A needs an unusual multi-wallet setup to leak.

## Technical Details / Code Analysis
`wallet/ui/src-tauri/src/main.rs` (file line numbers):
```rust
13  const KR_SERVICE: &str = "cash.specie.wallet";
14  const KR_USER: &str = "seed-passphrase";
...
23  #[cfg(target_os = "macos")]
24  fn kc_store(pw: &str) -> Result<(), String> {
25      keychain::store(KR_SERVICE, KR_USER, pw)
26  }
...
35  #[cfg(target_os = "macos")]
36  fn biometric_release() -> Result<String, String> {
37      keychain::read(KR_SERVICE, KR_USER)
38  }
...
89  #[tauri::command]
90  async fn biometric_unlock(state: tauri::State<'_, WalletdConfig>) -> Result<serde_json::Value, String> {
91      let endpoint = state.endpoint.clone();
92      let cookie_path = state.cookie_path.clone();
93      tauri::async_runtime::spawn_blocking(move || -> Result<serde_json::Value, String> {
94          let pw = biometric_release()?;
95          walletd_rpc_blocking(endpoint, cookie_path, "walletunlock".to_string(),
96                               serde_json::json!({ "passphrase": pw }))
97      })
...
207 fn main() {
208     let endpoint = std::env::var("VITE_WALLETD_ENDPOINT").unwrap_or_else(|_| "127.0.0.1:18645".to_string());
209     let cookie_path = std::env::var("VITE_WALLETD_COOKIE").unwrap_or_default();
```

`wallet/ui/src-tauri/src/keychain.rs:33-43`:
```rust
fn identity(service: &str, account: &str) -> Vec<(CFType, CFType)> {
    vec![
        (k(unsafe { kSecClass }).as_CFType(), k(unsafe { kSecClassGenericPassword }).as_CFType()),
        (k(unsafe { kSecAttrService }).as_CFType(), CFString::new(service).as_CFType()),
        (k(unsafe { kSecAttrAccount }).as_CFType(), CFString::new(account).as_CFType()),
    ]
}
pub fn store(service: &str, account: &str, secret: &str) -> Result<(), String> {
    let _ = delete(service, account);
```

`wallet/ui/src/screens/Unlock.tsx:207-216` remembers after a successful unlock against the current endpoint, with no wallet identity attached:
```tsx
const unlockWithPassphrase = async () => {
  ...
    await wallet.walletunlock(pw);
    if (remember && bioAvailable) {
      try { await biometric.remember(pw); } catch { }
    }
```

walletd's RPC table (`wallet/walletd/src/wallet_rpc.cpp:11-60`) has no passphrase-change method. `walletpassphrasechange` appears only in the shell and UI redaction lists. Same-seed `importmnemonic` (`wallet/walletd/src/wallet_restore.cpp:286-308`) is the only path that re-seals `seed.enc` under a new passphrase, and it has no keychain counterpart.

## Reproduction
None (no macOS host or Rust toolchain in this container). To confirm on macOS: build the shell, then (1) unlock wallet A with "remember" ticked; (2) relaunch with `VITE_WALLETD_ENDPOINT=127.0.0.1:<port-of-B>` and a `nc -l <port>` listener in place of B; (3) click Touch ID unlock and observe A's passphrase in the listener's request body. For Scenario B, restore with a new passphrase and observe that Touch ID unlock then fails with "wrong passphrase" and that `security find-generic-password -s cash.specie.wallet -a seed-passphrase` still finds the item.

## Recommendations
- Scope the keychain account to the wallet: for example `seed-passphrase/<network>/<seed-fingerprint or installation ID>`, or a digest of the canonical data directory. Have walletd report that identity (`getinfo`) so the shell reads only the item for the wallet it is talking to.
- Delete the item (`biometric_forget`) whenever the wallet's passphrase is replaced (`importmnemonic`, disaster restore, handoff activation), and add a visible "Forget remembered passphrase" control.
- Treat a wrong-passphrase result from `biometric_unlock` as stale: delete the item and fall back to typing, rather than retrying it and burning cooldown attempts.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
