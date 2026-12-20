# The "secret-bearing method" list exists as three hand-maintained copies with no shared source and only partial tests; the dev proxy has none

**Severity**: Info
**Impact**: There is no current leak. The shell, UI and CLI copies all cover every walletd method that takes or returns a passphrase or mnemonic. But redaction and prompting rely on three hand-synced lists that no test ties to walletd's actual secret parameters. A new secret-bearing method, or a deletion from the Rust list, would go unnoticed. The shell would then write that method's full error body to stderr, and the CLI would accept its secret on argv.
**Validation Status**: Plausible
**Location**: `wallet/ui/src-tauri/src/main.rs:138-154` (`is_secret_method`), `:192-200` (error logging), `:295-311` (`secret_methods_are_redacted` test); `wallet/ui/src/rpc/tauriTransport.ts:1-24, 44-47` (`SECRET_METHODS`, `logSafe`, production `console.error`); `wallet/ui/src/rpc/tauriTransport.test.ts`; `wallet/walletd/src/wallet_cli.cpp:146-149` (`IsSecretMethod`), `:169-220` (`RefuseSecretArgs`), `:358-370` (prompt dispatch); `wallet/ui/vite.config.ts` (dev proxy, no list)
**Found by agent:** sub-property-auditor, batch = `security-properties.md` "Secret key material never leaves the wallet process except as specified" children (A–D)
**Violates security property:** `security-properties.md#secret-key-material-never-leaves-the-wallet-process-except-as-specified/nothing-the-wallet-emits-carries-cleartext-secrets/front-end-and-proxy-layers-do-not-log-or-retain-secret-bearing-traffic` (hint-quality; the "share one list" clause)
**In scope of audit?** Yes, as a hint-quality / fragility observation. No secret is logged today.

## Description
The sub-property says the desktop shell, development proxy and UI "share one list of secret-bearing methods". In the code there are three independent literal copies, plus one layer that has no list:

| Copy | Entries | Purpose |
|---|---|---|
| Rust `is_secret_method` (`main.rs:139-154`) | walletunlock, createwallet, importmnemonic, exportmnemonic, vaultsetlocation, retirehandoff, activatehandoff, generatemnemonic, walletpassphrasechange | Redact error bodies from shell stderr (`main.rs:194-199`) |
| TS `SECRET_METHODS` (`tauriTransport.ts:9-19`) | same 9 | Redact DEV-only `console.debug` payloads |
| C++ `IsSecretMethod` (`wallet_cli.cpp:146-149`) | 7 (no generatemnemonic, no walletpassphrasechange) | Refuse argv secrets and prompt for them |
| Vite dev proxy (`vite.config.ts`) | none | Does not log at all |

Today all three lists cover the full walletd set. From the `RPCArg` declarations, walletd methods with a `passphrase`/`mnemonic` parameter are walletunlock, createwallet, importmnemonic, exportmnemonic, vaultsetlocation, retirehandoff and activatehandoff. Methods whose result can carry a mnemonic are createwallet, exportmnemonic and generatemnemonic (the last is a stub returning `""`). Nothing holds them together:

1. A comment is the only sync mechanism: "Keep in sync with the SECRET_METHODS set in the TypeScript transport" (`main.rs:141-142`). Nothing derives either list from walletd's method table.
2. The Rust unit test does not check two of its nine entries. `secret_methods_are_redacted` (`main.rs:296-307`) asserts walletunlock, createwallet, importmnemonic, exportmnemonic, vaultsetlocation, generatemnemonic and walletpassphrasechange, but not `retirehandoff` or `activatehandoff`. If either were deleted from the Rust match, the test would still pass, and the shell would `eprintln!("[walletd_rpc] {method} -> error: {err}")` the full error object for those passphrase-bearing calls.
3. Both front-end lists contain `walletpassphrasechange`, which walletd does not register (`wallet_rpc.cpp` method table). The lists were evidently not checked against walletd.
4. No test compares any list with the walletd methods that declare a `passphrase`/`mnemonic` `RPCArg`. A new walletd method with a secret parameter would get no prompt and no argv refusal in the CLI (`RefuseSecretArgs` returns early for unknown methods, `wallet_cli.cpp:169-171`), and no redaction in the shell.
5. A comment and the code disagree. The TS header says "Console logging is development-only" (`tauriTransport.ts:4`), but `console.error` of the failure message runs in production builds for every method, secret-bearing ones included (`tauriTransport.ts:44-47`). Today this message contains no secret, because walletd's error strings for these methods are fixed text (see the run log's argument for item A). The redaction relies on that, not on the list.

## Attack Scenario and Steps
None today. This is a fragility finding. A concrete future failure looks like this: walletd adds `walletpassphrasechange {old, new}` or another passphrase-taking method, and its error path echoes a parameter, for example through `ParseHexV`'s "(not '<value>')" message or a wrapped `e.what()`. The shell does not list the method, so it prints the error body to stderr, which on Linux desktops is usually captured by the systemd journal. The CLI does not list it either, so it lets `specie-wallet-cli newmethod <passphrase>` put the secret on argv.

**Attack Requirements and Assumptions:**
- A future change to walletd's method set or error strings.
- No attacker capability beyond reading the user's own logs or process list.

## Impact on Users
None at this commit. The risk is that a future change silently re-opens logging or argv exposure of passphrases.

## Technical Details / Code Analysis
```rust
// wallet/ui/src-tauri/src/main.rs:192-200
    if let Some(err) = v.get("error") {
        if !err.is_null() {
            if is_secret_method(&method) {
                let code = err.get("code").cloned().unwrap_or(serde_json::Value::Null);
                eprintln!("[walletd_rpc] {method} -> error (code {code}, body redacted)");
            } else {
                eprintln!("[walletd_rpc] {method} -> error: {err}");
            }
```
```rust
// wallet/ui/src-tauri/src/main.rs:296-306 (test omits retirehandoff and activatehandoff)
        for m in [
            "walletunlock", "createwallet", "importmnemonic", "exportmnemonic",
            "vaultsetlocation", "generatemnemonic", "walletpassphrasechange",
        ] {
            assert!(is_secret_method(m), "{m} carries a secret and must be redacted");
        }
```
```cpp
// wallet/walletd/src/wallet_cli.cpp:146-149
bool IsSecretMethod(std::string_view m) {
  return m == "createwallet" || m == "walletunlock" || m == "exportmnemonic" || m == "importmnemonic" ||
         m == "vaultsetlocation" || m == "retirehandoff" || m == "activatehandoff";
}
```

## Reproduction
None (static). To check: delete `"retirehandoff"` from the Rust `matches!` and run `cargo test` in `wallet/ui/src-tauri`. `secret_methods_are_redacted` still passes.

## Recommendations
- Generate one list (for example a JSON file checked into `wallet/`) from walletd's `RPCArg`/`RPCResult` declarations, or have walletd mark secret parameters. Then have the Rust shell, the TS transport and the CLI include that file or test against it.
- Add `retirehandoff` and `activatehandoff` to the Rust test. Remove the non-existent `walletpassphrasechange`, or add a test asserting every listed name is registered by walletd.
- Have the shell redact error bodies by default and allow-list known-safe methods, instead of deny-listing secret ones.
- Make the TS production `console.error` respect `logSafe`/`SECRET_METHODS`, or correct the header comment.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
