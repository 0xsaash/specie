# macOS keychain presence gate is unverified: no data-protection keychain flag, and the existence probe contradicts the gate

**Severity**: Info
**Impact**: Either the remembered passphrase sits in the legacy file-based login keychain with no user-presence gate and no device binding, readable by the shell without a prompt, or the gate works and Touch ID unlock can never be offered. The code cannot be right on both counts, and no test exercises it.
**Validation Status**: Plausible
**Location**: `wallet/ui/src-tauri/src/keychain.rs:33-39` (`identity`), `:42-68` (`store`), `:71-80` (`exists`), `:83-97` (`read`); `wallet/ui/src-tauri/src/main.rs:75-77` (`biometric_has_secret`); `wallet/ui/src/screens/Unlock.tsx:31-38`
**Found by agent:** sub-property-auditor, batch = security-properties.md "OS-keychain passphrase storage is scoped" (A), child "Keychain item is device-bound and presence-gated"
**Violates security property:** `security-properties.md#secret-key-material-never-exists-in-cleartext-at-rest/os-keychain-passphrase-storage-is-scoped/keychain-item-is-device-bound-and-presence-gated`
**In scope of audit?** Yes. The property paragraph exempts the OS-keychain passphrase only as documented, and the documented design (`keychain.rs:1-6`, `Cargo.toml` comments) is a device-only item gated by `kSecAccessControlUserPresence`. This is a verification gap. Its outcome depends on macOS Security-framework routing that cannot be settled statically here.

## Description
`keychain::store` adds a generic-password item with `kSecAttrAccessControl` = `SecAccessControlCreateWithFlags(kSecAttrAccessibleWhenPasscodeSetThisDeviceOnly, kSecAccessControlUserPresence)`. The query does not set `kSecUseDataProtectionKeychain` (nor `kSecAttrSynchronizable`). On macOS, Apple's keychain documentation says the accessibility class (`kSecAttrAccessible*`, including `...ThisDeviceOnly`) and access-control objects are features of the data-protection keychain. Requests without `kSecUseDataProtectionKeychain = true` go to the legacy file-based keychain, which ignores those attributes. In the file-based keychain an item's ACL trusts the creating application, which reads it without any prompt. The data-protection keychain also generally needs the app to carry a keychain access-group or application-identifier entitlement. `tauri.conf.json` configures neither. So the macOS outcome is one of:

- (a) The add is routed to the data-protection keychain and fails with a missing-entitlement or parameter error. Remember then fails closed. This is safe, but the feature is dead.
- (b) The add is stored in the file-based keychain and the access control is ignored. The item is then not presence-gated and not device-bound: the login keychain file is carried by backups and migration. This violates the sub-property.
- (c) The add works as intended, with a gated data-protection item.

The existence probe gives a hint about which case holds. `exists()` queries with `kSecUseAuthenticationUI = kSecUseAuthenticationUISkip`. Apple documents that value as silently skipping any item that requires user authentication. For a correctly gated item (case c), `exists()` returns `errSecItemNotFound`, so `biometric_has_secret` is false and the Unlock screen never shows the Touch ID button (`Unlock.tsx:31-38`). If the feature was ever observed working end to end, with the button shown after remembering, that observation itself points to case (b). If it was never observed working, the gate is untested. Either way, the positive argument "the remembered passphrase is released only with user presence and stays on this device" rests on an OS behaviour that this code does not pin down.

## Attack Scenario and Steps
In case (b):
1. The user ticks "remember" and unlocks. The passphrase is stored in `login.keychain-db` with the shell as a trusted application.
2. Any code that runs as the shell binary reads it with no Touch ID prompt, as does any process the user approves once through a generic "allow" dialog. This includes a webview-script compromise that calls the `biometric_unlock` command, which then needs no presence.
3. The login keychain file travels in Time Machine backups and Migration Assistant transfers, protected only by the login password, so the item is not device-bound.

**Attack Requirements and Assumptions:**
- Case (b) must actually be how current macOS routes this request. That is unverified, so this is filed as Info.
- The reading process runs as the wallet user, which the audit's local adversary normally cannot do. The sub-property's presence gate exists for exactly that same-user case and for backups.

## Impact on Users
If case (b) holds, the "Touch ID protects your passphrase" promise is not delivered: the at-rest passphrase, which opens `seed.enc` and with it the mnemonic, is stored without a presence gate and leaves the device in backups. If case (a) or (c) holds, the impact is functional only: remember or Touch ID unlock does not work.

## Technical Details / Code Analysis
`wallet/ui/src-tauri/src/keychain.rs:42-68` (`store`):
```rust
let access = unsafe {
    let protection = k(kSecAttrAccessibleWhenPasscodeSetThisDeviceOnly);
    let ac = SecAccessControlCreateWithFlags(kCFAllocatorDefault, protection.as_CFTypeRef(),
                                             kSecAccessControlUserPresence, ptr::null_mut());
    ...
};
let mut pairs = identity(service, account);          // class, service, account only
pairs.push((k(unsafe { kSecValueData }).as_CFType(), data.as_CFType()));
pairs.push((k(unsafe { kSecAttrAccessControl }).as_CFType(), access));
// no kSecUseDataProtectionKeychain
let status = unsafe { SecItemAdd(query.as_concrete_TypeRef(), ptr::null_mut()) };
```

`wallet/ui/src-tauri/src/keychain.rs:71-80` (`exists`):
```rust
pairs.push((k(unsafe { kSecUseAuthenticationUI }).as_CFType(),
            k(unsafe { kSecUseAuthenticationUISkip }).as_CFType()));
let status = unsafe { SecItemCopyMatching(query.as_concrete_TypeRef(), ptr::null_mut()) };
status == ERR_SEC_SUCCESS
```

`read`, `delete` and `exists` likewise omit `kSecUseDataProtectionKeychain`. A data-protection item and a file-based item with the same service and account are separate items, so which one each call reaches depends on the same routing. Neither `src-tauri` nor `wallet/ui/test` has a macOS test of the keychain path. The only shell test of storage is the non-macOS refusal test (`main.rs` `non_macos_refuses_to_store`).

## Reproduction
None (no macOS host here). To settle the question on macOS 13 or later: build the signed shell, remember a passphrase, then run `security find-generic-password -s cash.specie.wallet -a seed-passphrase -w`. If it prints the passphrase, or the item appears in Keychain Access under "login" with an "Access Control" tab listing the app, the item is file-based (case b). Also check whether the Unlock screen shows the Touch ID button after remembering, and whether `SecItemAdd` returns -34018 or -50 (case a).

## Recommendations
- Add `kSecUseDataProtectionKeychain = true` to every query (add, read, exists, delete), and give the app the required keychain access-group entitlement. Then `ThisDeviceOnly` and `UserPresence` are enforced.
- Probe existence with `kSecUseAuthenticationUIFail` and treat `errSecInteractionNotAllowed` as "present", or query attributes with an `LAContext` whose `interactionNotAllowed` is set, instead of `UISkip`.
- Add a macOS CI or manual release check that a remembered item is presence-gated, non-synchronizable and not readable with `security find-generic-password -w`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
