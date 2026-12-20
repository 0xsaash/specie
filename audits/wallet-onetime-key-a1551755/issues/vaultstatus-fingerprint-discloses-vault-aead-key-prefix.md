# `vaultstatus.vault_key_fp` is the first 4 bytes of the actual vault AEAD key

**Severity**: Low
**Impact**: Every `vaultstatus` call returns 32 bits of the vault encryption key, and the Settings screen displays them, so a "fingerprint" doubles as key material.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_rpc_vault.cpp:73-88` (`vaultstatus`); `wallet/core/src/vault.cpp:320-366` (`Vault::seal`, `Vault::open`); `wallet/ui/src/screens/Settings.tsx:183`
**Found by agent:** sub-property-auditor, batch = security-properties.md "Key derivation and domain separation" (A) with "Secret key material never leaves the wallet process except as specified" (C)
**Violates security property:** `security-properties.md#key-derivation-and-domain-separation/storage-mac-and-transfer-keys-are-separated-from-signing-keys` and `#key-derivation-and-domain-separation/seed-fingerprints-are-consistent-and-non-revealing`; also `#secret-key-material-never-leaves-the-wallet-process-except-as-specified/unlocking-sealing-and-authentication-keys-get-secret-grade-handling`
**In scope of audit?** Yes. The property paragraph gives the vault key the same protection as the seed, and the failure-mode list names "truncated hashes of secret keys" exposed through RPC.

## Description
The vault container key is `K = SHA-256(vault_key)`. The value walletd reports as the vault key "fingerprint" is `SHA-256(vault_key)[0:4]`, which is the first 4 bytes of `K` itself. There is no separate label between the key and its fingerprint.

## Attack Scenario and Steps
1. Any operator-credential caller (desktop UI, scripts) calls `vaultstatus`. The response, the UI and any screenshots, support logs or bug reports that include the Settings screen then carry 4 bytes of `K`.
2. An adversary who also holds a vault replica (the backup folder needs only availability, per the spec, so cloud-synced folders are expected) faces a 224-bit search for `K`, not 256 bits.

**Attack Requirements and Assumptions:**
- Seeing a `vaultstatus` result, and holding a vault blob.
- This does not make a practical break possible: 224 bits is still infeasible. The finding is a domain-separation and secret-handling defect, not a working decryption attack.

## Impact on Users
The vault key loses no practical security today. But the code exports part of a secret key under the label "fingerprint", against the wallet's rule that keys derived for storage get secret-grade handling. It is a fragile pattern: if the fingerprint were ever widened, or `K` reused with a shorter key, the leak would become real.

## Technical Details / Code Analysis
`wallet/core/src/vault.cpp:327-329` (seal), and the same at `363-365` (open):
```cpp
std::vector<uint8_t> vkbytes(vault_key.begin(), vault_key.end());
ScopeWipe _vk(vkbytes);
auto key = sha256(vkbytes);          // XChaCha20-Poly1305 key
```
`wallet/walletd/src/wallet_rpc_vault.cpp:84-88`:
```cpp
if (w.vault_key_ready) {
  const auto digest = sha256(w.vault_key.data(), w.vault_key.size());   // == key above
  fingerprint = HexStr(std::span(digest).first(4));
}
r.pushKV("vault_key_fp", fingerprint);
```
The test `walletd_idle_lock_test.cpp:136` checks this exact equality, and `Settings.tsx:183` displays the value.

## Reproduction
None (static). Confirm by computing `sha256(w.vault_key)` and comparing it with the key passed to `crypto_aead_xchacha20poly1305_ietf_encrypt` in `Vault::seal`. A debugger breakpoint or a one-line unit test comparing `vaultstatus.vault_key_fp` with `sha256(vault_key)[0:4]` would do it.

## Recommendations
Derive the AEAD key and the fingerprint under distinct labels, e.g. `K = H("SPCVAULTKEY" || vault_key)` and `fp = H("SPCVAULTFP" || vault_key)[0:4]`. Version the container so that existing vaults stay readable.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
