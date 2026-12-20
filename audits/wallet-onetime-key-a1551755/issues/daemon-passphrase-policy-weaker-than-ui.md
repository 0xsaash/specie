# walletd seals seed.enc under a one-character passphrase; only the UI enforces the 8-character minimum

**Severity**: Info
**Impact**: Wallets created or restored through the CLI or raw RPC (or booted with `--passphrase-file` on a fresh datadir) can be sealed under a trivially short passphrase. The daemon, which is supposed to enforce the rule, only warns.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_rpc_setup.cpp:29-38` (`vet_new_passphrase`), `117-171` (`createwallet`), `253-295` (`importmnemonic`); `wallet/walletd/src/main.cpp:379-405`; `wallet/walletd/src/wallet_cli.cpp:132-144`; `wallet/ui/src/app/passphrase.ts:6-15`
**Found by agent:** sub-property-auditor, batch = security-properties.md "Secret key material never exists in cleartext at rest" (B)
**Violates security property:** `security-properties.md#secret-key-material-never-exists-in-cleartext-at-rest/passphrase-based-at-rest-encryption-is-adequate/passphrase-policy-is-enforced-uniformly` (also `#walletd-local-api-authentication-and-authorization/the-daemon-is-the-enforcing-authority-for-safety-rules`)
**In scope of audit?** Yes

## Description
`vet_new_passphrase` rejects only the empty string. For fewer than 8 characters it returns a warning and the seal goes ahead. The UI refuses anything under 8 (`MIN_PASSPHRASE_LENGTH = 8`). The CLI does no length check. The boot path that seals a new `seed.enc` from `--passphrase-file` (`main.cpp:379-405`) calls `at_rest_write` without `vet_new_passphrase` at all. So the enforcing rule lives in the front end, and the daemon (the stated authority) is weaker.

## Attack Scenario and Steps
1. A user creates a wallet with `specie-wallet-cli createwallet` and types `abc`. walletd seals `seed.enc` and returns `"warning": "WEAK_PASSPHRASE ..."`, which the CLI prints after the fact.
2. Anyone who later obtains a copy of `seed.enc` (a datadir backup, disk image or stale snapshot) brute-forces a 3-character passphrase under Argon2id SENSITIVE in hours.

**Attack Requirements and Assumptions:** A copy of `seed.enc`, which is outside the adversary's normal reach (private files), plus a user who chose a short passphrase. No practical attack exists without the file copy.

## Impact on Users
At-rest confidentiality of the mnemonic depends on a policy the daemon does not enforce.

## Technical Details / Code Analysis
```cpp
static std::string vet_new_passphrase(const std::string& p) {
  if (p.empty()) throw JSONRPCError(...);
  if (p.size() < 8) return "WEAK_PASSPHRASE: ...";   // warning only
  return {};
}
```
`main.cpp:401-403`: `at_rest_write(seed_path, passphrase, sb);` with no vetting.

## Reproduction
None. Confirm with `specie-wallet-cli createwallet` on regtest using a 1-character passphrase: the result contains `warning` and `seed.enc` exists.

## Recommendations
Enforce the minimum in walletd on every sealing path (`createwallet`, `importmnemonic`, receiver and disaster preparation, boot seal) and make the front ends mirror it, or document an explicit override flag.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
