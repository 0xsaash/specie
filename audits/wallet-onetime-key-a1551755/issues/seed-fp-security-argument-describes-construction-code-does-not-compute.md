# Security argument defines `keys/seed.fp` as an h2 construction that no code computes

**Severity**: Info
**Impact**: The documented domain-separation argument for the vault key and the seed fingerprint covers a function the wallet does not implement, so the actual seed fingerprint (`SHA-256("SPCSEEDFP" || bip39)`) has no stated security argument, and a reimplementation that follows the security document would compute a different fingerprint than walletd.
**Validation Status**: Plausible
**Location**: `docs/security/SECURITY-PROPERTIES.md:203-210`; `wallet/core/src/vault.cpp:225-230` (`seed_fingerprint`); `wallet/docs/file-formats.md:73-75`; users `wallet/walletd/src/wallet_state_files.cpp:145-155`, `wallet/walletd/src/wallet_unlock.cpp:124-138`, `wallet/walletd/src/wallet_restore.cpp:120,158`, `wallet/walletd/src/handoff_retirement.cpp:47,69`, `wallet/walletd/src/handoff_activation.cpp:179`, `wallet/walletd/src/wallet_rpc.hpp:88-93`
**Found by agent:** sub-property-auditor, batch = security-properties.md "Key derivation and domain separation" children (seed fingerprints, KATs, mnemonic entropy, secret-to-field reduction)
**Violates security property:** `security-properties.md#key-derivation-and-domain-separation/seed-fingerprints-are-consistent-and-non-revealing`
**In scope of audit?** Yes. Seed fingerprints are named in the key-derivation subtree, and the vault key is protected material under the property paragraph.

## Description
There are two definitions of the seed fingerprint `keys/seed.fp`:

- `docs/security/SECURITY-PROPERTIES.md` (spec statement `#sp-vault-key-seed-fp-pairings`): `seed.fp = h2(field(bip39[0:48]), field(bip39[48:64] || 0^31 || 0x5D))`. The document uses this to argue that the vault key `h2(field(bip39[32:64]), dw(DOM_VLT))`, `master` and `seed.fp` have pairwise distinct h2 inputs.
- `wallet/docs/file-formats.md` (`#ff-seed-fp`) and the code (`vault.cpp:seed_fingerprint`): `seed.fp = SHA-256("SPCSEEDFP" || bip39[0:64])`.

No code in `wallet/`, `node/` or `prover/` computes the h2 form. I searched for the `0x5D` pad, `seed_fp` and `seedfp`. Inside the code there is a single seed-fingerprint definition. It is used consistently for `keys/seed.fp`, `VaultScope` and the handoff scope and authority bodies. The code therefore does not compare fingerprints across definitions, and the SHA-256 form reveals nothing practical about the seed. The defect is that the security document argues about a function that does not exist and is silent about the one that does.

## Attack Scenario and Steps
There is no direct attack. Two ways it matters:
1. A reviewer relies on the documented pairing argument to conclude that the seed fingerprint cannot alias `master` or the vault key in h2. The argument is vacuous for the shipped SHA-256 construction. In this case the conclusion still holds, because a different hash and a distinct label are used, but for a reason the document does not state.
2. A second implementation, or a tool that checks `keys/seed.fp` or the vault scope, follows `SECURITY-PROPERTIES.md`. It computes a different 32-byte fingerprint. Its vault scope tags (`vault_scope_tag` binds the fingerprint) never match walletd's, so it reports replicas as Unrelated. Its `seed.fp` comparison never matches either, so the restore path's protection against deleting files (`wallet_restore.cpp:158`) does not engage for it.

**Attack Requirements and Assumptions:**
- No attacker. This is a documentation and specification inconsistency.

## Impact on Users
None with the shipped walletd. The risk is interoperability and review: the documented argument does not describe the shipped construction.

## Technical Details / Code Analysis
`docs/security/SECURITY-PROPERTIES.md:204-210`:
```
The vault key `h2(field(bip39[32:64]), dw(DOM_VLT))` keys `h2` on the second seed half as a first
argument; its other uses are as `master`'s second argument and in the unsealed local seed
fingerprint `keys/seed.fp` (`h2(field(bip39[0:48]), field(bip39[48:64] || 0^31 || 0x5D))`, used by
`walletd` for same-seed re-import detection). All three pairings have distinct inputs ...
```
`wallet/core/src/vault.cpp:225-230`:
```cpp
std::array<uint8_t, 32> seed_fingerprint(const std::array<uint8_t, 64>& seed) {
  std::vector<uint8_t> bytes{'S', 'P', 'C', 'S', 'E', 'E', 'D', 'F', 'P'};
  bytes.insert(bytes.end(), seed.begin(), seed.end());
  ScopeWipe wipe(bytes);
  return sha256(bytes);
}
```
`wallet/docs/file-formats.md:73-75` agrees with the code: "SHA-256 of the nine ASCII bytes `SPCSEEDFP` followed by all 64 BIP39 seed bytes."

The SECURITY-PROPERTIES.md claim that `bip39[32:64]` has three uses is also off. Under the code, its h2 uses are `master`'s second argument and the vault key. Its third use is inside a SHA-256 preimage, not an h2 pairing.

## Reproduction
None (static). To confirm, compute `seed_fingerprint(0x11^64)` with the shipped code and the documented h2 expression with `specie_hash_h2`, and compare. They differ by construction.

## Recommendations
Update `docs/security/SECURITY-PROPERTIES.md` to state the shipped definition, `SHA-256("SPCSEEDFP" || bip39)`, and to argue its separation directly: a different primitive from h2, a label distinct from every other `SPC*` label, and preimage resistance over a PBKDF2 output with at least 128 bits of mnemonic entropy. Optionally pin `seed_fp` in `wallet_kats.json` so that other implementations agree on it.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
