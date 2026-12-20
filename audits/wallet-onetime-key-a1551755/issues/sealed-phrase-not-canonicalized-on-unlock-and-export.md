# Unlock and export accept a non-canonical sealed phrase and derive a seed that no restore can reproduce

**Severity**: Info
**Impact**: If `seed.enc` ever holds a phrase with non-canonical whitespace, unlock derives and funds a seed that `importmnemonic` can never reproduce from the exported words. A later seed-only restore then shows an empty wallet, and the funds are stranded.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_unlock.cpp:42-60` (`seed_from_blob`); `wallet/walletd/src/wallet_rpc_setup.cpp:309-337` (`exportmnemonic`); `wallet/core/src/bip39.cpp:45-52, 112-162, 186-205`; `wallet/core/include/specie/wallet/bip39.h:34-37`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#key-derivation-and-domain-separation` (children: BIP39, path injectivity, per-address expansion, storage keys)
**Violates security property:** `security-properties.md#key-derivation-and-domain-separation/bip39-mnemonic-passphrase-and-seed-derivation` (grandchild: "Mnemonic and passphrase normalization is identical on every path")
**In scope of audit?** Yes

## Description

BIP39 validation in `bip39.cpp` splits the phrase on any run of ASCII whitespace (`split_words`, using `istringstream >>`). The seed KDF (`bip39_to_seed`) instead hashes the exact bytes of the phrase after NFKD. NFKD does not collapse spaces, tabs or newlines. So `"w1  w2"`, `"w1\tw2"` and `"w1 w2\n"` all validate as the same words but derive different seeds. The header documents this hazard (`bip39.h:34-36`: "uncanonical spacing validates yet derives a different seed; canonicalize before sealing").

The restore side handles it. `importmnemonic` canonicalizes before validating and before any branch (`wallet_rpc_setup.cpp:260`), and `restore_from_mnemonic` canonicalizes again (`wallet_restore.cpp:108`). Every current writer of `seed.enc` stores the canonical form:
- `createwallet` stores a generated phrase, which `bip39_from_entropy` joins with single spaces (`wallet_rpc_setup.cpp:144-157`).
- `restore_from_mnemonic`, `prepare_receiver` and the disaster-recovery path store the canonicalized phrase.

The **read** side does not enforce this. `seed_from_blob` accepts any `'M'` payload (and `'H'` and `'R'` payloads after their role byte is rewritten to `'M'`) that passes `bip39_validate`, and derives the seed from the raw stored bytes. `exportmnemonic` returns those raw bytes to the user unchanged. The invariant that restore reproduces the unlocked seed therefore depends on every writer, past and future, never sealing a non-canonical phrase. Unlock, export and handoff authentication (`wallet_rpc_transfer.cpp:authenticate_transfer`) never check it.

## Attack Scenario and Steps

No shipped writer produces a non-canonical payload today. The failure needs one of the following:
- a `seed.enc` sealed by an earlier build that did not canonicalize (the comment in `bip39.h` suggests this hazard was found and fixed in that way);
- a future writer, migration or import tool that seals the user's input without `bip39_canonicalize`;
- a datadir moved from another tool that uses the same at-rest format.

The steps are then:
1. `seed.enc` holds `'M' || "abandon  abandon ... about"` (a double space, or a trailing newline from a pasted phrase).
2. `walletunlock` calls `seed_from_blob`. `bip39_validate` passes, and `bip39_to_seed` hashes the non-canonical bytes, giving seed `S'`. All addresses, keychain roots and funds belong to `S'`.
3. `exportmnemonic` returns the same non-canonical string. In the UI or on paper it looks like the normal 12/24 words, and `words` is computed by counting spaces, so it can even report the wrong count.
4. After device loss, the user restores the written-down words with `importmnemonic`. The phrase is canonicalized and hashed, giving seed `S ≠ S'`.
5. The restored wallet scans the addresses of `S` and finds nothing. The funds at the addresses of `S'` cannot be reached from the phrase through any wallet path. The CLI and UI both canonicalize their input, so re-typing the odd spacing does not help.

**Attack Requirements and Assumptions:**
- Some writer must have sealed a non-canonical phrase. Shipped code does not.
- No adversary action is needed after that point. This is a robustness gap between the unlock and restore paths, not an attack.

## Impact on Users

None for wallets created or restored by the current code. Any wallet whose sealed phrase is non-canonical silently runs on a seed that its own exported recovery phrase does not reproduce. The stranding shows only at disaster restore, when the original `seed.enc` is gone. The property paragraph's "no operation, including recovery, strands funds the user controls" and its downgrade/upgrade clause both cover this case.

## Technical Details / Code Analysis

`wallet/walletd/src/wallet_unlock.cpp:42-60`:
```cpp
std::optional<specie::wallet::Bip39Seed> seed_from_blob(const std::vector<uint8_t>& b, std::string* out_mnemonic) {
  ...
  if (!b.empty() && b[0] == 'M') {
    std::string mn(b.begin() + 1, b.end());
    ScopeWipe wipe_mnemonic(mn);
    if (bip39_validate(mn)) {          // splits on any whitespace run
      seed = bip39_to_seed(mn);        // hashes the raw bytes (NFKD keeps whitespace)
      if (out_mnemonic)
        *out_mnemonic = mn;            // exported verbatim
      return seed;
    }
  }
```

`wallet/core/src/bip39.cpp:45-52` (`split_words`, using `istringstream >>`) and `186-205` (`bip39_to_seed`, PBKDF2 over `nfkd(mnemonic)`).

Restore, by contrast (`wallet/walletd/src/wallet_rpc_setup.cpp:260-265`):
```cpp
std::string mnemonic = bip39_canonicalize(req.params[0].get_str());
...
if (!specie::wallet::bip39_validate(mnemonic))
```

`exportmnemonic` (`wallet_rpc_setup.cpp:327-336`) returns `mnemonic` from `seed_from_blob` and computes `words` as `count(' ') + 1`.

## Reproduction

None (static). A unit test would seal `'M' || "<valid phrase with a double space>"` with `at_rest_write`, unlock it, record the active root, then restore `exportmnemonic`'s output through `importmnemonic` in a fresh datadir and compare roots. Under the current code the roots differ.

## Recommendations

Make the reader enforce the canonical form. In `seed_from_blob`, refuse any phrase payload with `bip39_canonicalize(mn) != mn`, and give a clear error and migration instruction rather than deriving from the raw bytes. At minimum, have `exportmnemonic` detect a non-canonical stored phrase and warn that restoring the displayed words will not reproduce this wallet. Add a test that every sealed payload round-trips through `importmnemonic` to the same seed.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
