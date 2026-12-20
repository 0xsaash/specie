# Wallet known-answer vectors never exercise the mod-p reduction of BIP39 seed limbs

**Severity**: Info
**Impact**: A wallet implementation (a rewrite of the C++ path, or another "conforming wallet" the spec invites) can get the only lossy, implementation-variant step of the derivation wrong and still pass every pinned vector. Such a wallet would derive different address trees for almost every real seed, so a seed-only restore in it finds none of the user's coins.
**Validation Status**: Plausible
**Location**: `conformance/wallet_kats.json` (`vector.bip39_seed_hex`, `recovery.bip39_seed_hex`); `prover/validity/src/bin/gen_conformance.rs:926`; `docs/spec/specie-wallet-spec.tex` Table `tab:kat` (lines 281-311); consumers `node/test/consensus/reference/check_wallet_kats.cpp`, `node/test/util/wallet_kat_conformance_test.cpp`, `wallet/walletd/test/walletd_vault_test.cpp:63`, `wallet/walletd/test/walletd_kdf_derive_test.cpp`; reduction sites `node/consensus/wots_wallet.hpp:42-62,106,138-143`, `wallet/core/src/vault.cpp:232-240`, `wallet/core/src/kdf_derive.cpp:21-31`, `prover/validity/src/wallet_kdf.rs` (`bip39_half_to_field_word`, `bytes_to_field_word`)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Key derivation and domain separation" children (seed fingerprints, KATs, mnemonic entropy, secret-to-field reduction)
**Violates security property:** `security-properties.md#key-derivation-and-domain-separation/implementation-matches-pinned-known-answer-vectors` and `#key-derivation-and-domain-separation/secret-to-field-reduction-is-specified-and-uniform`
**In scope of audit?** Yes. The scope names key derivation, and the property paragraph includes "restore from mnemonic" and "no operation, including recovery, strands funds".

## Description
The spec ingests each 32-byte BIP39 seed half with `fld(b) = [LE32(b[4i:4i+4]) mod p]` (Def. `fieldser`, `#ws-def-fieldser`). It acknowledges that this reduction is lossy (`#ws-path-axis-domains`). It is the only step in the wallet derivation where an implementation chooses how to map a value that is not already canonical. Every later input (address seed, base, tags, indices) is already canonical, so `mod p` is the identity there.

`wallet_kats.json` pins exactly one BIP39 seed, `0x11` repeated 64 times, for both the `vector` and `recovery` sections. Every LE32 limb of that seed is `0x11111111`, which is below `p = 0x7F000001`. So `fld` is the identity on every pinned input, and the vectors cannot tell `x mod p` apart from:
- a single conditional subtraction (`x >= p ? x - p : x`), which differs whenever a limb is in `[2p, 2^32)`;
- a 31-bit mask (`x & 0x7FFFFFFF`);
- feeding raw limbs to a hash that reduces or rejects internally.

Every other test seed in the tree is also canonical. The Rust diff test uses `0x33`×64 (`formal/verus/diff_tests/tests/diff_all.rs:1037`). `wallet_signer_kat_test.cpp:102` uses bytes `1..64`, whose top byte is at most `0x40`. The Verus `wallet_kdf` model does not model field ingestion at all.

By reading the code, every implementation the wallet uses reduces correctly today:
- C++ `bytes_to_field_word` and `bip39_half_to_field_word` use `v % KB::P`.
- `vault.cpp` `derive_vault_key` and `kdf_derive.cpp` `field_word` use `% KB_P`.
- Rust uses `F::new(u32)`, which is `to_monty`, `(x << 32) % P`, valid for any `u32`.

The finding is therefore a verification gap, not a live divergence. The spec says conformance is defined by these vectors ("A conforming wallet MUST reproduce every field ...", `#ws-kat-must-reproduce`), and the code headers call the map "pinned by the wallet conformance vectors". But the vectors do not pin the one step most likely to differ.

## Attack Scenario and Steps
There is no adversary-driven attack. The failure path is:
1. A second implementation, or a later refactor of `bip39_half_to_field_word` or `derive_vault_key`, uses a different reduction. For example, it adopts a field type whose constructor only accepts canonical values and masks first, or it uses one conditional subtraction.
2. It passes `check_wallet_kats`, `wallet_kat_conformance_test`, `walletd_kdf_derive_test` and `walletd_vault_test`, because all of them use the `0x11` seed.
3. A user restores a real mnemonic in that implementation. For a real seed, P(all 16 limbs < p) is about 1.3e-5. With the mask variant almost every real seed derives a different `master`. With the conditional-subtract variant about 11.8% of seeds do. The restored wallet's addresses, vault key and the recovery scan miss every coin, and a vault written by one implementation cannot be opened by the other.

**Attack Requirements and Assumptions:**
- No attacker. This needs an implementation divergence that the current vectors cannot catch.
- It is realistic because the spec invites independent conforming wallets and the derivation is described as frozen. It is unrealistic today in the sense that every in-tree implementation agrees.

## Impact on Users
None today. If the divergence ever ships, a user who restores in the divergent implementation sees an empty wallet. The funds are not spendable from there until the user returns to a correct implementation. For a user who relies on seed-only recovery after losing a device, that is a stranding risk. It also undermines the claim that the KATs establish cross-implementation agreement.

## Technical Details / Code Analysis
`prover/validity/src/bin/gen_conformance.rs:926`, the generator of the pinned vector:
```rust
let w_bip39: [u8; 64] = [0x11u8; 64];
```
`node/consensus/wots_wallet.hpp:53-62` (shipped through `specie_derive_seed` in `node/src/ledger/wallet_abi_shim.cpp:110-126`):
```cpp
inline W12 bip39_half_to_field_word(const std::array<uint8_t, 32>& b) {
  W12 w{};
  for (int i = 0; i < 8; i++) {
    uint32_t v = (uint32_t)b[4 * i] | ((uint32_t)b[4 * i + 1] << 8) | ((uint32_t)b[4 * i + 2] << 16) |
                 ((uint32_t)b[4 * i + 3] << 24);
    w[i] = v % specie_core::KB::P;
  }
  return w;
}
```
`wallet/core/src/vault.cpp:232-240` (the second, independent C++ reduction, used for the vault key):
```cpp
for (int i = 0; i < 8; i++) {
  uint32_t vv = uint32_t(bip39[32 + 4 * i]) | ... ;
  vv %= KB_P;
  ...
}
```
`wallet/walletd/test/walletd_vault_test.cpp:62-64` hard-codes the same seed:
```cpp
std::array<uint8_t, 64> seed{};
seed.fill(0x11);
const std::array<uint8_t, 48> vk = derive_vault_key(seed);
```
Fraction of LE32 limbs ≥ p for a uniform 64-byte seed: 0.504. The expected entropy loss is 1.014 bits per limb, 16.2 bits over 16 limbs. That matches the spec's "≈16 of 512 bits", so the specified reduction itself is sound. Only its pinning is missing.

## Reproduction
`audits/wallet-onetime-key/poc/wallet-kats-never-exercise-seed-limb-reduction/` holds `check_kat_limbs.py` and `output.txt`. It parses `wallet_kats.json`, shows that the only pinned seed has 0/16 limbs ≥ p, and shows that the conditional-subtract and mask variants match `mod p` on it but differ on 11.8% and 100% of random seeds. It is a model of `fld`, not the shipped C++. To confirm on real code: change `bip39_half_to_field_word` to `v & 0x7FFFFFFF` in a scratch copy and run `make -C node/consensus check` plus `ctest -R 'wallet_kat|kdf_derive|walletd_vault'`. The expected result is that everything still passes.

## Recommendations
Add at least one more pinned derivation vector whose BIP39 seed has limbs in `[p, 2p)` and in `[2p, 2^32)` in both halves (e.g. `0xff`×64, plus a seed with explicit `0x7f000001` and `0xfe000002` limbs). Pin `address_seed_hex`, `owner`, `vault_key` and one salt for it. Have every consumer listed above read the seed from the JSON rather than hard-coding `0x11`. Optionally add a Verus or unit lemma that `fld` equals `LE32 mod p` for all `u32`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
