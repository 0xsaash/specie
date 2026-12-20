# Unspecified bare-WOTS key expansion reuses the XMSS leaf-i chain-0 secrets

**Severity**: Info
**Impact**: Shipped code never calls it, so there is no impact today. If any build or tool signs with the header's bare-WOTS helper, every chain that signs digit 0 publishes the chain-0 secret start of XMSS leaf `i` of the same address, a WOTS+ secret the wallet has not used yet.
**Validation Status**: Plausible
**Location**: `node/consensus/wots_wallet.hpp:71-89, 148-160`; `node/consensus/xmss_w24.hpp:65-75`; `prover/validity/src/wallet_kdf.rs:109-121, 194-205`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#key-derivation-and-domain-separation` (children: BIP39, path injectivity, per-address expansion, storage keys)
**Violates security property:** `security-properties.md#key-derivation-and-domain-separation/per-address-key-expansion-is-domain-separated`
**In scope of audit?** Yes

## Description

The wallet spec (`docs/spec/specie-wallet-spec.tex` §Address seed to key material, lines 210-225; `#ws-def-keyexpand`) defines one key expansion per address:

- `sk_seed = h2(base, dw(DOM_WSK))`
- `sk_ℓ[i] = h2(sk_seed, [ℓ, i, 0^10])` for leaf `ℓ` and chain `i < 133`

`node/consensus/wots_wallet.hpp` also has a second expansion that the spec does not define. It is a "bare WOTS" single-leaf keypair used by `keypair_from_seed` and `sign_from_seed`:

- `sk_seed = h2(base, dw(DOM_WSK))` (the same value)
- `sk[i] = h2(sk_seed, [i, 0^11])`

The XMSS leaf secret for leaf `ℓ = i`, chain 0 is `h2(sk_seed, [i, 0, 0^10]) = h2(sk_seed, [i, 0^11])`. That is exactly the preimage of the bare chain `i`. So for every `i` in `0..132`, **bare chain i's secret start equals XMSS leaf i's chain-0 secret start**. The two derivations share an h2 preimage, which sub-property C rules out ("no derivation aliases another"). No domain tag or index layout tells them apart.

The Rust reference (`prover/validity/src/wallet_kdf.rs:expand_seed`) has the same construction. Its tests use it (`seed_to_sign_verify_roundtrip_w24`), so the alias is part of the reference model and not a one-off in the C++ header.

## Attack Scenario and Steps

No production path reaches this today. I checked every user of `expand_seed`, `keypair_from_seed` and `sign_from_seed` in the tree. The only callers are the Rust unit tests. `node/src/ledger/wallet_abi_shim.cpp` and `wallet/walletd/src/wallet_recovery_native.cpp` call only `derive_address_seed` and `expand_seed_xmss`, and the signer ABI exports no bare-WOTS sign. If any build, tool or future ABI entry point does sign with the helper:

1. The wallet (or a tool linked against `wots_wallet.hpp`) calls `sign_from_seed(address_seed, dig)` for some address. The signature reveals, for each chain `i`, the chain value at step `digit_i` under the bare tweak `(chain=i, kp_bare)`.
2. For each chain whose message digit is 0 (about a quarter of the 128 message chains, plus any zero checksum digits), the revealed value is `sk[i]` itself, the raw chain start.
3. That value is the chain-0 secret of XMSS leaf `i` of the same address. `kp_seed(i)` is public: it is derived from `kp_tree`, which every XMSS signature carries. So the observer can compute every chain-0 value of leaf `i`, including leaves the cursor has not reached.
4. When the wallet later signs at XMSS leaf `i`, chain 0 gives no protection. A forger now needs to beat only the other 132 chains. WOTS+ security assumes that chain secrets are independent across leaves and uses, and that assumption no longer holds.

**Attack Requirements and Assumptions:**
- Some code path must sign with the bare-WOTS helper for an address that also has an XMSS tree. No shipped production path does this.
- The attacker only needs to observe the bare signature (on chain or in any log or output).

## Impact on Users

None in the shipped wallet. The risk is fragility. A public, documented helper in the consensus header directory derives secrets that collide with live XMSS leaf secrets. One call from a future tool, test harness promoted to production, or alternate ABI would leak one-time key material for the first 133 leaves of an address. Those leaves are in the normal band, which ordinary sends use first.

## Technical Details / Code Analysis

`node/consensus/wots_wallet.hpp:71-80` (bare expansion):
```cpp
inline void expand_seed(const std::array<uint8_t, 48>& address_seed, std::array<W12, CHAINS>& sk, KpSeed& kp) {
  W12 base = bytes_to_field_word(address_seed);
  W12 sk_seed = h2(base, dom_word(DOM_WSK));
  for (int i = 0; i < CHAINS; i++)
    sk[i] = h2(sk_seed, W12{(uint32_t)i, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0});
  ...
```

`node/consensus/wots_wallet.hpp:82-89` (XMSS expansion, same `sk_seed`):
```cpp
inline void expand_seed_xmss(const std::array<uint8_t, 48>& address_seed, W12& sk_seed, specie_xmss::KpSeed& kp_tree) {
  W12 base = bytes_to_field_word(address_seed);
  sk_seed = h2(base, dom_word(DOM_WSK));
```

`node/consensus/xmss_w24.hpp:65-75` (per-leaf chain secrets):
```cpp
// WOTS chain secrets for a leaf: sk[i] = h2(sk_seed, [leaf, i, 0...]).
inline std::array<W12, CHAINS> wots_sk(const W12& sk_seed, uint32_t leaf) {
  ...
    idx[0] = leaf % specie_core::KB::P;
    idx[1] = static_cast<uint32_t>(i);
    sk[i] = h2(sk_seed, idx);
```

With `leaf = i` and chain `0`, `idx = [i, 0, 0, ...]`, which is the bare word `[i, 0, ...]`. The first arguments (`sk_seed`) are also equal, so the h2 inputs are identical.

`node/consensus/wots_wallet.hpp:148-160` exposes `keypair_from_seed` and `sign_from_seed` as inline public functions with no "test only" marker.

The spec defines neither a bare expansion nor a domain tag for one. The security document's argument (`#sp-sk-seed-independence`) assumes that every derivation from `sk_seed` uses a distinct input.

## Reproduction

None (static). To confirm, compute in any build with the header: `expand_seed(a, sk, kp)` and `specie_xmss::wots_sk(sk_seed_from_expand_seed_xmss(a), 5)[0]`, then check `sk[5] == wots_sk(..., 5)[0]`. A one-line assertion in `node/test/consensus/reference/check_wallet_kats.cpp` would show the equality for every `i < 133`.

## Recommendations

Remove `expand_seed`, `keypair_from_seed` and `sign_from_seed` from `wots_wallet.hpp` and `wallet_kdf.rs`, or move them to test-only code. If a bare single-leaf key is ever needed, derive it under its own domain tag (for example `h2(base, dw(DOM_WSK_BARE))`), never from the XMSS `sk_seed` with an index word that overlaps `[ℓ, i, 0^10]`. Add a check that the bare and XMSS secrets differ to the KAT harness.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
