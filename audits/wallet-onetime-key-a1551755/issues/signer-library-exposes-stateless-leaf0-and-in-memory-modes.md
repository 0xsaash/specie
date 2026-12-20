# The production signer library still exposes a stateless leaf-0 signer and a silent in-memory bind-once mode (verification gap, no production caller)

**Severity**: Info
**Impact**: No current exploit. The bind-once and write-ahead guarantees hold only because no production caller uses two entry points that bypass them. One new caller (a feature, a CLI tool, a fixture path that ships) would re-sign leaf 0, or release signatures without any durable binding.
**Validation Status**: Plausible
**Location**: `node/src/ledger/wallet_abi_shim.cpp` (`specie_sig_sign`), `wallet/core/include/specie/wallet/specie_wallet.h:42-43`, `wallet/core/src/binding_store.cpp` (`BindOnceSigner::persist_records`, `BindOnceSigner::load`), `wallet/core/src/binding.cpp` (constructor), `wallet/core/src/highwater.cpp` (`highwater_store`)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 20 (Bind-once signer enforces one leaf, one message) and line 33 (Write-ahead durability)
**Violates security property:** `security-properties.md#bind-once-signer-enforces-one-leaf-one-message/all-signing-paths-route-through-the-stateful-bind-once-gate` (and `#write-ahead-durability-commit-before-release/library-level-commit-ordering`)
**In scope of audit?** Yes

## Description
This is a verification-gap and hint-quality finding. Two library-level entry points defeat the properties if anyone calls them; no production code path does today.

1. `specie_sig_sign` ("Stateless sign of msg under leaf 0") is compiled into the `specie_signer` library that walletd links. It is declared in the wallet's public ABI header `specie_wallet.h` with the comment "safe for one spend per address". It signs any message at leaf 0 with no cursor, binding or persistence. A static search of `wallet/`, `node/src` and `node/consensus`, excluding test, mock and testutil code, finds no caller. Its only protection is that nobody calls it.
2. `BindOnceSigner` takes an empty `store_path` as "in-memory". `persist_records` then returns without writing anything, so `reserve()` lets a signature go out with no durable binding. `load()` starts from an empty map. `highwater_store("")` and `persist_wire` with an empty directory are also silent no-ops. walletd always sets `binding_path = <datadir>/bindings.dat` and `highwater_path = <datadir>/keys/highwater` (`wallet/walletd/src/main.cpp:350-351`), so production is not affected. The library refuses only one case, delegated payments, when `store_path_.empty()` (`binding_sign.cpp:94`), which shows the authors know about the hazard.

## Attack Scenario and Steps
No attack exists against the shipped binaries. The hazard: any future production caller of `specie_sig_sign`, or any `BindOnceSigner` built with an empty path (for example a new CLI signing command, an embedded or mobile shell, or a handoff helper that gets a tree provider), would break one-time-key safety without any error.

**Attack Requirements and Assumptions:**
- A code change or a newly shipped front end that uses these entry points. Not exploitable today.

## Impact on Users
None today. This records fragility for future changes and for anyone else who builds on the signer library.

## Technical Details / Code Analysis
`node/src/ledger/wallet_abi_shim.cpp:160-185`:
```cpp
// Stateless sign of msg under leaf 0; out_sig NULL queries the 7192-byte size.
int32_t specie_sig_sign(const uint8_t seed[48], const uint8_t msg[48], uint8_t* out_sig, size_t* out_sig_len) {
  ...
  const specie_xmss::WireSignature ws =
      specie_xmss::sign_wire(sk_seed, kp_tree, 0, specie_wallet_abi::word_from_bytes(msg));
```
`wallet/core/src/binding_store.cpp:402-407` and `:423-426`:
```cpp
void BindOnceSigner::persist_records(...) const {
  if (store_path_.empty())
    return;                 // reserve() then releases sigma with nothing durable
...
void BindOnceSigner::load() {
  map_.clear();
  if (store_path_.empty())
    return;
```

## Reproduction
None. To confirm that production never reaches these entry points, link `specie-walletd` with `-Wl,--trace-symbol=specie_sig_sign`, or `nm` the binary and verify no call site, and add a startup assertion that `binding_path` and `highwater_path` are non-empty.

## Recommendations
Remove `specie_sig_sign` from the shipped signer library and from `specie_wallet.h`, or move it to a test-only target. Make an empty `store_path` a hard error in the production `BindOnceSigner` constructor; give tests a separate in-memory type or an explicit `InMemoryForTests` tag. Make `highwater_store` throw on an empty path.

## Validation Information
