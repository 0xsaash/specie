# The fold shared library exports consensus C ABI symbols that the C++ tree also defines with different semantics; which one runs depends on ELF preemption and link order, the reverse of what the code comment says

**Severity**: Info
**Impact**: No effect on `specied` today: the node binary links none of the C++ twins and calls none of these symbols. The libraries the node build produces still contain two implementations of `specie_tx_digest`, `specie_sig_verify`, `specie_mint_commitment`, `specie_hash_h2`, `specie_commit` and several `specie_xmss_*`. They disagree on validation and return codes. Any binary that links both, which already includes several node integration tests, silently runs the C++ twin while the source says the Rust one wins. A future node path that links `specie_signer` or `tx_digest_abi.cpp` would get the C++ twin for a symbol believed to be the prover's.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/Cargo.toml:14` (`crate-type = ["cdylib", ...]`) with `prover/validity/src/wallet_abi.rs:64-300` and `prover/validity/src/tx_wire.rs:928-938` (Rust exports re-exported by `libspecie_fold.so`); `node/src/ledger/wallet_abi_shim.cpp:63-140,197-340` (weak and strong C++ twins); `node/src/tx/tx_digest_abi.cpp:16-30` (weak C++ twin); `node/CMakeLists.txt:312-324` (`specie_signer`); `node/test/CMakeLists.txt:446-452,742-748,773-778` (tests linking both); `prover/fold/ci/cdylib_boundary.sh` (export gate)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#node-prover-trust-boundary-and-build-agreement/linked-code-and-abi-agreement/single-implementation-per-abi-symbol` (line 202)
**Violates security property:** `security-properties.md#node-prover-trust-boundary-and-build-agreement/linked-code-and-abi-agreement/single-implementation-per-abi-symbol` (line 202): "every consensus C ABI symbol resolves to one implementation, independent of link order or weak-symbol resolution". This is a fragility. It holds for `specied` today only because the twins are not linked into it.
**In scope of audit?** Yes. The scope includes "the public-input layout the node checks ... (`prover/fold/` and its C ABI)", and the property tree's "Linked code and ABI agreement".

## Description

`libspecie_fold.so` is a Rust `cdylib`, and it depends on the `specie-prover` crate. A cdylib exports every `#[no_mangle] extern "C"` item in its crate graph, so the library the node links exports, besides the fold ABI:
- from `prover/validity/src/tx_wire.rs:929`: `specie_tx_digest`;
- from `prover/validity/src/wallet_abi.rs`: `specie_hash_h2`, `specie_commit`, `specie_mint_commitment` (def:mintcommit), `specie_sig_verify`, `specie_sig_abi_version`, `specie_xmss_keygen/sign/cursor/skip_to/state_save/state_load/free/verify/sig_bytes/height`.

The C++ tree defines the same names:
- `node/src/ledger/wallet_abi_shim.cpp` (library `specie_signer`): `__attribute__((weak))` `specie_hash_h2`, `specie_commit`, `specie_mint_commitment`, `specie_sig_verify`. It also has **strong** `specie_xmss_keygen`, `specie_xmss_sign`, `specie_xmss_skip_to`, `specie_xmss_state_save`, `specie_xmss_state_load`, `specie_xmss_free`, `specie_xmss_sig_bytes`, `specie_xmss_height`.
- `node/src/tx/tx_digest_abi.cpp`: `__attribute__((weak))` `specie_tx_digest`.

The twins are not equivalent:

| Symbol | Rust (`libspecie_fold.so`) | C++ twin |
|---|---|---|
| `specie_tx_digest` | rejects `network_id` not in {1,2,3} (-1); no panic guard | no network-id check; passes `network_id` straight to `Txid` |
| `specie_sig_verify` | non-canonical `msg` or `owner` → `SPECIE_INVALID` (0) | non-canonical `msg` → `RC_ERR` (-1); `owner` canonicality left to `VerifyTxSig` |
| `specie_xmss_sig_bytes` | returns `usize` | returns `uint32_t` |

The source comment at `wallet_abi_shim.cpp:63-64` says "the prover library exports the same symbols, and its strong definitions win in targets that link both". For the shared fold library this is false. Under ELF rules a definition in the executable, weak or strong, preempts a definition in a `DT_NEEDED` shared object, both at static link time and in the dynamic linker's lookup order. With a static `libspecie_prover.a` the result depends on whether the archive member is extracted for some other symbol, which is link-order dependent. The integration tests that link `specie_signer` together with `specie_fold` (`bridge_real_fold_test`, `receipt_after_reorg_real_fold_test`, `bridge_chain_replay_test`, and the target at `node/test/CMakeLists.txt:747`) therefore run the C++ twins of `specie_hash_h2`, `specie_commit`, `specie_mint_commitment` and `specie_sig_verify`.

`specied` links neither `specie_signer` nor `tx_digest_abi.cpp`. No node source includes `chainstate/wallet_abi.h` or `chainstate/bridge_abi.h`. The C++ C-linkage functions it does define (`ledger_abi.cpp`: `specie_ledger_check_block_view`, `specie_realized_fee`, …, `specie_emission`) do not collide with any Rust export. So each symbol has one implementation in the node today. The existing export gate (`prover/fold/ci/cdylib_boundary.sh`, run by `prover-gate.sh:385`) checks only that non-`specie_*` symbols do not leak. It does not check that the exported `specie_*` set is disjoint from C++ definitions, and it does not check that the fold library exports only the fold ABI.

## Attack Scenario and Steps

There is no attack on the current node. The fragile path:
1. A later change links `specie_signer`, or `tx_digest_abi.cpp`, into `specied`. For example, a node-side signing helper, an RPC that computes a tx digest through `specie_tx_digest` "using the prover's implementation", or a check of a lock's mint commitment through `specie_mint_commitment`.
2. The executable's C++ twin preempts the fold library's export. The node now runs the C++ code under a name the author believed bound to the Rust prover. For `specie_tx_digest` it accepts network ids the Rust rejects. For `specie_sig_verify` it returns a different code class on non-canonical input.
3. Any "C++ vs prover" cross-check built on that symbol compares C++ with C++, and a native/circuit divergence in the hashed or verified value would go unseen.

**Attack Requirements and Assumptions:**
- A future build change. Not exploitable now.

## Impact on Users

None today. The guarantee behind "single implementation per ABI symbol" is a naming convention plus the fact that `specied` happens not to link the C++ twins. It is not a checked property, and the one in-tree statement about resolution is wrong.

## Technical Details / Code Analysis

`node/src/ledger/wallet_abi_shim.cpp:63-66`:
```cpp
// These twins are weak: the prover library exports the same symbols, and its strong
// definitions win in targets that link both.
__attribute__((weak)) int32_t specie_hash_h2(const uint8_t x[48], const uint8_t y[48], uint8_t out[48]) {
```
`node/src/ledger/wallet_abi_shim.cpp:128-137` (C++ `specie_sig_verify`: non-canonical msg → `RC_ERR`):
```cpp
  uint32_t msg_w[12];
  if (!RdCanonicalWord(msg, msg_w))
    return RC_ERR;
  return specie::ledger::VerifyTxSig(owner, msg, sig, sig_len) ? RC_OK : RC_INVALID;
```
`prover/validity/src/wallet_abi.rs:291-305` (Rust `specie_sig_verify`: non-canonical → `SPECIE_INVALID`).

`node/src/tx/tx_digest_abi.cpp:16-30` against `prover/validity/src/tx_wire.rs:929-937`. The Rust version does `Network::from_id(network_id)` and returns -1 if the id is unknown. The C++ version does not check.

`node/CMakeLists.txt:267`: `target_link_libraries(specied PRIVATE specie_fold)`. `specie_signer` appears only in `node/test/CMakeLists.txt` and `wallet/walletd/CMakeLists.txt`.

`node/test/CMakeLists.txt:446-452`: `bridge_real_fold_test` links `specie_rpc specie_peerstack specie_signer specie_fold blake3`.

## Reproduction

None run (no toolchain). To confirm: build `bridge_real_fold_test`, then run `nm -C bridge_real_fold_test | grep -E ' [TW] specie_(hash_h2|mint_commitment|sig_verify)'`. Expect `W` definitions in the executable, so the `.so`'s exports are preempted. Run `nm -D --defined-only libspecie_fold.so | grep ' T specie_'`. Expect the wallet and tx exports alongside the fold ABI. As a fault injection, make the C++ `specie_hash_h2` twin return a constant, then run a test that links both and calls `specie_hash_h2`. It observes the C++ constant.

## Recommendations

- Stop exporting the wallet, signature and tx-digest ABI from `libspecie_fold.so`. Gate `wallet_abi` and the `specie_tx_digest` export behind a feature the fold does not enable, or use an explicit export list.
- Extend `cdylib_boundary.sh` to allow only the fold ABI (`specie_verify_*`, `specie_fold_*`, `specie_accept_batch_release_stateless`). Add a link-time check that `specied`'s own C-linkage definitions are disjoint from the library's exports.
- Fix the comment at `wallet_abi_shim.cpp:63-64`, or rename the C++ twins so no binary holds two implementations of one consensus symbol.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
