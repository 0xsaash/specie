# Signer ABI symbols have weak C++ definitions and same-named Rust exports with different prototypes; the production wallet is clean only because of its current link set

**Severity**: Info
**Impact**: No current exploit: the release `specie-walletd` and `specie-wallet-cli` resolve every signer, hash and verify symbol to the audited C++ shim. But the shim's verify, hash and commitment functions are deliberately `weak`, and the Rust validity crate exports strong functions under the same C names, some with incompatible prototypes. If any wallet target ever links that crate (as a static library, or through a binary that links both), the wallet's verify-before-release gate silently becomes a different implementation, or the stateful signer calls end up with mismatched argument lists, decided only by link order.
**Validation Status**: Plausible
**Location**: `node/src/ledger/wallet_abi_shim.cpp:63-138`; `prover/validity/src/wallet_abi.rs:64-307`; `prover/validity/Cargo.toml:18`; `prover/fold/specie-fold/Cargo.toml:30`; `cmake/Rust.cmake:54-85`; `node/CMakeLists.txt:316-325`; `wallet/walletd/CMakeLists.txt:68-70`
**Found by agent:** sub-property-auditor, batch = `security-properties.md` "Signer library correctness as used by the wallet" (children C and D)
**Violates security property:** `security-properties.md#signer-library-correctness-as-used-by-the-wallet/production-build-composition-is-exactly-the-audited-code`
**In scope of audit?** Yes. The sub-property names "weak/strong duplicate definitions resolved by link order" explicitly. This is a fragility finding: no shipped binary is affected today.

## Description
The wallet signs and verifies only through the C ABI in `wallet/core/include/specie/wallet/specie_wallet.h`. In the production build, `specie_signer` (`node/src/ledger/wallet_abi_shim.cpp`, `wots_verify.cpp`, `xmss_verify.cpp`) implements that ABI.

Four of the shim's definitions are `__attribute__((weak))`. The comment above them states that another library is meant to override them:

```cpp
// node/src/ledger/wallet_abi_shim.cpp:63-65
// These twins are weak: the prover library exports the same symbols, and its strong
// definitions win in targets that link both.
__attribute__((weak)) int32_t specie_hash_h2(const uint8_t x[48], const uint8_t y[48], uint8_t out[48]) {
```

The four weak symbols are `specie_hash_h2` (line 65), `specie_commit` (76), `specie_mint_commitment` (92) and `specie_sig_verify` (128). `specie_sig_verify` is the one function the wallet's verify-before-release gate calls (`wallet/core/src/signer.cpp:224`).

The Rust validity crate (`prover/validity/src/wallet_abi.rs`, `crate-type = ["lib", "cdylib", "staticlib"]`) exports strong `#[no_mangle]` functions under the same names:
- The four above: `specie_hash_h2` :234, `specie_commit` :250, `specie_mint_commitment` :268, `specie_sig_verify` :292.
- The whole stateful signer surface, all with prototypes or return conventions that differ from the C++ header:

| Symbol | C++ shim / `specie_wallet.h` | Rust `wallet_abi.rs` |
|---|---|---|
| `specie_xmss_keygen` | `(seed[48], out_owner[48], void** out_handle)`; derives `sk_seed`/`kp_tree` from the address seed | `(sk_seed, kp_tree, out_root, out_handle)`: four arguments, caller supplies the already-expanded secrets |
| `specie_xmss_sign` | `(handle, msg, out_sig, size_t* out_sig_len)`; NULL `out_sig` queries the size | `(handle, msg, out_sig, usize out_sig_len)`: length by value, no size query |
| `specie_xmss_cursor` | returns `int64_t` cursor | returns `i32` status and writes `*out_leaf`, `*out_remaining` |
| `specie_xmss_sig_bytes` | returns `uint32_t` | returns `usize` |
| `specie_xmss_skip_to`, `_state_save`, `_state_load`, `_free`, `_height` | strong | strong, near-compatible, different error codes (e.g. malformed state: C++ `-1`, Rust `0`) |

Today no production wallet target links the Rust crate:
- `specie_prover` (the Rust staticlib) is defined only under `if(BUILD_TESTING)` (`cmake/Rust.cmake:54-85`). The only target that links it is `derust_equivalence_test` (`node/test/CMakeLists.txt:680`), which does not link `specie_signer`.
- `specie_walletd` links `walletcore specie_rpc specie_libevent specie_signer specie_translation_shim` (`wallet/walletd/CMakeLists.txt:68-70`). Neither `specie_prover` nor `specie_fold` is in that set.
- `specie_fold` (cdylib) depends on the `specie-prover` crate (`prover/fold/specie-fold/Cargo.toml:30`), so it probably re-exports these `#[no_mangle]` symbols. Only `specied` and node tests link it, never the wallet.

So the property holds today only because of the current link set. Nothing in the build enforces it:
- No check fails the build if a wallet target gains `specie_prover` or `specie_fold`.
- The weak attribute exists specifically so that such a link silently replaces `specie_sig_verify`.
- The comment documents a configuration ("targets that link both") that no current target has. The mechanism is latent.

## Attack Scenario and Steps
There is no attacker-driven path. The risk is a build-composition change:
1. A wallet target is made to link the Rust validity library, for example to reuse its fold or proof verification, or a packaging step links `libspecie_prover.a` into a combined binary.
2. `specie_sig_verify` resolves to the Rust strong definition with no warning. Verify-before-release is now a different implementation from the consensus `VerifyTxSig` that the parity argument relies on. Today the two agree on every wallet-produced signature, but nothing keeps them in lockstep.
3. For the strong-versus-strong `specie_xmss_*` symbols, the result depends on which archive members are pulled:
   - If both objects are pulled, the link fails with duplicate definitions (the benign outcome).
   - If only the Rust member that defines `specie_xmss_keygen` is pulled first, `XmssTree` calls a four-argument function with three arguments. The `out_handle` slot is read from an indeterminate register, and the "seed" is treated as an already-expanded `sk_seed` with garbage `kp_tree`. That is memory corruption inside keygen.

**Attack Requirements and Assumptions:**
- Requires a build change, not an attacker. It is realistic only as a maintenance or packaging mistake.

## Impact on Users
None today. The danger is that a later change silently swaps the implementation behind the wallet's last safety gate, or breaks the signer's calling convention.

## Technical Details / Code Analysis
- `wallet/core/src/signer.cpp:214-226`: `verify_signed_leaf` calls `specie_sig_verify` and nothing else.
- `node/src/ledger/wallet_abi_shim.cpp:128-138`: the weak `specie_sig_verify` → `specie::ledger::VerifyTxSig` → `VerifyXmssSig`. This is the same function the node's `VerifyTxSignaturesWithDomain` calls (`node/src/tx/transaction.cpp:472-481`).
- `prover/validity/src/wallet_abi.rs:290-307`: the strong Rust `specie_sig_verify` → `xmss_sig::verify`, a separate implementation.
- `xmss_verify.cpp` and `wots_verify.cpp` are also compiled into both `specie_tx` (`node/CMakeLists.txt:55-69`) and `specie_signer` (`:316-325`), and both archives reach `specie-walletd`. Today the copies are identical: same sources, same directory-scoped `COMPILE_OPTIONS "-w;-UNDEBUG"`, no differing definitions. That duplicate is benign, but it is a second instance of "which copy wins depends on archive order".

Confirming checks (no toolchain in this container):
- `nm -C build/wallet/walletd/specie-walletd | grep -E ' [WwTt] specie_(sig_verify|hash_h2|commit|xmss_keygen)'` should show the shim's (weak, `W`) definitions only.
- `nm -D prover/fold/target/release/libspecie_fold.so | grep specie_xmss_` shows whether the cdylib re-exports the Rust signer symbols.
- Fault injection: add `specie_prover` to `target_link_libraries(specie_walletd ...)`, build, and run `walletd_sign_gate_test`. Observe which `specie_sig_verify` is bound (`nm`, or a breakpoint) and whether `specie_xmss_keygen` links or fails.

## Reproduction
None (static analysis; no compiler in the audit container). The `nm` and link-injection commands above would confirm it.

## Recommendations
- Remove `__attribute__((weak))` from the shim. The wallet should never accept a link-order substitute for `specie_sig_verify`.
- Rename the Rust exports (for example `specie_rs_*`), or stop exporting the `specie_xmss_*` and `specie_sig_verify` C ABI from the validity crate, so the two ABIs cannot collide.
- Add a CI link check that `specie-walletd` and `specie-wallet-cli` have exactly one definition of each `specie_*` signer symbol, coming from `wallet_abi_shim.o`, and that neither links `specie_prover` or `specie_fold`.
- Drop the duplicate compilation of `xmss_verify.cpp` and `wots_verify.cpp` into `specie_signer`, and link `specie_tx` instead.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
