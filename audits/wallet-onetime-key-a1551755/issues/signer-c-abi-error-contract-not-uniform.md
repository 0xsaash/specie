# The signer C ABI's error contract is not uniform: path derivation aborts instead of returning an error, sign and verify disagree on non-canonical digests, exceptions cross the return-code boundary, and two callers ignore a return code

**Severity**: Info
**Impact**: No current exploit. The wallet stays safe because its callers never pass the inputs that would trigger these behaviours. The library's documented contract ("1 ok, 0 invalid, negative error") does not describe what it actually does. One case, a non-canonical digest, would consume a one-time leaf on a signature the library's own verify then rejects.
**Validation Status**: Plausible
**Location**: `node/src/ledger/wallet_abi_shim.cpp:10,110-126,128-138,197-247`; `node/consensus/wots_wallet.hpp:92-100`; `node/consensus/wallet_abi.hpp:33-41`; `node/src/ledger/word_codec.h:145-147`; `node/consensus/xmss_w24.hpp:103-126`; `wallet/core/src/tx_builder.cpp:171-174`; `wallet/walletd/src/wallet_bridge_plan.cpp:77-82`
**Found by agent:** sub-property-auditor, batch = `security-properties.md` "Signer library correctness as used by the wallet" (child D)
**Violates security property:** `security-properties.md#signer-library-correctness-as-used-by-the-wallet/library-error-signaling-is-total-and-unambiguous`
**In scope of audit?** Yes. This is a hint-quality, verification-gap finding with no adversary path today.

## Description
`specie_wallet.h:5-6` and `wallet_abi_shim.cpp:10` define the contract as "1 ok, 0 invalid request, negative error". `abi.h` defines `SPECIE_SIG_VALID=1`, `SPECIE_SIG_INVALID=0` and `SPECIE_SIG_EINVAL=-1`. Every wallet caller fails closed on anything other than 1 (`!= 1` or `!= SPECIE_SIG_VALID`), which is sound. The library does not always honour the contract, though:

1. **`specie_derive_seed` aborts on invalid input.** It returns `RC_ERR` only for NULL pointers (`wallet_abi_shim.cpp:115-116`). Out-of-range `account ≥ p`, `address_index ≥ p` or `change > 1` reach `SPECIE_ENSURE` in `derive_address_seed` (`wots_wallet.hpp:98-100`), which calls `std::abort()`. All nine wallet callers wrap the call in `!= 1 → throw` handling that can therefore never fire for a range error:
   - `key_manager.cpp:53`, `recovery.cpp:81`
   - `installation_storage.cpp:56`, `installation_recovery.cpp:65`
   - `handoff_request.cpp:42`, `handoff_activation.cpp:182`, `handoff_retirement.cpp:50`
   - `wallet_restore.cpp:38,223`

   Today nothing feeds an out-of-range component: walletd fixes `account = 0` (`main.cpp:100`), `change` is 0 or 1 by construction, and indices stay far below 2^31. An earlier run reached the same conclusion for path injectivity.

2. **Sign and verify disagree on non-canonical digests.**
   - `specie_xmss_sign` reads `msg` with `specie_wallet_abi::word_from_bytes`, which silently reduces each limb mod p (`wallet_abi.hpp:33-41`). It signs the reduced Word and advances the cursor (`wallet_abi_shim.cpp:241`).
   - `specie_sig_verify` rejects any non-canonical `msg` with `RC_ERR` (`:134-136`). Consensus `VerifyXmssSig` reads the raw limbs unreduced (`xmss_verify.cpp:41`).
   - So a non-canonical digest would be signed at a fresh leaf, persisted, then rejected by `verify_signed_leaf`, burning the leaf. Consensus would also reject it, because it computes digits over different limbs.
   - `word_codec.h:145-147` says the opposite: "The vendored wallet ABI word_from_bytes asserts canonicality". It does not.
   - Wallet digests are `specie::tx::Txid` outputs, which are always canonical, so this is unreachable today.

3. **Exceptions and `std::terminate` cross the return-code ABI.**
   - `specie_xmss_keygen` uses `new (std::nothrow)` (`:211`), but the `Bds` constructor allocates about 6 MB of level vectors and spawns threads (`xmss_w24.hpp:103-126,293-308`). `std::bad_alloc` propagates out of an `extern "C"` function.
   - If `std::thread` construction fails part-way through `fill_leaves_parallel`, the `pool` vector is destroyed during unwinding with joinable threads. That calls `std::terminate`, while the already-started threads are still writing into `leaves`.
   - `specie_xmss_sign` can throw `bad_alloc` from `serialize` or `treehash_update`'s `stack.emplace_back` after `leaf_idx` has been incremented (`xmss_w24.hpp:374-383,603-622`). The in-memory handle is then ahead of the durable cursor, with a treehash update missed.
   - None of this weakens one-time-key safety: the in-memory cursor only moves forward, nothing is released, and an abort is a crash at that point. But the documented contract says return codes.

4. **Return codes are ignored.**
   - `TxBuilder::build_bridge_lock` discards `specie_mint_commitment`'s return value and instead tests the output for all-zero (`tx_builder.cpp:171-174`). That works only because both implementations leave `out` untouched on error and `mc` is zero-initialised.
   - `build_bridge_plan` discards it entirely (`wallet_bridge_plan.cpp:77-82`). It is safe only because `build_bridge_lock` already succeeded on the same `chain_id`/`mint_selector`/`dest`/`nonce`.
   - `failure-modes.md` lists "unchecked return code from the commitment function" as a pattern.

## Attack Scenario and Steps
No attacker-driven path today. Each item needs a future caller to pass input that current callers never pass:
- an RPC or file-derived account or index ≥ p (item 1),
- a digest from a non-Txid source (item 2),
- an allocation failure during signing (item 3), or
- a different `specie_mint_commitment` implementation that writes partial output on error (item 4).

**Attack Requirements and Assumptions:**
- A code change or a resource-exhaustion condition. The adversary in the property paragraph cannot trigger any of these through current interfaces.

## Impact on Users
None today. The wallet's safety in these cases depends on undocumented caller discipline rather than on the library contract it was written against.

## Technical Details / Code Analysis
```cpp
// node/src/ledger/wallet_abi_shim.cpp:110-123
int32_t specie_derive_seed(const uint8_t bip39_seed[64], uint32_t account, uint32_t change,
                           uint32_t address_index, uint8_t out_seed[48]) {
  if (!bip39_seed || !out_seed)
    return RC_ERR;
  ...
  const std::array<uint8_t, 48> s = specie_wots::wallet::derive_address_seed(b, account, change, address_index);
// node/consensus/wots_wallet.hpp:98-100
  SPECIE_ENSURE(account < specie_core::KB::P, ...);      // std::abort()
  SPECIE_ENSURE(address_index < specie_core::KB::P, ...);
  SPECIE_ENSURE(change <= 1, ...);
```
```cpp
// node/src/ledger/wallet_abi_shim.cpp:134-137 (verify: rejects non-canonical msg)
  if (!RdCanonicalWord(msg, msg_w)) return RC_ERR;
// node/src/ledger/wallet_abi_shim.cpp:241 (sign: silently reduces msg)
  ... bds->sign(specie_wallet_abi::word_from_bytes(msg)) ...
```

Confirming tests:
- Call `specie_derive_seed(seed, 0, 2, 0, out)` and observe SIGABRT rather than `-1`.
- Call `XmssTree::sign_at(c, msg_with_limb0=0x7F000001, persist, owner)`: `persist` runs, then `SIGNATURE_VERIFICATION_FAILED` is thrown and the cursor has advanced.
- Run `specie_xmss_keygen` under `ulimit -u` set at the current thread count and observe `std::terminate`.
- Use an allocation-failure hook in `Bds::treehash_update` to show an exception escaping `specie_xmss_sign` with `leaf_idx` advanced.

## Reproduction
None (static analysis; no compiler in the audit container).

## Recommendations
- Make `specie_derive_seed` range-check `account`, `change` and `address_index` and return `RC_INVALID` before calling `derive_address_seed`.
- Make `specie_xmss_sign` reject a non-canonical `msg` with `RC_INVALID` before touching the cursor, matching `specie_sig_verify`. Correct the `word_codec.h` comment.
- Wrap every shim body in `try { ... } catch (...) { return RC_ERR; }`, as the Rust side does with `ffi_guard`. Make `fill_leaves_parallel` join already-started threads before rethrowing, or fall back to sequential computation.
- Check `specie_mint_commitment`'s return code at both call sites.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
