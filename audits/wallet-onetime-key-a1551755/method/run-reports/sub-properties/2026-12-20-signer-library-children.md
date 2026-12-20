# Sub-property Audit Run: Signer library correctness — verify parity, keygen determinism, build composition, error signaling

**Batch**: `security-properties.md` children of "Signer library correctness as used by the wallet" (lines 214, 215, 216, 218)

**Items audited**:
- A (Verify has consensus parity): the argument closes.
  - The wallet's only verify call is `verify_signed_leaf` (`wallet/core/src/signer.cpp:214-226`). In production it resolves to the C++ shim's `specie_sig_verify`, which calls `specie::ledger::VerifyTxSig` / `VerifyXmssSig`. That is the same function the node's `VerifyTxSignaturesWithDomain` calls (`node/src/tx/transaction.cpp:472-481`).
  - The message it checks is the node's own `specie::tx::Txid` (`node_tx.cpp:150-171`), under the same `domain_limbs`.
  - The shim adds exactly one stricter check (non-canonical `msg` → `RC_ERR`). That check is unreachable for Txid outputs.
  - The leaf-offset and size checks only add rejections.
  - No new issue. Link-order fragility of the weak `specie_sig_verify` is filed under C.
- B (Keygen and tree construction are deterministic): the argument closes for production (mainnet) builds.
  - Both root paths, `keygen()` via `specie_sig_keygen` and the `Bds` constructor via `build_levels` with `specie_xmss_keygen`, run the same pure integer algorithm. Parallel leaf filling writes disjoint slots; all words are zero-initialised.
  - Handoff recomputes and compares every adopted root (`key_manager.cpp:146-163`).
  - Restore and recovery recompute roots from the seed.
  - The only non-determinism is the test tree cache (unverified cached state), which is honoured on testnet and regtest. That is already filed as `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf`. Not re-filed.
- C (Production build composition is exactly the audited code): the argument closes for the current production link set; fragility filed as `signer-abi-weak-verify-and-incompatible-rust-duplicates` (Info).
  - `specie-walletd` and `specie-wallet-cli` link `walletcore`, `specie_rpc` (+ closure), `specie_libevent`, `specie_signer` and `specie_translation_shim`.
  - Mocks (`specie_mocks`) and the Rust `specie_prover` exist only under `BUILD_TESTING` and are linked only into tests.
  - No `testutil/` header is included by production code.
  - The digester is wired to `node_digest`, and the chain client is `RealChainClient`.
  - Wallet code has no fault-injection hooks.
  - The shim's `specie_sig_verify`, `specie_hash_h2`, `specie_commit` and `specie_mint_commitment` are weak. The Rust validity crate exports strong same-named symbols, including `specie_xmss_*` with incompatible prototypes. Nothing in the build prevents a future wallet link from picking them up.
- D (Library error signaling is total and unambiguous): the argument closes for one-time-key safety, with contract gaps filed as `signer-c-abi-error-contract-not-uniform` (Info).
  - Every wallet caller fails closed on anything other than 1.
  - Every reachable `SPECIE_ENSURE` in the signer is pre-guarded by an ABI range check, except `specie_derive_seed`. That function aborts on out-of-range path components, but they are not adversary-reachable.
  - Exceptions and aborts only ever leave the in-memory cursor ahead of the durable cursor, with nothing released.
  - Gaps: the abort instead of an error code; sign reduces a non-canonical digest while verify rejects it; `bad_alloc` and `std::terminate` escape the return-code ABI; two callers ignore `specie_mint_commitment`'s return code.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Wallet verify calls the consensus verify function itself (same compiled source, same parse)`. Holds (shim → `VerifyTxSig`).
- Inside A: `The message the wallet verifies is the consensus digest under the same signing-domain limbs`. Holds (`node_digest` = `Txid(network, height_where_fork_applies(fork))`, and `domain_limbs(n, h)` = `(n, fork_id_at(h))`).
- Inside A: `The owner the wallet verifies against equals the input owner consensus checks`. Holds: `locate_owner(in.coin.owner)` finds (c, i) in the same `roots_`/`change_roots_` map that `owner_for` (`wallet_signer_setup.cpp:192-200`) returns from.
- Inside A: `Wallet verify is not lenient where consensus is strict`. Holds. The shim is strictly stronger: it rejects a non-canonical msg, checks the leaf at offset 7172 and the exact size.
- Inside A: `Native verify and circuit (Rust) verify agree on wallet-produced signatures`. Holds for honestly produced signatures: every field is a canonical hash output and leaf < 2^16. The two differ only in how they treat a non-canonical owner (both reject).
- Inside B: `The two production root computations (keygen() and the Bds constructor) are the same function of (sk_seed, kp_tree)`. Holds.
- Inside B: `Parallel leaf generation is deterministic`. Holds (disjoint writes, pure functions, constant tables only).
- Inside B: `Adopted or transferred roots are re-derived, not trusted`. Holds for handoff. Keychain roots are MAC'd and were produced by keygen.
- Inside B: `Test tree cache cannot alter roots in production`. Holds on mainnet only (`main.cpp:294-302` unsets the variable). Testnet gap is the existing issue.
- Inside C: `No mock, test helper or alternate digest or chain client in production targets`. Holds.
- Inside C: `Exactly one definition of each signer ABI symbol in production binaries`. Holds today, but by link set only. Filed (Info).
- Inside C: `Same-source duplicate compilation (xmss_verify.cpp/wots_verify.cpp in specie_tx and specie_signer) is byte-identical`. Holds: same sources, same directory-scoped options, no differing defines. Noted in the C issue.
- Inside C: `Global test-build macros do not reach wallet code paths`. Holds. `SPECIE_TEST_SEAMS` (added globally when `BUILD_TESTING=ON`) is used only in node chainstate and ledger code, not in wallet or `specie::tx` code.
- Inside D: `Callers use one return-code convention`. Holds, except the two ignored `specie_mint_commitment` returns. Filed.
- Inside D: `Invalid input yields an error, not an abort`. Gap for `specie_derive_seed`. Filed (Info; unreachable).
- Inside D: `Sign and verify accept the same message domain`. Gap: sign reduces mod p, verify rejects. Filed (Info; unreachable).
- Inside D: `Exceptions or aborts mid-sign leave state no worse than a crash`. Holds for one-time-key safety. The in-memory cursor only moves forward, no signature is released before persist plus verify, and the durable binding forces a same-digest re-sign at the same leaf after restart.

**Context loaded**:
- Code (signer library):
  - `node/src/ledger/{wallet_abi_shim.cpp, sig_scheme.h, xmss_verify.{h,cpp}, wots_verify.cpp, word_codec.h}`
  - `node/consensus/{xmss_w24.hpp (all), wallet_abi.hpp, wots_wallet.hpp (expand/derive), poseidon2_w24.hpp (permute/hash), koalabear.hpp (KB), signing_domain.hpp}`
- Code (node consensus): `node/src/tx/transaction.cpp` (`Commitment`, `TxidWithDomain`, `VerifyTxSignatures*`).
- Code (Rust): `prover/validity/src/{wallet_abi.rs, xmss_sig.rs}`.
- Code (wallet core): `wallet/core/src/{xmss_tree.cpp, signer.cpp, tx_sign.cpp, binding.cpp (expected_owner), binding_sign.cpp (sign_reserved), key_manager.cpp (tree_for, generate, adopt_handoff_addresses, locate), key_manager_store.cpp (read_tree, persist_tree_state), kdf_derive.cpp, tx_builder.cpp (bridge lock)}` and `include/specie/wallet/{specie_wallet.h, abi.h, xmss_tree.h, tx_sign.h}`.
- Code (walletd): `wallet/walletd/src/{node_tx.{hpp,cpp}, wallet_signer_setup.cpp, wallet_bridge_plan.cpp, main.cpp (switches, digest wiring)}` and all nine `specie_derive_seed` call sites.
- Code (mocks): `wallet/core/mock/*` (definitions only).
- Build: `CMakeLists.txt`, `node/CMakeLists.txt`, `wallet/core/CMakeLists.txt`, `wallet/walletd/CMakeLists.txt`, `cmake/Rust.cmake`, the relevant `node/test/CMakeLists.txt` lines, the Cargo crate types and the specie-fold dependency, `ci/release.sh` (no binary packaging defined).
- Spec (`spec-statements.md`):
  - `#ws-sig-verify-parity` ("exact consensus accept/reject parity")
  - `#ws-signer-abi-contract-table`
  - `#ws-sig-sign-stateless-forbidden`
  - `#cs-def-wots-owner-tree`, `#cs-def-wots-chain-leaf-node`, `#cs-def-wots-verification`, `#cs-def-wots-deterministic-delegation`
  - `#bx-band3-subtree-cache-verify` (checked: not implemented, so there is no partial-tree rebuild path)
- Failure modes (`failure-modes.md`): lines 99-115 (test, mock or duplicate signer, weak/strong, global test macro, crash hooks, duplicate archives, assertions), 302-309 (non-canonical Word abort, unchecked commitment return), 328-341 (verify-before-release, parity, nondeterministic tree, BDS advancement), 352 (out-of-range path abort), 378 (exception mid-reservation).
- Prior research: `runs/sub-properties/2026-12-20-format-versioning-and-signature-leaf.md` (D, signature leaf), `2026-12-20-key-derivation-bip39-path-expansion-storage-keys.md` (path abort), and the existing issues `test-switches-…`, `signer-library-exposes-stateless-leaf0-and-in-memory-modes`, `demo-seed-…`. I re-derived every step from code.

**Argument summary**:

### A. Verify has consensus parity
Claim (strongest reading): for every (owner O, digest D, signature S) the wallet could submit, `verify_signed_leaf(O, D, leaf, S)` succeeds iff the node's per-input check `VerifyTxSig(in.owner, txid, in.sig)` accepts with `in.owner = O` and `txid = D`, at every inclusion height in the tx's signing epoch. "Meaningful" also requires that D really is consensus `txid(tx)` and O really is `in.owner`.

1. **Same function.**
   - `verify_signed_leaf` → `specie_sig_verify` (`signer.cpp:224`), the only `specie_sig_verify` call in wallet code (grep of `wallet/`).
   - In `specie-walletd`, the symbol is the shim's weak definition (`wallet_abi_shim.cpp:128-138`). No other definition is in the link closure: `specie_prover` and `specie_mocks` are test-only, and `specie_fold` is not linked into the wallet.
   - The shim returns `VerifyTxSig(owner, msg, sig, len) ? 1 : 0` (`sig_scheme.h:21-23`) → `VerifyXmssSig` (`xmss_verify.cpp`). VerifyXmssSig:
     - requires exactly 7192 bytes,
     - parses strictly with `specie_xmss::deserialize` (canonical limbs, `leaf_index < 2^16`, exact length),
     - computes `message_digits(raw msg)`,
     - checks `verify_wire(raw owner, s, digits)`.
   - Consensus `VerifyTxSignaturesWithDomain` calls the same `VerifyTxSig` per input (`transaction.cpp:477`). That covers the mempool (`mempool.cpp:216,449`) and blocks (`VerifyBlockBodySignatures`).
2. **Same digest.**
   - `ctx.digest = node_digest` (`main.cpp:341`). It is used by `sign_tx` (`wallet_spend.cpp:146`), recovery (`:188`), replay (`wallet_replay.cpp:167`) and recovery review.
   - `node_digest` maps the wallet Tx through `to_node_tx` and calls `specie::tx::Txid(nt, network_id, height_where_fork_applies(network, fork))`.
   - `Txid` uses `domain_limbs(n, h) = (n, fork_id_at(h))`. `height_where_fork_applies` returns the activation height of that fork id, so the limbs equal `(network_id, fork_id)`. That is the domain consensus uses at any inclusion height in that fork's epoch. Whether the epoch is still valid at inclusion is the signing-domain sub-property, not this one.
3. **Same owner.**
   - `sign_tx` locates each input's `(change, index)` by matching `in.coin.owner` in `KeyManager::roots_`/`change_roots_` (`key_manager.cpp:237-245`).
   - `sign_reserved` verifies against `expected_owner(p)`, which in walletd is `owner_for` = `allocated_roots(change)[index]`, the same maps (`wallet_signer_setup.cpp:192-200`). The fallback, when the address is not yet allocated locally, is a fresh `owner_root_for_seed`.
   - So `O == in.coin.owner`, the owner that consensus checks.
4. **Differences.**
   - (a) The shim rejects a non-canonical `msg` (`RdCanonicalWord`). Consensus reads it raw. A Txid is a Poseidon2 output: `KB::add`/`mul` keep every limb < p, so this never fires.
   - (b) `verify_signed_leaf` also requires exactly 7192 bytes and that the leaf u32 at 7172 equals the reserved leaf. Both are pure restrictions.
   - (c) Owner canonicality: neither side checks it. A non-canonical O can never equal a computed root, so both reject.

   Hence wallet-accept ⊆ consensus-accept, with equality on every reachable input.
5. **Circuit parity** (informative; consensus is also enforced by proofs). Rust `xmss_sig::deserialize` and `verify` impose the same parse (canonical limbs, leaf < 2^16, exact length) and the same fold. Wallet signatures are honestly generated with canonical fields, so the circuit accepts what native accepts.
6. **Failure-mode cross-check.**
   - Line 334, "different implementation / weak symbol overridden / lenient parse": the same function is used and the parse is strict. Weak override is not possible in the current link set, but is possible by construction. Filed under C.
   - `specie_wots_verify`, the bare-WOTS 6404-byte verifier that would never accept an XMSS signature, has no wallet caller.

Confirming test: in `walletd_sign_gate_test`, sign a payment, then call `specie::tx::VerifyTxSignatures(node_tx, net, tip+1)` on the serialized wire and assert it accepts. Flip one bit of the auth path, the leaf index or the digest, and assert that both `verify_signed_leaf` and `VerifyTxSignatures` reject. `check_replay_wire` (`node_tx.cpp:173-184`) already runs the consensus check on cached wires.

### B. Keygen and tree construction are deterministic
Claim: for a given address seed, every root the wallet computes or accepts is bit-identical across first keygen, unlock/reload, restore, recovery scan and handoff. It does not depend on thread count, platform or memory contents.

1. **Expansion.** `expand_seed_xmss` (`wots_wallet.hpp:83-89`): `base = bytes_to_field_word(seed)` (explicit LE, reduced mod p), then `sk_seed = h2(base, DOM_WSK)` and `kp_tree = h2(base, DOM_WKP)[0:4]`. Pure.
2. **Leaves.** `wots_leaf_pk(sk_seed, kp, i)`: `wots_sk` and `wots_kp_for_leaf` build zero-initialised `W12 idx{}`/`seed{}`, then chain and compress. `permute24` uses `static const` round constants and `uint64` modular multiplication. Pure and thread-safe.
3. **Parallelism.** `fill_leaves_parallel` (`xmss_w24.hpp:103-126`) splits `[0,n)` into disjoint chunks. Each thread writes only `leaves[i]` for its own i, and all are joined before use. `hardware_concurrency` changes only the partition. Captured references (`leaves`, `sk_seed`, `kp`) outlive the joins.
4. **Two root computations, same function.**
   - `keygen()` (`:129-143`) folds the levels with `tree_node(level[2i], level[2i+1], kp, ht, i)`. `specie_sig_keygen` uses it (via `owner_root_for_seed`) for `KeyManager::generate`/`change_root_for`, recovery `derive_owner_uncached` (`recovery.cpp:78-84`) and the handoff check (`key_manager.cpp:157`).
   - `build_levels()` (`:293-308`) uses the identical fold, and `Bds` takes `root = levels[h][0]`. `specie_xmss_keygen` uses it, via `XmssTree(seed)`, for `load_tree` creating a missing tree (`key_manager.cpp:62-76`).
   - `k` (BDS traversal) does not affect the root.
5. **Accepted roots are re-derived.**
   - Handoff: `adopt_handoff_addresses` recomputes `keygen_owner(seed_for(branch, index))` for every transferred root and throws on mismatch (`key_manager.cpp:146-163`). Trees on the receiver are rebuilt from the seed (`load_tree` → `XmssTree(seed)`) and fenced with `apply_leaf_fence` (`handoff_activation.cpp:110`). They are not imported.
   - Keychain roots are loaded MAC'd from disk and were written by `generate` from keygen.
   - Restore regenerates them.
   - Tree states loaded from disk are AEAD- and MAC-bound to (seed fingerprint, change, index) (`key_manager_store.cpp:60-97`). Their embedded root is never trusted for verify: `expected_owner` comes from the keychain map or a fresh keygen.
6. **No alternative partial-tree path.** The Band-3 subtree-cache rebuild (`#bx-band3-subtree-cache-verify`) is not implemented (a grep of wallet and signer code for "subtree" finds nothing).
7. **Gap.** On testnet and regtest only, `SPECIE_TEST_TREE_CACHE` makes both `XmssTree(seed)` and `owner_root_for_seed` take state from any file whose name ends in `sha256(seed)`, with no check that its root equals keygen (`xmss_tree.cpp:59-103`). Covered by existing issue `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf`. On mainnet `main.cpp:294-302` unsets it.

Confirming test: for a fixed seed, assert `specie_sig_keygen(seed) == specie_xmss_root(specie_xmss_keygen(seed))` with `taskset -c 0` and with all cores, on x86-64 and aarch64, and against `conformance/wallet_kats.json` roots.

### C. Production build composition is exactly the audited code
Claim: `specie-walletd` and `specie-wallet-cli` built per the documented release recipe (`-DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=OFF`) contain exactly one definition of each signer ABI, digest and chain-client symbol, namely the audited one. They contain no mocks, test signing helpers or armed fault hooks, and no weak/strong pair is resolved by link order.

1. **Link closure.**
   - `specie-walletd`/`specie-wallet-cli` link `specie_walletd`. `specie_walletd` links PUBLIC `walletcore specie_rpc specie_libevent specie_signer specie_translation_shim` (`wallet/walletd/CMakeLists.txt:68-82`).
   - `specie_rpc` → `specie_chainstate specie_peerstack specie_node specie_anchor` → `specie_consensus specie_storage specie_ledger specie_tx specie_sync specie_mempool`.
   - No `specie_prover` (defined only `if(BUILD_TESTING)`, `cmake/Rust.cmake:54-85`), no `specie_fold` (linked only by `specied` and node tests), no `specie_mocks` (`wallet/core/CMakeLists.txt:76-80`, test-only).
2. **Symbol inventory.**
   - Every `specie_*` wallet ABI function is defined in `wallet_abi_shim.cpp` and nowhere else in the closure. Checked by grep of `node/src`, `wallet/core/src` and `wallet/walletd/src` for definitions.
   - `specie_engine_lookup` is declared but defined only in the mock and never called by production code (`abi.h` comment, grep).
   - Weak: `specie_hash_h2`, `specie_commit`, `specie_mint_commitment`, `specie_sig_verify`. With no strong twin in the closure they resolve to the shim.
3. **Digest and chain client.** `ctx.digest = node_digest` (consensus Txid). `mock::digest_tx` is used only by tests. The chain client is `RealChainClient` (`real_chain_client.cpp`); `MockChainClient` is only in `specie_mocks`.
4. **Test helpers.** `include/specie/wallet/testutil/tx_sign_rawleaf.h` (raw leaf-0 signing) is not included by any production TU (grep). The stateless `specie_sig_sign` is exported but has no production caller; that is the existing issue `signer-library-exposes-stateless-leaf0-and-in-memory-modes`.
5. **Fault hooks and seams.**
   - `crash_inject.cpp` is compiled empty unless `SPECIE_CRASH_INJECT`, which only the `*_inject` test twins define.
   - `SPECIE_TEST_SEAMS` is added globally when `BUILD_TESTING=ON` (`CMakeLists.txt:37-40`). Its uses are confined to node chainstate, ledger and registry code (`coin_state.cpp`, `bridge_state.*`, `node_context.*`, `registry_tree.hpp`), not wallet or `specie::tx` code.
   - Wallet code's only switches are the two environment variables (existing issues) and the demo seed (existing issue).
6. **Assertions.** `add_compile_options(-UNDEBUG)` is applied before `add_subdirectory(wallet/*)`, and `poseidon2_w24.hpp` `#error`s under NDEBUG. Wallet code uses no `assert()`; safety checks are `SPECIE_ENSURE` (always on) or exceptions.
7. **Gaps (filed, Info: `signer-abi-weak-verify-and-incompatible-rust-duplicates`).**
   - (i) The weak attribute on `specie_sig_verify` and three others is designed for a strong Rust override "in targets that link both". Nothing prevents a wallet target from becoming such a target.
   - (ii) The Rust crate exports strong `specie_xmss_keygen`/`_sign`/`_cursor`/`_sig_bytes` with prototypes incompatible with `specie_wallet.h`.
   - (iii) `xmss_verify.cpp` and `wots_verify.cpp` are compiled into two archives that both reach walletd. They are identical today.
   - Nothing in CI asserts single-definition composition of the wallet binaries.

Confirming check: `nm -C specie-walletd | grep ' specie_'` on a release build, plus a link-injection test (add `specie_prover` to `specie_walletd`).

### D. Library error signaling is total and unambiguous
Claim: each signer ABI call either succeeds or returns a defined non-1 code for every invalid input, without aborting. Any exception or abort that does occur leaves durable state no worse than a crash at that point (no released signature without a persisted advance, no cursor regression). All wallet callers read the codes the same way.

1. **Caller convention.** Every wallet call compares `!= 1` / `!= SPECIE_SIG_VALID`, or `== SPECIE_SIG_VALID` for success (grep of `wallet/core/src` and `wallet/walletd/src`). That covers both `0` and negative results, so callers fail closed whatever the library returns.
   - `specie_xmss_cursor` (int64) is checked `< 0` (`xmss_tree.cpp:136-139`).
   - Exceptions to the convention: `specie_mint_commitment` in `tx_builder.cpp:172` (zero-sentinel instead) and `wallet_bridge_plan.cpp:78` (ignored). Both are inert today. Filed.
2. **Aborts are pre-guarded.**
   - `Bds::sign`'s exhaustion `ENSURE` is guarded by the shim's `leaf_idx < 2^H` check (`:239`).
   - `Bds::skip_to`'s `ENSURE` is guarded by the shim's `leaf <= cursor || leaf >= 2^H → RC_INVALID` (`:262-265`).
   - The `serialize` auth-size `ENSURE` always holds (`auth` has h entries, and h == H is enforced on load).
   - `keygen`/`Bds` `ENSURE`s use the constant H and k=2.
   - `permute24`'s canonicality `ENSURE`: keygen seeds and `msg` are reduced, and `specie_sig_verify` checks `msg` and parses `sig` strictly. Owner is compared, never hashed. `specie_commit`/`specie_mint_commitment` check canonicality and range first.
   - The exception is `specie_derive_seed` → `derive_address_seed` `ENSURE`s on account, index or change. Unreachable with walletd's fixed account 0 and constructed paths. Filed.
3. **Malformed state.** `Bds::load` is strict: it bounds allocations by the bytes present, checks the stack-usage sum and the exact length, and the shim rejects h ≠ 16. The state is also AEAD- and MAC-authenticated before load, so crafted traversal state cannot reach `bds_round`.
4. **Exception and abort safety.** In `XmssTree::sign_at`:
   - `skip_to` and sign mutate only the in-memory handle.
   - `persist(save())` runs before `verify_signed_leaf`.
   - The signature is returned only after both.
   - An exception or abort anywhere leaves the durable cursor at or behind the in-memory one, with no signature released. Every such outcome is a crash point.
   - The durable binding (leaf → dig) recorded by `reserve()` before signing forces any later attempt at that leaf to re-sign the same digest. WOTS+ is deterministic (`#cs-def-wots-deterministic-delegation`).
   - `storage_failed_` blocks further signing after a persist failure until reopen.
   - In-memory states found: a cursor ahead of disk after a throw (subsequent reuse of leaf L is refused by `LeafBehindCursor` until restart), and a possible missed treehash update after `bad_alloc` in `treehash_update`. The latter can only cause later verify failures, which burn leaves rather than reuse them.
5. **Gaps (filed, Info: `signer-c-abi-error-contract-not-uniform`).**
   - The `specie_derive_seed` abort.
   - Sign reduces mod p while verify rejects a non-canonical `msg`, and the `word_codec.h` comment misstates it.
   - `bad_alloc` and `std::terminate` (`fill_leaves_parallel` thread-spawn failure) escape a documented return-code C ABI.
   - The two unchecked `specie_mint_commitment` returns.

**Issues filed**:
- `/workspace/audits/wallet-onetime-key/issues/plausible/signer-abi-weak-verify-and-incompatible-rust-duplicates.md` (Info, C)
- `/workspace/audits/wallet-onetime-key/issues/plausible/signer-c-abi-error-contract-not-uniform.md` (Info, D)

Referenced, not re-filed: `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf` (B tree cache), `signer-library-exposes-stateless-leaf0-and-in-memory-modes` (C exported leaf-0 signer), `demo-seed-escape-hatch-reachable-on-mainnet` (C demo seed).

**Unanchored findings**: none.

**Out-of-scope observations**:
- `#ws-signer-abi-contract-table` says callers MUST query `specie_xmss_sig_bytes()`/`_height()` rather than hardcode buffer sizes. The wallet hardcodes `SPECIE_SIG_BYTES 7192` (`abi.h:27`, `xmss_tree.cpp:188`, `signer.cpp:219`). A mismatch would fail closed (sign returns an error, verify rejects), so it is a spec deviation without safety impact.
- `specie_wallet.h:44` and `node/src/chainstate/wallet_abi.h:40` describe `specie_wots_verify` as "wallet-side self-test verification of a signature". It verifies only bare 6404-byte WOTS+ blobs and would reject every wallet XMSS signature. It has no wallet caller. The documentation is misleading.
- `wallet/walletd/src/installation_recovery.cpp:30` refers to "`--account`", but `main.cpp` parses no such option (account is always 0).

**Items to add to enumeration lists**:
- **To `security-properties.md`** (under "Production build composition is exactly the audited code"): `Production wallet binaries have a build-time single-definition check — CI asserts each signer ABI symbol in specie-walletd/specie-wallet-cli comes from the audited object, and that test-only or prover libraries are absent from their link closure.`
- **To `security-properties.md`** (under "Library error signaling is total and unambiguous"): `Signer sign and verify accept the same input domain — a message the verifier would reject is refused by the signer before the cursor advances.`
- **To `failure-modes.md`** (under "Test, mock or duplicate signer implementations are linked into production builds"): `A same-named C ABI symbol is exported by another first-party library with an incompatible prototype (different arity, by-value vs pointer length, different return type), so a link-order change produces a call with mismatched arguments rather than a link error.`
- **To `failure-modes.md`** (under verify-before-release / signer): `The signer canonicalizes (reduces) an input the verifier rejects, so a malformed message consumes a leaf on a signature that is necessarily discarded.`
- **To `failure-modes.md`**: `A C ABI function documented as returning error codes lets C++ exceptions or std::terminate (thread-spawn failure inside a parallel helper) escape.`
- **To `code-locations.md`**: `prover/validity/src/wallet_abi.rs` (same-named strong C ABI exports; relevant to build composition). `node/src/tx/transaction.cpp: VerifyTxSignaturesWithDomain, TxidWithDomain, Commitment` (the consensus side of verify parity). `node/consensus/koalabear.hpp: KB` (field arithmetic for the determinism argument). `cmake/Rust.cmake` (specie_prover test-only gating).
- **To `spec-statements.md`**: none missing; `#ws-sig-verify-parity` and `#ws-signer-abi-contract-table` were present.

**Missing from targets**: none needed. No compiler, nm or cargo was available, so every link-composition claim is static.

**Ambiguities / uncertainties**:
- Whether `libspecie_fold.so` actually re-exports the validity crate's `#[no_mangle]` symbols depends on rustc's cdylib export rules. Not verified without a toolchain (`nm -D` would settle it). It does not affect the wallet either way, because the wallet does not link it.
- "Production build" is taken to mean `-DBUILD_TESTING=OFF` per TARGET.md. `ci/change.sh` and `ci/node-gate.sh` build Release with `BUILD_TESTING=ON`. If artifacts from those trees were ever shipped, `SPECIE_TEST_SEAMS` would be defined, but only node code uses it. No packaging pipeline is defined in the repo.
- The BDS missed-treehash-update-after-`bad_alloc` behaviour was not traced to its effect on later authentication paths. The argument only needs "can cause verify failure, cannot cause reuse", which holds structurally.
