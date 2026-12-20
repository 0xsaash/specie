# Sub-property Audit Run: WOTS+ expansion/checksum, per-leaf secret separation, TLA+ and vault-model fidelity

**Batch**: `security-properties.md` › "Signer library correctness as used by the wallet" (A, B) and "Formal and bounded models match the shipped code" (C, D)

**Items audited** (aviation-style readback):
- A (WOTS+ message expansion and checksum match the verifier): argument closes. Signer (`Bds::sign` / `sign_wire` → `specie_wots::message_digits`), consensus verifier (`VerifyXmssSig` → same `message_digits`), Rust reference (`digest_w24::message_digits`) and spec (`def:digest` / `def:wots`) agree on:
  - the permutation input `[d ‖ DOM_DIGEST, 0^11]`, with output lanes 0..15 (`pend_out(i)` = final state limb i), each taken mod 2^16;
  - lane-major, least-significant-first base-4 digits;
  - the checksum `384 − Σβ` in 5 LSB-first base-4 digits (max 384 < 4^5).

  Distinct digit vectors are therefore incomparable. Non-canonical digests are reduced on sign and rejected on verify. That is already filed, and it cannot produce a dominated vector. No new issue.
- B (Per-leaf secrets and randomizers are separated): argument closes for every path the wallet signs on:
  - `sk_ℓ[i] = h2(sk_seed, [ℓ, i, 0^10])` with `ℓ < 2^16` and `i < 133`, which is injective;
  - `kp_seed(ℓ) = h2([kp_tree, 0^8], [ℓ, 0^11])[0:5]`;
  - chain, pk and tree tweaks carry distinct tags plus `kp_seed`/`kp_tree`;
  - every other derivation from `base` goes through a distinct-tag intermediate (`DOM_WKP`, `DOM_SALT`, `DOM_BNCE`, `DOM_RSALT`).

  The only aliasing with `sk_seed` is the unshipped bare-WOTS helper, already filed as `bare-wots-expand-seed-aliases-xmss-leaf-chain-secrets`. No new issue.
- C (TLA+ model covers the shipped signer and handoff steps): the gap is filed as `tla-model-omits-tier2-sole-device-reclaim-authority-path` (Info). The model has no action for Tier-2 `sole_device` reclaim, a shipped transition granting normal-band authority. The other merged steps were checked and refine correctly:
  - normal/EOL commit (binding then cursor);
  - activation (`Installing` gate);
  - stage/retire (byte-for-byte re-validation).

  The Band-3 merge and the state-predicate monotonicity are already filed.
- D (Vault state model corresponds to implementation): the gap is filed as `vault-model-second-install-guard-has-no-cross-host-counterpart` (Info, with a model-level PoC). `fresh_install`'s global "any device exists" oracle has no walletd counterpart beyond the per-OS-account installation record, and the replay test pins every install to one shared installation directory. The other guards (claims-based self-claim refusal, branch freeze, union import, conflict count, cursor = max(cursor, bound+1)) match walletd. `W` is dead but harmless.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Message expansion is byte-identical across C++ signer, C++ verifier, Rust reference and spec` (lane selection, DOM_DIGEST placement, mod 2^16). Holds.
- Inside A: `Digit order and checksum width/order are identical in all implementations and the spec`. Holds.
- Inside A: `Checksum guarantees incomparability of distinct digit vectors`. Holds. If m2 ≥ m1 componentwise and m2 ≠ m1, then Σm2 > Σm1, so cs2 < cs1 as integers, and some base-4 digit of cs2 is smaller.
- Inside A: `Field values feeding the mod-2^16 truncation are canonical in C++` (`KB::add`/`mul` stay < p; round constants < p). Holds.
- Inside A: `Canonical-input handling cannot create two different signed messages under one binding`. Holds:
  - sign reduces mod p and verify rejects; walletd digests are canonical `Txid` outputs;
  - two raw digests congruent mod p give byte-identical signatures;
  - the binding compares raw digests, so it refuses (conservative) rather than signing twice.
- Inside B: `Chain secrets are injective in (ℓ, i)` and `differ across addresses` (via distinct `sk_seed`). Holds.
- Inside B: `No public derivation shares an h2 preimage with a chain secret or chain step`. Holds for shipped code. Index-word overlaps (`[ℓ,0^11]` in `wots_kp_for_leaf`/`derive_output_salt`, `[out,leaf,0^10]` in recipient salt) all have different first arguments. Chain/pk/tree/expansion second arguments carry tags ≥ 0x5350_0000, far above any leaf index.
- Inside B: `Loaded BDS state signs with the secrets of the address it is loaded for`. This is not checked inside the library (`Bds::load` trusts the stored `sk_seed`/`kp`). It is covered by verify-before-release against `expected_owner` (`xmss_tree.cpp:sign_at`) and by file authentication (other sub-property). Noted, not filed.
- Inside C: `Normal/EOL commit split (binding, then cursor) refines the model's atomic commit`. Holds.
- Inside C: `Multi-file activation refines atomic HandoffActivate`. Holds (Installing gate).
- Inside C: `Stage/retire split refines atomic HandoffQuiesceRetire`. Holds (re-validation).
- Inside C: `Every shipped transition that grants normal-band authority has a model action`. Gap (Tier-2 reclaim). Filed.
- Inside C: `Band-3 commit/emit crash windows are modelled`. Gap, already filed (`tla-model-overstates-monotonicity-and-band3-crash-coverage`).
- Inside C: `Rollback is modelled or explicitly excluded`. Explicitly excluded by (A4) in the paper, with the `store-rollback` mutant showing necessity. Acceptable; belongs to the "design assumptions" sibling.
- Inside D: `Entry guards that keep a second signer out have walletd counterparts with the same scope`. Gap. Filed.
- Inside D: `Freshness guard correspondence`. Holds vacuously (`W` unused; walletd's predicate is true under sole whole-tree).
- Inside D: `Union merge / conflict freeze correspondence`. Holds for range conflicts. Binding-digest conflicts cannot be expressed (already filed).

**Context loaded**:
- Signer:
  - `node/consensus/{wots.hpp, xmss_w24.hpp, wots_wallet.hpp, wallet_abi.hpp, koalabear.hpp, poseidon2_w24.hpp (permute24, hash_two_n12)}`
  - `node/src/ledger/{wallet_abi_shim.cpp, xmss_verify.cpp, wots_verify.cpp, sig_scheme.h, word_codec.h}`
  - `prover/validity/src/{wots_w24.rs, xmss_w24.rs (wots_sk, wots_kp_for_leaf), digest_w24.rs (expand_seed_to_message, digits_from_message, message_bits), poseidon2_w24.rs (perm_block, pend_out)}`
  - `wallet/core/src/{xmss_tree.cpp, kdf_derive.cpp, binding.cpp (next_leaf_for), binding_sign.cpp}`
- Models:
  - `formal/banded-xmss/{BandedXMSS.tla, BandedXMSS.cfg, mutant-store-rollback.cfg, README.md}`
  - `wallet/model/{vault_state_model.py, replay_traces.json}` and `wallet/walletd/test/walletd_model_replay_test.cpp`
- walletd:
  - `handoff_activation.cpp`, `handoff_retirement.cpp`, `handoff_stage.cpp (require_current_stage)`
  - `installation.cpp (install_retired_handoff, retire, register_wallet_device, finish_wallet_reclaim)`, `installation_storage.{cpp,hpp}`, `installation_directory.cpp`
  - `wallet_signer_setup.cpp (DEVICE_TRANSFER_REQUIRED, set_freshness)`, `wallet_restore.cpp (sole_device reclaim)`
- Spec:
  - `spec-statements.md` lines 29, 57 (`#ws-def-keyexpand`), 493 (`def:wots`), 497, 517 (`def:digest` expansion), 521, 953 (Verus checksum theorem), 1311
  - paper `specie-banded-xmss.tex` §sec:analysis, §sec:tlc, (A1)-(A4), lines 260-266
  - wallet spec lines 565-576 and 878-890 (Tier-2 reclaim)
- Prior issues read: `bare-wots-expand-seed-aliases-xmss-leaf-chain-secrets`, `tla-model-overstates-monotonicity-and-band3-crash-coverage`, `vault-state-model-never-checks-cross-device-leaf-reuse`, `sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation`, `own-vault-replica-writer-identity-not-checked-on-load`, `vault-writer-checkpoint-unverified-and-sequence-restarts-on-reclaim`. Also prior run `2026-12-20-signer-library-children.md`.

**Argument summary**:

*A, WOTS+ expansion and checksum.*
1. Adversary: anyone who sees one signature at leaf ℓ over digest d1 and wants a valid signature at ℓ over d2 ≠ d1. To get one without breaking the hash, digits(d2) must be ≥ digits(d1) in every chain.
2. Expansion:
   - C++ `expand_seed_to_message` (`wots.hpp`) builds `s = [d(12) ‖ DOM_DIGEST, 0^11]`, runs `permute24`, and takes `s[i] & 0xFFFF` for i < 16.
   - Rust `expand_seed_to_message` (`digest_w24.rs`) uses the same input and `blk[pend_out(i)]`. `pend(HF2−1, i)` is the final-round state limb i (`poseidon2_w24.rs:83, 143-147`), so it is the same output.
   - Spec line 517 says the same.
   - The C++ field ops keep every limb canonical (`koalabear.hpp` add/mul; constants < p), so `& 0xFFFF` equals Rust's `as_canonical_u32() & 0xFFFF`.
3. Digits:
   - C++ `digits_from_message`: `bits[w*16+b] = (msg[w]>>b)&1`, `d[i] = bits[2i] + 2·bits[2i+1]` = floor(M_{i/8} / 4^{i mod 8}) mod 4. This is spec line 517's lane-major, LSB-first order.
   - Rust `digits_from_message` / `message_bits`: identical.
4. Checksum: `cs = 128·3 − Σd`, 5 base-4 digits LSB first. Max 384 < 1024, so 5 digits suffice and there is no truncation. It is identical in C++, Rust and spec line 493.
5. Sign and verify use the same function:
   - Sign (`Bds::sign`, `sign_wire`) calls `message_digits(word_from_bytes(msg))`.
   - Consensus verify (`VerifyXmssSig`) calls `message_digits(WordFromBytes(seed))`.
   - Wallet verify (`specie_sig_verify`) adds a canonical check, then the same `VerifyTxSig`.
   - Chain direction: sign walks `0..d`, verify walks `d..L`. Same tweak `(DOM_CHAIN, i, j, kp)`.
6. Incomparability (see sub-leaf). The Verus model also states this theorem (`spec-statements.md:953`); it is not relied on here.
7. Canonical input:
   - `permute24` aborts on a limb ≥ p. Consensus verify passes the raw seed, but the node's Txid is canonical.
   - Wallet sign reduces mod p; wallet verify rejects. This divergence is already filed under `signer-c-abi-error-contract-not-uniform`.
   - It cannot produce a dominated vector: congruent digests produce identical signatures.

Failure modes checked: checksum too narrow (no), checksum digit order flipped between sign and verify (no), truncation of the last partial digit (none: 256 bits = 128 digits exactly), lane-selection mismatch with the circuit (no), non-canonical reduction on one side only (yes, already filed, benign).

*B, per-leaf secret separation.*
1. Secret graph from `base = fld(address_seed)`:
   - `sk_seed = h2(base, [WSK,0^11])` is the only secret root; `kp_tree = h2(base, [WKP,0^11])[0:4]` is public.
   - Salts and nonces are `h2(h2(base, [tag,0^11]), idx)` with tags `WSL0`/`BNCE`/`RSL0`.
   - Spec `#ws-def-keyexpand` (line 57) matches `expand_seed_xmss` and `wots_sk` / `wots_kp_for_leaf` in both C++ and Rust.
2. Leaf-uniqueness: `idx = [ℓ, i, 0^10]` with ℓ < 2^16 (`leaf % P` is a no-op) and i < 133.
3. Disjointness: a chain secret `h2(sk_seed, ·)` could equal a public value only through a shared preimage. The candidates are:
   - `h2([kp_tree,0^8], [ℓ,0^11])`: first arguments differ unless sk_seed has 8 zero limbs.
   - `h2(salt_base, [ℓ,0^11])`, `h2(rseed, [o,ℓ,0^10])`: different first arguments (distinct tags under h2 of `base`).
   - Chain/pk/tree/digest steps: second argument limb 0 is a tag ≥ 0x5350_5458, never < 2^16.
   - The unshipped bare-WOTS `h2(sk_seed, [i,0^11])`, which is the already-filed alias.
4. walletcore derives nothing else from `sk_seed`. Test-only `tree_cache_suffix` publishes SHA-256 of the tree seed in a filename on testnet only (already covered by `test-switches-honored-on-testnet-...`); it does not share a Poseidon2 preimage.
5. `kp_seed` is 155 bits. It is bound into the leaf through `compress_pk`, so the per-leaf randomizer is fixed by the tree.

*C, TLA+ model vs. code.*
1. Normal/EOL band:
   - Code order: `BindOnceSigner::reserve` (durable binding) → `XmssTree::sign_at` (in-memory sign) → `persist(save())` (durable cursor) → `verify_signed_leaf` → return.
   - A crash after the binding but before the cursor leaves `next_leaf_for = max(cursor, highest_bound+1, floor) > ℓ` (`binding.cpp:171-183`).
   - With `c_model := that max`, the model's atomic `SignMonotonicCommit` is a sound abstraction, and `Crash`/`EmitSig` cover the commit-to-emit window.
   - EOL uses the same path, restricted to sweeps by `require_spend_leaf`. The model's lack of a Bnorm/Beol distinction over-approximates, which is safe.
2. Band 3: merged commit+emit (already filed).
3. Handoff activation:
   - `install_retired_handoff` writes `Installing` with the pinned (source, transfer id), runs `materialize`, then writes `Activated`.
   - `network_record` refuses signing in Installing/AwaitingHandoff (`installation_storage.cpp:147-150`).
   - A retry re-runs `materialize` from the same pinned transfer (floors merged with any existing high-water).
   - So the atomic `HandoffActivate` is sound. The model's `t.e > epoch` guard stands in for the code's pin (already noted in the earlier issue).
4. Stage/retire: `require_current_stage` re-encodes the current snapshot under the source lease and requires byte equality with the pinned stage (`handoff_stage.cpp:106-120`). That makes the code's two steps behave as the model's single `HandoffQuiesceRetire`.
5. Rollback: excluded by (A4), with the `store-rollback` mutant as negative control. This is explicit in the paper; deferred to the "design assumptions" sibling.
6. Gap: Tier-2 reclaim (`wallet_restore.cpp:289-311` → `finish_wallet_reclaim` → `Reclaimed`, a primary) has no model action, yet the paper's own §2 says it does not bound Reach_A. Filed.

*D, vault model vs. walletd.*
1. Matching guards:
   - `_ensure_sole_owner` self-claims only with no claims ↔ `ensure_sole_device_ranges` with foreign claims present.
   - `pay` refuses on a frozen branch 0 ↔ `require_unfrozen`.
   - `pay` refuses without sole whole-tree ownership ↔ `next_leaf_for` range check (`LeafRangeExhausted` → "leaf range").
   - Next leaf = max(cursor, highest+1) ↔ `next_leaf_for`.
   - `import_blob` claim/binding union and conflict count ↔ `vaultimport` `range_conflicts`/`added`, compared per step by the replay test.
2. Freshness: `W` is unused. walletd's predicate is true under sole whole-tree ownership, and non-sole devices fail on range first, so there is no divergence for the modelled configuration.
3. Gap: `fresh_install`'s global `any(f.exists ...)` vs walletd's per-OS-account record. The replay test pins installs to one shared installation directory. The PoC shows that with a per-host guard, two devices sign leaf 0 and no violation is reported. Filed.
4. Writer identity, sequence, checkpoint and restore fences are not modelled. The docstring is explicit about restore; writer scoping is already filed at the code level.

**Issues filed**:
- `issues/plausible/tla-model-omits-tier2-sole-device-reclaim-authority-path.md` (Info)
- `issues/plausible/vault-model-second-install-guard-has-no-cross-host-counterpart.md` (Info; PoC at `poc/vault-model-second-install-guard-has-no-cross-host-counterpart/`)

**Unanchored findings**: none.

**Out-of-scope observations**:
- Consensus `VerifyXmssSig` passes an unvalidated digest into `permute24`, which `SPECIE_ENSURE`-aborts on a limb ≥ p. That is a process abort, not a reject. It is unreachable because the node always supplies its own canonical `Txid`. This is node-side and does not affect one-time-key safety.
- The test-only `tree_cache_suffix` embeds SHA-256(tree seed) in a filename. This is testnet/regtest only and already covered by the test-switch issue.

**Items to add to enumeration lists**:
- **To `security-properties.md`**: under "Formal and bounded models match the shipped code": `Every shipped transition that grants signing authority in a band (handoff activation, Tier-2 reclaim, seed-only bootstrap, disaster recovery) has a corresponding model action or an explicit exclusion`.
- **To `failure-modes.md`**: `Model guard evaluated over global state (all devices/installations) that the implementation can only check locally (per OS account/host), so the model excludes scenarios the code permits`.
- **To `failure-modes.md`**: `Model-to-code replay harness shares a resource (installation directory, folder, clock) across simulated devices that is separate in deployment, so guard divergences never appear in replay`.
- **To `code-locations.md`**: `wallet/walletd/test/walletd_model_replay_test.cpp`: the model-correspondence harness (install/copy installation-directory choice, outcome classifier). This is test code, but it is the evidence for D. `wallet/walletd/src/installation_directory.cpp:installation_directory`: the per-OS-account scope of the second-signer guard.
- **To `spec-statements.md`**: `docs/papers/specie-banded-xmss.tex:260-266` ("Chain-tip scans, cooldowns, and local 'sole device' assertions do not shrink Reach_A ...") and spec line 517 (WOTS+ message expansion), if not already present as separate IDs.

**Missing from targets**: none needed. TLC/Java was not available for the confirmation runs proposed in the C issue; that is a tooling limit, not missing code.

**Ambiguities / uncertainties**:
- C's wording "crash points between commit and emit in every band and rollback": I read "rollback" as requiring either a model action or an explicit exclusion. The paper's (A4) gives the exclusion, so I did not treat rollback's absence as a C gap.
- D's PoC exercises the model, not walletd. The walletd-side prediction (a second installation directory leads to a second primary) depends on the already-filed `sealed-seed-copy-...` analysis. The proposed replay-test change, one installation directory per `install` step, would confirm it with a build.
- The A argument relies on static reading plus the Rust KAT `checksum_max_all_message_digits_zero` (`digest_w24.rs:312-316`). Running `node/test/consensus/reference/check_wallet_kats.cpp` against the shared conformance vectors would confirm byte-level C++/Rust parity of `message_digits`.
