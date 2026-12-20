# Sub-property Audit Run: signing domain, deterministic salts and nonce, pre-bind consensus bounds, bridge-lock pipeline

**Batch**: `security-properties.md` lines 125, 126, 128 and 129, the children of "Signed transaction content is fixed, reproducible and includable" (line 124). All four are leaves except B, whose child (line 127, "Wallet-constructed outputs have distinct commitments") is not labeled here and is not reported as audited. Everything below comes from static reading; the container has no compiler.

**Items audited**:
- A (Signing domain is bound into every digest): the argument closes. The (network_id, fork_id) pair is stamped at tip+1 on every construction path and folded into `StructWord` limbs 8-11. `node_digest` refuses undesignated networks and unknown fork ids before any binding. Replay, handoff replay and rebroadcast rebuild under the stored pair and refuse a pair that does not apply at tip+1. A changed domain can only reach a fresh leaf, because `bind_inputs` draws from `next_leaf_for`, which is domain-blind, and a bound path with a different digest throws `AlreadyBoundToOther`. No issue.
- B (Deterministic output salts and nonces): the argument closes for every path that can reach signing. `derive_recipient_salt` and `derive_bridge_nonce` match `def:rsalt` and `def:bnce` limb for limb under distinct tags. They use absolute wire indices, the first input's address seed and `next_leaf_for`, read under the same `g_wallet_mtx` hold as `bind_inputs`. Every random-salt fallback is either unreachable for signing or (recovery batches only) a spec SHOULD deviation, and the stored `replay_blob` covers it. Caller nonces are discarded, not refused (see Ambiguities). No issue.
- C (Consensus bounds enforced before signing): the argument closes. For payment, coin control, bridge lock, owner sweep, consolidation and (cross-checked) recovery batch, every bound in `#ws-txbounds-before-signing`, `#ws-output-floor` and `#ws-bridgelock-amount-bounds` is enforced in the builder or planner. `sign_tx` then runs `node_digest` → `to_node_tx` / `TxidWithDomain` as a second static gate before `bind_inputs`. No issue.
- D (Bridge-lock construction follows the write-ahead pipeline): the argument closes. The RPC and `to_node_tx` check canonical chain_id and dest, mint_selector < p, and the nonce. The zero mint commitment is refused and fails closed on an ABI error. `sign_tx` fills the v2 replay blob and `validate_replay` round-trips it before reservation. The lock goes through the same `PreparedSpend::sign` → `sign_tx` → `bind_inputs` → `reserve()` (persist) → `sign_reserved` path as ordinary sends, with the same guards. No issue.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Stored domain pair round-trips through node_digest`. `height_where_fork_applies` maps a stored fork id to its unique activation height, and `fork_id_at` at that height returns the same id, because schedules are strictly increasing with distinct ids (static_asserted). Holds.
- Inside A: `Expiry window does not span a fork activation`. Not enforced: the expiry is tip+2016 and is never clamped to the next activation. Every shipped schedule is `{{0,0}}`, so it is latent. The outcome would be a wasted leaf and frozen inputs, not reuse. Already proposed by run `signed-content-retired-paths-…`, so not re-filed.
- Inside B: `Leaf-derived values use the leaf actually reserved`. This holds only through an invariant held by the caller. `bind_inputs` does not check that the leaf it assigns to the first input address equals the leaf the salts or nonce were derived from. Between plan and bind, only read-only guards, `commit_change` (keychain, not signer state) and `require_sign_freshness` (read-only) run, all under one `RpcTrace`/`g_wallet_mtx` hold. The background tick also takes `g_wallet_mtx` (`wallet_rpc_context.cpp:84-90`). Holds, but the invariant is undocumented (same observation as run `tx-terms-…`).
- Inside B: `Bridge nonce uniqueness per (first-input address, leaf)`. A collision needs the same address seed and the same leaf, which bind-once allows only for the same digest (an exact replay). Holds within one binding map. Across installations it rests on the single-signer parent.
- Inside C: `Second static gate in node_digest precedes binding`. `sign_tx:29` computes the digest before `bind_inputs:74`. So `to_node_tx` (expiry ≠ 0, canonical words, canonical v2 fields) and `TxidWithDomain` (counts ≤ 32, fee_max, expiry and a_lock ≤ A_MAX, every commitment computable, known version) throw before any leaf is reserved. Holds.

**Context loaded**:
- Code (read): `wallet/walletd/src/{node_tx.cpp (all), wallet_bridge_plan.cpp (all), wallet_rpc_bridge.cpp (all), wallet_spend.cpp 21-213, wallet_payment_plan.cpp 125-263, wallet_rpc_payment.cpp 255-295, wallet_rpc_sweeps.cpp 40-222, wallet_replay.cpp 120-330, wallet_rpc_recovery_preview.cpp 150-210, wallet_rpc_context.cpp 20-118}`, `wallet/core/src/{tx_sign.cpp, tx_builder.cpp, binding_sign.cpp 1-140, kdf_derive.cpp, sweep.cpp 1-60, consolidation.cpp 1-110, recovery_sign.cpp 140-200}`, `node/consensus/signing_domain.hpp`, `node/src/tx/transaction.cpp` (`StructWord` 84-104, `RegParamsChainId` 147-160, `derived_mint_commitment` 169-178, `TxidWithDomain`/`Txid` 360-447), `node/src/ledger/wallet_abi_shim.cpp` 92-107 (`specie_mint_commitment`), `wallet/core/include/specie/wallet/consts.h`, and grep-level checks of every domain tag in `node/` and every salt or nonce producer in `wallet/`.
- Spec statements: `#ws-salt-reproducible-until-confirm`, `#ws-def-rsalt`, `#ws-rsalt-absolute-index`, `#ws-no-legacy-change-salt`, `#ws-def-bnce`, `#ws-bnce-mandatory-uniqueness`, `#ws-txbounds-before-signing`, `#ws-output-floor`, `#ws-bridgelock-{canonical-opening,deterministic-nonce,shape-fee,amount-bounds,write-ahead}`, `#ws-replayblob-stored-network-fork`, `#ws-scenario-14-network-fork-switch`, `#cs-signing-domain`, the digest definition (spec-statements line 513), `#cs-def-bridgelock-validation`, `#cs-def-mintcommit`, `#cs-bridgewire-v2-fields`, `#sp-signing-domain-leaf-accounting`, `#sp-bridge-nonce-leaf`, `#signing-domain-header-comment`. I also read the consensus spec `rule:bridgeregister` (tex 739-760) and wallet spec 231-256 and 697-706.
- Failure modes: lines 5, 6 and 12 (terms recomputed, leaf predicted at plan time, rebuild after a domain switch); 295-297 (replay domain); 301-328 (the whole "signs a transaction that consensus statically rejects or that cannot be reproduced" subtree).
- Prior material: runs `2026-12-20-signed-content-retired-paths-destinations-coin-selection` (parent), `2026-12-20-tx-terms-payment-id-replay-reservation`, `2026-12-20-1410` (cross-network binding identity) and `2026-12-20-bind-once-emission-edge`. Issues `reviewed-preview-pins-omit-signed-fields`, `fee-ceiling-covers-one-block-…`, `cbmc-signing-domain-proof-pinned-to-superseded-header`, `signer-abi-weak-verify-…`.

## Argument summary

### A. Signing domain is bound into every digest

**Claim (strongest reading).** For every transaction the wallet binds:
- (i) the digest it binds folds the network id of the wallet's configured network and the fork id in force at the expected inclusion height;
- (ii) nothing undesignated or unknown is silently mapped to a default;
- (iii) every re-emission recomputes the digest under the stored pair, never the active one, and refuses to broadcast where that pair does not apply;
- (iv) a transaction rebuilt after a network or fork change is bound to a leaf that was never bound before.

The adversary controls the node and can cause reorgs and crashes. It cannot change the compiled schedule.

**Steps.**
1. *Stamping on every construction path.* `stamp_signing_domain(tx, w.net, tip)` (`node_tx.cpp:143-147`, using `prospective_signing_domain`, `:135-140`, at tip+1) is called in `plan_tx` (`wallet_payment_plan.cpp:197`), `plan_bridge_lock` (`wallet_bridge_plan.cpp:69`), `sweep_selected` (`wallet_rpc_sweeps.cpp:64`), `consolidate` (`:207`) and the recovery batch (`wallet_rpc_recovery_preview.cpp:203`). That grep is exhaustive over walletd and core. Any path that forgot to stamp leaves `network_id = 0`, which `node_digest:154` refuses before binding.
2. *Network id is authoritative.* `signing_network_id` maps the three-value `Network` enum (`address.h:20`) to 1/2/3. `w.net` is checked against the node's chain on every signing call (`require_wallet_network` in `require_sign_freshness`, `wallet_spend.cpp:42`). The enum's only non-explicit case is `Regtest`, so the `default:` branch is not a silent fallback.
3. *Fork id is authoritative.* It comes from the compiled `FORK_SCHEDULE_*` (`signing_domain.hpp:25-27`), which is `static_assert`ed well-formed (`:48-56`). `fork_schedule_of` defaults unknown ids to regtest, but `node_digest` refuses undesignated ids first (`node_tx.cpp:154-158`), and `Txid` re-checks (`transaction.cpp:441-443`).
4. *Folding.* `node_digest` resolves the stored fork id to its activation height (`height_where_fork_applies`, `:101-108`; unknown → refuse, `:159-164`) and calls `Txid(nt, network_id, h)`. That calls `domain_limbs` → `fork_id_at(h)`, which returns exactly the stored id (sub-leaf above). `TxidWithDomain` checks that each limb is ≤ 0xFFFF and places [N0,N1,D0,D1] in `StructWord` bytes 32-47 (`transaction.cpp:99-102`) for v1, v2 and v3 alike. This matches the digest definition (spec-statements line 513).
5. *Single computation feeds binding and replay record.* `sign_tx` computes `dig` once (`tx_sign.cpp:29`) and copies `tx.network_id/fork_id` into `rb` (`:41-42`) from the same `Tx`. So the stored pair is the pair that was folded.
6. *Replay uses the stored pair.* `reconstruct_wire` sets `tx.network_id/fork_id = rb.*` (`wallet_replay.cpp:144-145`), recomputes the digest and refuses unless it equals `binding.dig` (`:165-171`), then calls `resign(path)`, which regenerates the signature only for the bound digest (sibling item). Handoff replay checks `rb.network_id == signing_network_id(net)` and a known fork, and recomputes `Txid` under the stored pair (`handoff_replay.cpp:33-37, 88-90`). Broadcast gating: `check_replay_wire(wire, w.net, tip+1)` recomputes the txid under the domain that applies at tip+1 and marks the wire `domain-not-applicable` unless it equals the bound txid (`wallet_replay.cpp:274-279`). `outbound_payment_statuses` forces `resendable=false` on a pair mismatch (`wallet_payments.cpp:311-322`). This satisfies `#ws-replayblob-stored-network-fork` and scenario 14.
7. *Domain switch → fresh leaf.* A rebuild under a new domain is a new `Tx` with a different digest. `bind_inputs` (`binding_sign.cpp`) always takes the leaf from `next_leaf_for(change,index)`, which is keyed on `Path` and blind to the domain (argued as a sibling in run 1410), so a bound leaf is never offered again. The old transaction's inputs stay reserved (`guard_inputs_unused`: `used_coins` / `coin_bound_in_replay`, `wallet_spend.cpp:93-100`) until the release rules apply. Neither the cursor nor the bindings are reset by a domain change. No code path rewrites `rb.network_id/fork_id`.

**Failure-mode cross-check.** Line 12 (rebuild after a domain switch signs under the old leaf): refuted by step 7. Line 297 (reconstruction substitutes the active pair): refuted by step 6. Line 310 (stamped at plan time and not re-validated across an activation; unknown id defaults): stamp and sign use the same `tip` in one handler, so they cannot disagree, and unknown ids are refused (step 3). The residual is the expiry window crossing a future activation (sub-leaf, latent). Line 103 (production linking a mock digest that omits the domain): `w.digest = node_digest` (run `bind-once-emission-edge`).

**Gaps.** None that cause reuse. A lying node can report a tip past a scheduled activation, which would make the wallet stamp a future fork id. The result is a contingently invalid transaction on a fresh leaf, not reuse, and it is moot while schedules are `{{0,0}}`.

**Confirming tests.** (i) Build with `FORK_SCHEDULE_TEST_ACTIVATION`, sign at tip 998 (stamped fork 0), then call `rebroadcast` at tip 1000. Expect `domain-not-applicable`. Then call `send` with the same coins. Expect `COIN_FROZEN`, and expect a fresh leaf once the inputs are released. (ii) Mutate `rb.fork_id` to 7 in a stored binding. Expect `reconstruct_wire` to return nullopt (digest mismatch) and no signature.

### B. Deterministic output salts and nonces

**Claim.** Every output salt of a wallet-built transaction, and the v2 nonce, is a deterministic function of (first input's address seed, the leaf actually reserved for that address, the absolute output index), under tags that are distinct from each other and from every other tag. Caller-supplied or random nonces are never signed. Until confirmation, every salt and the nonce can be reproduced exactly from durable state.

**Steps.**
1. *Derivations match the spec.* `derive_recipient_salt` = `h2(h2(field(seed0), dw(DOM_RSALT)), [j, ℓ0, 0^10])` and `derive_bridge_nonce` = `h2(h2(field(seed0), dw(DOM_BNCE)), [ℓ0, 0^11])` (`kdf_derive.cpp:60-72`; `idx_word` puts j in limb 0 and ℓ in limb 1). This is the same as `def:rsalt` and `def:bnce`. `field_word` reduces each limb mod p, and the tags are < p, so the inputs are canonical. The outputs of `h2` are canonical.
2. *Distinct tags.* DOM_RSALT 0x52534c30, DOM_BNCE 0x424e4345 and DOM_SALT 0x57534c30 differ from each other and from every consensus and wallet tag I grepped (DOM_DIGEST, DOM_LAST_OUTPUT, DOM_CHAIN, DOM_PK, DOM_TREE, DOM_WSK, DOM_WKP, DOM_DRV, DOM_VLT, DOM_SPX_*, DOM_BRIDGE_*, DOM_REGISTRY, DOM_CHAIN_ID, DOM_NULLIFIER, DOM_HIST_*, DOM_VK_COMMIT, DOM_BURN_BATCH). The leaf and output index are < 2^16, so `[ℓ,…]` and `[j,ℓ,…]` cannot alias a tag Word. The legacy `derive_output_salt` has no production caller (`#ws-no-legacy-change-salt` holds).
3. *Absolute indices.* Payment: recipient j=0 and change j=1 (`wallet_payment_plan.cpp:185-193`), and `build_from` places them at those indices (`tx_builder.cpp:150-151`). Bridge own change: j=0, the only output (`wallet_bridge_plan.cpp:62-65`). Sweep: j over all outputs (`wallet_rpc_sweeps.cpp:68-77`). Consolidation: j=0, single output (`:196-203`). This satisfies `#ws-rsalt-absolute-index`.
4. *Keyed on the first input's seed and reserved leaf.* Each path takes `locate_owner(first input owner)` → `derive_path_seed` and `signer->next_leaf_for` of that address. Builders preserve input order (`build_from`, `build_bridge_lock` and the consolidation and sweep loops push in selection order), so the "first input" at plan time is `tx.inputs[0]` at `sign_tx`. `bind_inputs` assigns that address `next_leaf_for` under `mu_`, and nothing that mutates signer state runs between plan and bind (sub-leaf). The value derived is therefore the value for the leaf reserved.
5. *Nonce is mandatory and never from the caller.* The RPC `nonce` parameter is documented as IGNORED and never read (`wallet_rpc_bridge.cpp:40-44`; params 0-3, 5-8 are read, 4 is not). `plan_bridge_lock` overwrites `br.nonce` unconditionally and throws if the first owner is not in the keychain (`:56-60`). `build_bridge_lock` is the only v2 constructor in production (grep), and `plan_bridge_lock` is its only caller. Recovery signing refuses non-zero bridge fields (`recovery_sign.cpp:140-143`). No random nonce path exists.
6. *Random-salt fallbacks are unreachable for signing, or covered.*
   - `TxBuilder::build/build_from/build_bridge_lock` use `salts_.next()` only when the caller passed no salt. Every walletd caller passes one when `locate_owner` succeeds. When it fails, `sign_tx:54-56` throws "unknown owner root" before binding.
   - `build_autosized`'s zero placeholders are used only to pick inputs; `plan_tx` rebuilds with `build_from` using derived salts (`:154-160, 195`).
   - The consolidation planner's random salt is replaced in the RPC (`wallet_rpc_sweeps.cpp:196-203`).
   - The sweep fallback (`:76`) needs `path` null (sign refuses) or `w.signer` null (sign refuses).
   - **Recovery batches** use `w.salts->next()` unconditionally (`wallet_rpc_recovery_preview.cpp:207`). This deviates from the SHOULD in `#ws-rsalt-absolute-index`/`def:rsalt`. It does not break the MUST in `#ws-salt-reproducible-until-confirm`, because `sign_recovery_leaf` stores the outputs in the replay blob before signing (`recovery_sign.cpp:146-150`). A seed-only rebuild of a recovery batch would differ in tip-derived expiry and fee anyway, so determinism of the salts alone would not enable reconstruction. No reuse follows. Recorded here, not filed.
   - Invoice salts (`plan_tx` `invoice_salt`) are recipient-chosen and stored in the replay blob. The spec allows this.
7. *Reproducible until confirmation.* `sign_tx:39-50` copies every output's owner and salt plus the v2 nonce into `rb`. `validate_replay` requires a strict round-trip before `reserve()` persists it (`binding_sign.cpp:13-19`, `bind_inputs`). Pruning is limited to buried bindings (sibling). Reconstruction uses `rb.outputs` and `rb.nonce` verbatim (`wallet_replay.cpp:146-152`).

**Failure-mode cross-check.** Line 6 (salts or nonce from a predicted leaf): holds by the lock invariant. Even if it broke, the predicted leaf is never above the reserved one, and later plans predict strictly higher leaves (run `tx-terms-…`). Line 321 (placeholders not overwritten): overwritten. Line 322 (random fallback): recovery only, covered by the replay blob. Line 323 (recipient-only ordinal, legacy primitive): no. Line 324 (caller, random or leafless nonce): no. Line 325 (owner-agnostic keying): keyed on the address seed (child item, not reported).

**Gaps.** None that cause reuse. The wording mismatch between "refused" and "ignored" for caller nonces is under Ambiguities.

**Confirming tests.** (i) KAT check: `derive_recipient_salt` and `derive_bridge_nonce` against `wallet_kats.json` (exists in `wallet/core/test`, test-only). (ii) Call `bridgelock` with an explicit `nonce` and assert that the signed `tx.nonce == derive_bridge_nonce(seed(first input), nonce_leaf)` and `!= supplied`. (iii) Fault injection: insert a `signer->reserve` of the first address between `plan_bridge_lock` and `PreparedSpend::sign`, and confirm that the nonce leaf and the reserved leaf diverge. This demonstrates that the invariant is load-bearing.

### C. Consensus bounds enforced before signing

**Claim.** On every signing path, before `bind_inputs` reserves a leaf, the wallet establishes:
- 1 ≤ n_in ≤ 32 and 1 ≤ n_out ≤ 32;
- every output amount ≤ A_MAX, including the floating output at zero realized fee;
- Σin ≤ n_out·A_MAX + fee_max;
- every output ≥ FLOOR for n_out ≥ 2 or v2, and the floating output ≥ FLOOR at the signed ceiling;
- fee_max ∈ [F_FEE, A_MAX];
- MIN_LOCK_AMOUNT ≤ a_lock ≤ A_MAX, Σin − a_lock − fee_max ≥ FLOOR, and Σin − a_lock ≤ A_MAX;
- canonical Words and a non-zero expiry.

Therefore no leaf is burned on a statically invalid transaction, and the wallet creates no output below FLOOR.

**Steps (per path, all before `sign_tx`).**
1. *Payment / coin control* (`tx_builder.cpp:20-40, 43-158`):
   - `payment_fee`: fee ∈ [F_FEE, A_MAX], amount ∈ [FLOOR, A_MAX].
   - `change_pre ≥ FLOOR + sec` ⇒ Σin − amount − fee_max ≥ FLOOR (`#ws-output-floor`).
   - `check_capacity_2out`: fee_max ≤ A_MAX, Σin − amount ≤ A_MAX (floating output at zero fee), Σin ≤ 2·A_MAX + fee_max.
   - n_in ≤ MAX_INPUTS (build loop and `build_from:125`); n_in ≥ 1 (sum ≥ target > 0, or `selected.empty()` throws); n_out = 2.
   - `plan_tx` adds `TIGHT_CEILING` (fee_max ≥ minimum ceiling at the current base fee, `:162-171`).
2. *Bridge lock* (`wallet_rpc_bridge.cpp:104-115`, `tx_builder.cpp:160-217`):
   - a_lock ≥ MIN_LOCK_AMOUNT (RPC and builder) and ≤ A_MAX.
   - fee ≥ F_FEE; fee + sec ≤ A_MAX.
   - change − sec ≥ FLOOR ⇒ Σin − a_lock − fee_max ≥ FLOOR.
   - Σin − a_lock ≤ A_MAX.
   - 1 ≤ n_in ≤ 32 (`plan_bridge_lock:43-53`, builder `:166-169`); n_out = 1.
   - Matches `#ws-bridgelock-amount-bounds` and `#ws-bridgelock-shape-fee`.
3. *Owner sweep* (`sweep.cpp:27-47`):
   - 1 ≤ n_in ≤ 32; inputs ≤ A_MAX.
   - count = ⌈value/A_MAX⌉ ≤ 32. Each output is `fixed` or `fixed+1` ≤ A_MAX: when value%count ≠ 0, value < count·A_MAX, so fixed ≤ A_MAX − 1.
   - fee_max ≤ A_MAX; fixed ≥ fee_max + FLOOR, so the last output after subtracting fee_max is ≥ FLOOR and the non-last outputs are ≥ FLOOR.
   - Σin = Σoutputs + fee_max, so the aggregate holds.
4. *Consolidation* (`consolidation.cpp:46-52, 84-92`): batch Σ ≤ A_MAX, ≤ 32 inputs, Σ ≥ fee + FLOOR (the wallet does not use the single-output FLOOR exemption), and fee < Σ ≤ A_MAX.
5. *Recovery* (`recovery_sign.cpp:140-160`, cross-check only): uses `plan_sweep_amounts`, and the signer re-checks n_out, fee range, every output ∈ [FLOOR, A_MAX], last output + fee ≤ A_MAX, inputs ≤ A_MAX, and conservation.
6. *Second static gate.* `sign_tx` checks that output owners and salts are canonical (`:23-25`), then calls `w.digest` (`:29`) = `node_digest`. That runs `to_node_tx`, which refuses expiry = 0 and non-canonical input and output words and v2 fields (`node_tx.cpp:46-93`). It then runs `TxidWithDomain`, which refuses counts > 32, fee_max, expiry or a_lock > A_MAX, an unknown version, or any amount > A_MAX through `Commitment`. All of this happens before `bind_inputs` (`:74`).
7. *Arithmetic.* All sums are ≤ 32·A_MAX < 2^38 in u64. Every subtraction is preceded by a guard (`sum ≥ target`, `change_pre ≥ FLOOR + sec`, `fixed ≥ fee + FLOOR`). No narrowing happens before the A_MAX checks; the digest limbs take the low 32 bits only after the ≤ A_MAX check.

**Failure-mode cross-check.** Line 304 (bound missing): every listed bound is enforced above. Line 305 (sub-floor fold, exemption misapplied): the builders throw rather than fold, and no exemption is used. Line 307 (unregistered chain id): not checked (spec SHOULD). This is not static invalidity: registration is state, and `chain_id = H(reg_params)` (`transaction.cpp:147-160`), so nobody can register a typed id without a preimage. The cost of a typo is one wasted leaf and inputs frozen until expiry + settle. That is not reuse; see Out-of-scope. Line 308 (overflow or narrowing): step 7. Line 309 (non-canonical Word): step 6, and the RPC refuses earlier. Line 310: see A. Lines 311-314 (fee ceiling): sibling item, already filed.

**Gaps.** None. The wallet's bound constants (`consts.h:17-22`) are declared independently of `consensus_constants.h`/`ledger.hpp` with no `static_assert` tying them, unlike the vbyte constants (`node_tx.cpp:29-34`). The values match today; `consts_test.cpp` is test-only. This is a fragility note (Items to add), not a finding.

**Confirming tests.** Property-test each builder with random coin sets near A_MAX, FLOOR and MIN_LOCK boundaries, and assert that every `Tx` that reaches `sign_tx` passes the node's `CheckTransaction`/`Valid_tx` static checks at the stamped domain, under the minimum and maximum realized fee.

### D. Bridge-lock construction follows the write-ahead pipeline

**Claim.** Every v2 lock the wallet signs:
- has a canonical opening (chain_id and dest canonical, mint_selector < p, nonce canonical) and a non-zero mint commitment;
- records a version-2 replay blob carrying chain_id, a_lock, mint_selector, dest and nonce;
- is bound and signed through exactly the write-ahead bind-once path and guards used by ordinary sends, with no shortcut.

**Steps.**
1. *Canonical opening.* The RPC's `parse_word` rejects non-hex or non-canonical chain_id and dest (`wallet_rpc_bridge.cpp:79-103`) and mint_selector ∉ [0, p) (`:110-114`). `to_node_tx` re-checks mint_selector, chain_id, dest and nonce on the v2 path before the digest (`node_tx.cpp:59-66`). The nonce is canonical by construction (`h2` output).
2. *Non-zero mint commitment.* `build_bridge_lock` computes `specie_mint_commitment` into a zero-initialized `mc` and refuses `mc == 0` (`tx_builder.cpp:171-174`). The ABI writes `out` only on success (`wallet_abi_shim.cpp:97-106`), so the ignored return code fails closed. `plan_bridge_lock` recomputes the commitment for display and the pin (`:77-82`). The digest folds the node's `derived_mint_commitment()` over the same fields (`transaction.cpp:169-178, 414`).
3. *Version-2 replay format.* `tx.version = TX_VERSION_V2` (`tx_builder.cpp:203`). `sign_tx:40-49` copies version, chain_id, a_lock, mint_selector, dest and nonce into `rb`. `ReplayBlob::serialize` inserts the v2 opening between expiry and n_in (run `tx-terms-…`, step 1). `validate_replay` round-trips it before reservation. `reconstruct_wire` restores all five fields and recomputes change as Σin − fee − a_lock (`wallet_replay.cpp:146-163`). This matches `#ws-bridgelock-write-ahead` and the v2 layout of `def:replayblob`.
4. *Same pipeline.* `bridgelock` → `PreparedSpend::sign(w, tx, SpendKind::BridgeLock, …)` (`wallet_rpc_bridge.cpp:159-164`). It runs the same `guard_inputs_unused`, `guard_inputs_not_quarantined`, `guard_withheld_risk`, `guard_inputs_no_pending_spend` and `require_sign_freshness` (`wallet_spend.cpp:110-114`), then `sign_tx` → `bind_inputs`. That is `validate_replay`, `next_leaf_for`, `require_spend_leaf` (no reserve band: `sweep_change_index` is unset, and the reserve path additionally requires `replay.version == 1`), `require_fresh`, then `reserve()` (persist, `storage_failed_` latch), then `on_reserved` (`used_coins` persist), then `sign_reserved` (tree state persist, verify inside `sign_at`). After that come `autosave_vault` and the post-merge freeze check (`:173-179`), and `broadcast` → `persist_wire`. Delegation cannot reach v2 (`tx_sign.cpp:68`). The external-change variant only skips `commit_change`, which is irrelevant to leaf state. `AlreadyBoundToOther` is rethrown, never retried.
5. *Spend-path leaf rules.* A lock at a first-input address whose next leaf is ≥ SWEEP_LEAF_BEGIN throws `AddressSweepOnly` before reservation, and the nonce derived for that leaf is never signed.

**Failure-mode cross-check.** Line 312 (zero commitment, non-canonical opening, unchecked return code): steps 1-2. Line 324 (nonce): see B. Line 307 (unregistered chain): see C, out of scope. Lines 295-297 (v2 replay reconstruction): step 3.

**Gaps.** None for leaf safety. Residuals already filed elsewhere: the bridge preview pin covers only the mint commitment (`reviewed-preview-pins-omit-signed-fields`). `bridgelock` has no payment ID, so a retry after a lost reply builds a second lock under fresh leaves (double lock, not reuse; noted in run `tx-terms-…`).

**Confirming tests.** (i) Crash injection after `reserve()` and before `sign_reserved` on a `bridgelock`. On restart, `rebroadcast` must rebuild the v2 wire from the blob with digest equal to the bound one. (ii) Call `bridgelock` at an address fenced to leaf 48,128. Expect `AddressSweepOnly` and no binding.

**Issues filed**: none.

**Unanchored findings**: none.

**Out-of-scope observations** (do not violate the main property; not filed):
- The wallet never checks that `chain_id` is registered before signing a lock (`#ws-bridgelock-canonical-opening`, SHOULD). A mistyped id produces a lock that is invalid until expiry: one wasted leaf and inputs frozen until expiry + settle. Because chain ids are hashes of registration parameters, a third party cannot register a typed id to capture the lock. A lying node could also lie about registration, which is why this is only a SHOULD.
- Recovery evacuation batches use random output salts (`wallet_rpc_recovery_preview.cpp:207`) instead of `def:rsalt`. The replay blob keeps them reproducible, so this is SHOULD-level only.

**Items to add to enumeration lists** (not applied in this run):
- **To `security-properties.md`** (under "Deterministic output salts and nonces"): "Leaf-derived values use the leaf actually reserved — salts and the bridge nonce are derived under the same lock hold as `bind_inputs`, or `bind_inputs` verifies the assigned first-input leaf equals the derivation leaf." (Repeats run `tx-terms-…`. It still holds only by caller invariant.)
- **To `security-properties.md`** (under "Signing domain is bound into every digest"): "Expiry does not outlive the signing domain — the expiry window ends before the next scheduled fork activation, or signing across it is refused." (Repeats the parent run.)
- **To `failure-modes.md`**: "Wallet-side consensus bound constants (A_MAX, FLOOR, MIN_LOCK_AMOUNT, MAX_INPUTS/OUTPUTS, F_FEE) are declared separately from the consensus headers and tied only by test-only checks, so a consensus change would make the wallet bind statically invalid transactions."
- **To `failure-modes.md`**: "A caller-supplied bridge-lock nonce is silently discarded rather than refused, so an integrator that relies on its own nonce for destination-chain anti-replay records a nonce that differs from the signed one."
- **To `code-locations.md`**: `wallet/walletd/src/wallet_rpc_recovery_preview.cpp` lines 197-208 (reviewed recovery batch construction: random salts, domain stamp). `node/src/tx/transaction.cpp` `RegParamsChainId()` lines 147-160 (chain id is a hash of registration parameters; bears on lock capture). `wallet/core/include/specie/wallet/consts.h` lines 17-22 (wallet copies of consensus bounds).
- **To `spec-statements.md`**: consensus `rule:bridgeregister` (data-structures spec tex 739-760: uniqueness and the fee for registration).

**Missing from targets**: none.

**Ambiguities / uncertainties**:
- B says "caller-supplied nonces are refused". The spec says they "MUST NOT be accepted". The code silently ignores a supplied `nonce` argument and documents this in the RPC help. I read "not accepted" as satisfied, because the caller's value never reaches the signed transaction. If the coordinator reads "refused" strictly (an error), this is an Info-level wording deviation with no leaf-safety impact.
- B's "derived deterministically" is stronger than the spec's MUST, which `replay_blob` satisfies "for any salt choice". I treated the random recovery-batch salts as conforming to the MUST and noted the SHOULD deviation.
