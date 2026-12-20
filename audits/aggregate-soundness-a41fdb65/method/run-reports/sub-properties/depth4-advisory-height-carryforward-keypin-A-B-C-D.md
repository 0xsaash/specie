# Sub-property Audit Run: depth-4 leaves A-D (advisory coverage, height, carry-forward, key pinning)

**Batch**: `security-properties.md` l.50 (Vendored proof-system fork integrity / Upstream advisory coverage) and l.55, l.57, l.58 (Aggregate statement binding / Cyclic IVC fold soundness / {Height canonicity and bounds, Predecessor public-input carry-forward, Component proof verification and key pinning}).

Items audited:
- B (Height canonicity and bounds): argument closes. The fold height is `condition*inner_height + 1` with `condition` a safe bool. It is canonically decomposed (`c_canonical_msg_word`) and bounded below 2^24 (`c_hist_height_bits`). The history append's no-final-carry assertion excludes 2^24-1, so the provable maximum is exactly HIST_MAX_HEIGHT = 2^24-2. The sub-leaf "Cross-layer height-domain agreement" also closes.
- C (Predecessor public-input carry-forward): argument closes. Every carried PI of the classed fold is either connected to `inner.public_inputs[...]` (verified predecessor) through a `condition` mux whose base branch is a circuit constant or genesis-table-pinned value, or derived in-circuit from the current header/block proof. The one exception is the already-known unpinned `initial_root` at the base step (`issues/plausible/genesis-state-root-not-pinned-in-fold-circuit.md`, not re-filed).
- D (Component proof verification and key pinning): argument closes with a scope note. Block wrappers are verified under a one-hot mux of baked constant class keys. The bridge-block wrapper, its stage-1 and stage-2 inner wrappers are verified under `constant_verifier_data`. Work and ring are not verified as wrapped proofs at all; their AIR relations are inlined as fold constraints, which is stronger. Release wrappers are by design verified under a witnessed key, with fixed common data, and the in-circuit commitment of that key is equated with the registered `RELEASE_VK_COMMIT` param word. The sub-property's literal wording ("key fixed by the fold circuit") does not describe release wrappers. The design's registry-bound key is the intended property.

Items deferred:
- A (Upstream advisory coverage): the completeness half of the claim ("each published advisory") cannot be closed from in-tree evidence. The pristine upstream bases, current upstream heads and the operator's `ADVISORIES.md` are absent (`missing.md`), and WebFetch/WebSearch are denied. I spot-checked the six dispositions recorded in `prover/validity/vendor/PATCHES.md` § "Advisory dispositions" (see the argument summary) and found nothing contradicting them, but I cannot show the list is complete. A re-dispatch needs `targets/specie/deps/` populated with the Plonky3 and plonky2 (Polygon and Telos) advisory exports, or the GHSA lists, plus the pristine bases at cf7bd91 / 3244adf7 and their Polygon branch points.

Items skipped:
- (none)

**Sub-leaves identified** (inside assigned items; argued individually here):
- Inside B: `Cross-layer height-domain agreement` (l.56, given by the dispatch as B's sub-leaf). The argument closes; see B.4.
- Inside B: `Height induction anchor`: the +1 recurrence can only be relied on if the predecessor's height PI was itself range-checked by the same circuit. This rests on cyclic VD binding (sibling, ticked) and was re-checked here against `conditionally_verify_cyclic_proof` (vendored `recursion/cyclic_recursion.rs:153-165`). The argument closes.
- Inside C: `Base-branch inner PIs are free`. When `condition = 0` the cyclic inner target is not verified (the dummy target is), so *every* `inner.public_inputs[...]` read is a free witness on the base branch. Every consumer must therefore override it with a constant or genesis-pinned value. The argument closes for all values except `initial_root` (known issue).
- Inside D: `Release-key binding` (witnessed key, commitment equated with the registered param word): see D.4. This overlaps the sibling "In-circuit release-batch verification" (l.103), which is not argued in depth here.
- Inside D: `Inlined component relations` (work and ring replaced by inline constraints; their wrapped keys are dead). The argument closes; see D.3.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (headings), SECURITY-ISSUE-TEMPLATE; `security-properties.md` (full); `missing.md`; `context/specie/TARGET.md`; `context/specie/research.md` (advisory lines).
- Code read in full: `prover/fold/specie-fold/src/fold_core.rs`, `canonicity.rs`, `gadgets.rs`, `work_inline_lab.rs`.
- Code read in part: `abi.rs` (`verify_aggregate_impl`, l.1-212); `pipeline.rs` l.780-1140 (bridge stage-1/uniform/compressed circuits, release batch slots); `vk.rs` `derive_fold_fixed_point_classed`; vendored `plonky2/src/recursion/cyclic_recursion.rs` l.129-207; `validity/src/history_w24.rs` l.1-100; `validity/src/air/block_tx24.rs` (height-PI uses at 1312-1320, 3726, 4044-4052, 4150-4153, 4336-4400); `validity/src/air/bridge_block24.rs` l.1340-1475; `validity/src/air/work24.rs` (eval); `validity/src/ring_w24.rs` slot_of; `validity/src/hash.rs` coinbase_salt_12; `node/src/tx/transaction.cpp` CoinbaseSalt; `cmake/Rust.cmake` l.80-160 (production features); `prover/fold/specie-fold/Cargo.toml`.
- Vendor docs: `prover/validity/vendor/PATCHES.md` (advisory table); `prover/fold/vendor/PATCHES.md`; spot checks in `plonky3/fri/src/verifier.rs` l.95-125 and `specie-fold/src/native.rs` l.240-258.
- failure-modes.md: §Cyclic IVC (l.173-184), height lines 181-182 and 203-207, conditional verification l.128, advisory lines 148-155, release lines 266-277.
- Issues consulted (not re-filed): genesis-state-root-not-pinned-in-fold-circuit, fold-genesis-table-not-filtered-by-ring-depth, producer-stores-and-folds-on-unverified-aggregates, linked-fold-verifier-not-bound-to-designated-profile, vendored-proof-system-forks-have-no-content-pin.

## Argument summary

Production shape. `FoldCore::new` → `fold_cache::load_or_bake_fixed_point` → `vk::derive_fold_fixed_point_classed` → `canonicity::build_cyclic_ivc_canonicity_classed(.., bridge = Some(..))` (fold_core.rs:306-308, vk.rs:326-351). The production cargo build (`cmake/Rust.cmake:116`) uses default features, which include `history` (Cargo.toml `default = ["history"]`). So the `#[cfg(feature = "history")]` blocks of the classed builder are in the production circuit. The direct, transition and bridge_n12 builders are test lanes and are not reachable from `FoldCore`.

Classed fold PI layout, derived from the registration order in `canonicity.rs:962-1022` and confirmed against the `fold_core.rs` test constants: R_initial 0..12, R_latest 12..24, id_initial 24..40, id_latest 40..56, cum 56..72, height 72, q_initial 73..85, q_latest 85..97, reg_initial 97..109, reg_latest 109..121, null_initial 121..133, null_latest 133..145, bf_lo 145, bf_hi 146, pl 147, load 148, network 149..151 (`NET_OFF_CLASSED` = 149), hist anchor 151..163 and peaks 163..451, then the cyclic verifier-data tail (`add_verifier_data_public_inputs` at 1025).

### A. Upstream advisory coverage (deferred)

What can be argued from the tree is that each *recorded* disposition is consistent with the code:
- GHSA-f69f (mixed-height roll-in): `plonky3/fri/src/verifier.rs:107-112` rejects `reduced_openings.len() != 1 || reduced_openings[0].0 != log_max_height`. `specie-fold/src/native.rs:252-255` asserts the same for the native replay. A regression test exists (`prover/validity/tests/fri_ghsa_f69f.rs`).
- GHSA-vj64 (MultiField32Challenger): no use of `MultiField32Challenger` in `specie-fold/src` or `validity/src`.
- GHSA-hj49 (plonky2 lookup padding): no `add_lookup_table` or `add_lookup_from_index` in `specie-fold/src`. Only the gate serializer registers `LookupTableGate`. This agrees with the ticked "Lookup-argument soundness or absence".
- GHSA-vrmm, GHSA-m23j and GHSA-3g92 have dispositions that rest on modifications #7 and #11 and on shape checks that ticked siblings under "Inner block STARK verification soundness" argued.

The gap is completeness. Nothing in the tree establishes that these six are all the published advisories against Plonky3 and plonky2 (Polygon or Telos) after the bases, nor that intermediate Telos-vs-Polygon divergence carries no unadvised fix. Without the advisory export or network access, a "complete" verdict would be a false assurance. Deferred.

### B. Height canonicity and bounds

Claim, strongest reading: for every accepted classed aggregate, PI[72] is an integer h with 1 ≤ h ≤ HIST_MAX_HEIGHT = 2^24-2. It is the canonical representative. It equals exactly predecessor height + 1, or 1 at the base step. Every other in-circuit use of the height sees the same integer.

B.1 Recurrence. `canonicity.rs:1084-1085`: `new_height = mul_add(condition, inner_height, one)`, connected to the `height` PI. `condition` comes from `add_virtual_bool_target_safe` (l.1028), so it is boolean-constrained. For condition=0, h = 1. For condition=1, h = inner_height + 1 as field elements. `inner_height = inner.public_inputs[2*RW + 3*GW]` (l.1035) is the verified predecessor's PI[72]. It is verified because `conditionally_verify_cyclic_proof_or_dummy` (l.1186) verifies `inner` when condition=1. The vendored helper connects the inner verifier-data tail to this circuit's own (`cyclic_recursion.rs:153-165`). The node checks the outer VD with `check_cyclic_proof_verifier_data` (`abi.rs:123-126`). So the predecessor ran this same circuit.

B.2 Canonicity and bound. `c_canonical_msg_word(new_height)` (l.1106; `gadgets.rs:387-393`) uses `split_le(31)` plus `c_assert_lt_p_band`, so the 31 bits recompose to new_height with value < p. `c_hist_height_bits(new_height)` (l.1091; `gadgets.rs:407-423`) asserts bits 24..30 zero, so new_height < 2^24. `c_hist_append` (`gadgets.rs:649-669`) asserts final carry = 0 over the 24 bits of new_height (the entering leaf count). An all-ones value (2^24-1) would carry out, so new_height ≤ 2^24-2 = HIST_MAX_HEIGHT (`history_w24.rs:17-19`). This matches the native `Frontier::append` guard (`count > HIST_MAX_HEIGHT` → error).

B.3 No wrap. Induction on the cyclic chain gives inner_height ≤ 2^24-2. So inner_height + 1 < p and the field sum equals the integer sum, and the base step gives 1. "Increases by exactly one" holds, and the value cannot wrap or exceed the bound. If `history` were off, the bound would only be < p through `c_canonical_msg_word`. A wrap would then need about 2^31 folds, which is infeasible. Such a build also produces a different VK, which the pin rejects.

B.4 Sub-leaf: cross-layer height-domain agreement. Every layer must give the same integer for every h ∈ [1, 2^24-2]:
- Block AIR limbs: `c_bind_height_limbs` (`gadgets.rs:426-437`, called at `canonicity.rs:1112-1120`) connects the selected class proof's `PI_HEIGHT` and `PI_HEIGHT+1` to the sums of canonical bits 0..16 and 16..32. Both limbs are therefore 16-bit, and lo + 2^16·hi = h. This is not the field-only test variant (`c_bind_height_limbs_field_only_for_test`), so failure mode l.205 does not apply. Inside the AIR, the height is reconstructed as lo + 2^16·hi and further decomposed in 32-bit (expiry HB, `block_tx24.rs:4329-4340`), 29-bit (release lag RLHD2 at 4044-4052, fork-domain FD_SLACK_BITS = 29 at 4150-4153) and era blocks (4380-4397). All of these admit the 2^24 range.
- Bridge aggregate: `c_bind_bridge_domain` (l.1143-1156) equates the bridge wrapper's height limbs with the same block limbs when bridge_sel=1.
- Ring slot: `slot_expected = le_sum(hcanon_bits[0..ring_depth])` (l.1106-1111). This equals h mod 2^depth, which matches native `slot_of = h % 2^depth` (`ring_w24.rs:37-39`). The production depth is 7 (`RING_DEPTH`).
- Coinbase salt: the AIR uses the field element lo + 2^16·hi (`block_tx24.rs:3726-3728`). Native C++ uses `uint32(height) % p` (`transaction.cpp:493-499`) and the prover uses `F::new(height as u32)` (`hash.rs:146-149`). All three are identical for h < 2^24.
- History: the in-circuit entering count is h. The native `hist_frontier_of_pis` and the receipt verifier use count = h+1 ≤ HIST_MAX_COUNT (`fold_core.rs:920-935`, `abi.rs:232-234`).
- Native verifier: `abi.rs:161` compares `pis[72].as_canonical_u32() as u64` with the node-supplied u64 height, a lossless conversion. The node side (`node_context.cpp`, history) also uses HIST_MAX_HEIGHT.

Conclusion: the circuit is the tightest layer (2^24-2), and every other layer is exact over that range. The argument closes.

Failure-mode cross-check: l.181 (non-boolean condition, missing canonical decomposition): passes. l.182 (layer disagreement): passes within the fold range. l.204/205 (limb range only on some rows, field-only binding): the fold binds unconditionally by bits. l.207 (ring slot from low bits): passes.

### C. Predecessor public-input carry-forward

Claim: each carried value enters block H's checks from the verified predecessor's PIs (recursive branch) or from a circuit-fixed genesis value (base branch), never from a free witness.

Key sub-leaf: on the base branch, `inner` is not verified (the dummy target is), so `inner.public_inputs` are free. Each carried value is checked against that.

| Value | Recursive branch (condition=1) | Base branch (condition=0) | Citation |
|---|---|---|---|
| State root entering | `r_in = mux(cond, inner_latest, initial_root)` == selected block `old_root` | `initial_root` = `inner_initial` (free) | canonicity.rs:1040-1046. Base unpinned: known issue, external check `abi.rs:139` |
| R_initial | connected to `inner_initial` (carried unchanged) | free (same known issue) | l.1041 |
| R_latest | block `new_root` | same | l.965 |
| Ring entering Q | `mux(cond, inner_q_latest, q_initial)` == ring statement `q` | `q_initial` == constant `q_genesis_at(ring_depth)` | l.975-984, 1047-1053 |
| q_initial | connected to inner, and pinned constant | pinned constant | l.979-984, 1048 |
| Registry and nullifier entering | `x_entering = mux(cond, inner_*_latest, *_initial)`, == agg in-roots when bridge_sel | `*_initial` == constant reg/null genesis (`d0` assert) | gadgets.rs:179-194; canonicity.rs:1125-1137 |
| reg/null initial | connected to inner, and pinned constant | pinned constant | canonicity.rs:1130-1133; gadgets.rs:184-186 |
| reg/null latest | agg out-roots when bridge_sel, else `x_entering` | same | gadgets.rs:192 |
| id entering (hashPrev) | `mux(cond, inner_id_latest, id_initial)` == header `pow_words[HASHPREV]` | `id_initial` must be a pinned genesis id (`c_pin_network_from_genesis` one-hot over table) | l.1054-1060, 1065; canonicity.rs:56-97 |
| id_initial | connected to inner | genesis table | l.1055 |
| id_latest | in-circuit header hash `id_groups` | same | l.938-940, 970 |
| Cumulative work | `cond*inner_cum + work + carry`, 17-bit splits, final carry 0 | `0 + work` | l.1073-1083. Work limbs are 16-bit by `work24.rs` WBIT recomposition |
| Height | see B | 1 | l.1084 |
| Parent base fee, payload len, load | `select(cond, inner_*, genesis)` == selected block's `PI_PARENT_*` | constants `BASE_FEE_GENESIS`, 0, 0 | l.1159-1176 |
| bf/pl/load latest | header base-fee words and block PIs | same | l.1177-1182 |
| Network id | connected to `inner_network`, also forced equal to the genesis-table row selected by `id_initial`, and equal to the block's `PI_NETWORK` | genesis table | l.1061-1072 |
| History entering peaks | `select(cond, inner_peaks, f1)`, where f1 = [leaf(id_initial), 0…] | f1 | l.1086-1100 |
| History anchor | derived from `id_initial` each step (not carried) | same | l.1101-1104 |
| Verifier-data tail | equated to own VD by the cyclic helper | (dummy) | cyclic_recursion.rs:153-165 |

Every row closes. The one free value on the base branch is `initial_root`, which is already filed (Info). External verifiers bind it at `abi.rs:139-141`. The native prover side reads predecessor PIs (`agg_latest_roots`, `entering_height`, `parent_triple_of_agg`) only to build witnesses, so a wrong read there produces an unprovable step, not a false proof. Whether the prover folds on a *verified* predecessor is the known issue `producer-stores-and-folds-on-unverified-aggregates.md` and is not in this item.

Failure-mode cross-check: l.175 (base-branch free outputs not overridden): only `initial_root`, which is known. l.179 (carried value from a free witness): none found. l.128 (unselected branch's PIs consumed): the base branch consumes inner PIs only through mux/select or alongside constant pins, as tabled above.

### D. Component proof verification and key pinning

Claim: each component the fold relies on is checked under a relation fixed by the fold circuit, which the pinned fold VK commits to through its constants/sigmas cap and digest. The prover cannot substitute a key of its choosing.

D.1 Block wrapper per capacity class. `canonicity.rs:693-710`: `class_sel` are safe bools with sum == 1, so the selection is one-hot. `lab_selected_block_key` (l.649-673) starts from `constant_verifier_data(keys[0])` and muxes the constants/sigmas cap and circuit digest with `select` over constant keys. A cap-height mismatch is asserted at build. `verify_proof(&p, &chosen, &class_commons[0])` runs with all class commons asserted equal (l.696-699). Because selection is one-hot, `chosen` equals exactly one baked class key, and the prover cannot supply a VD. The preprocessed commitment is additionally pinned per class (l.837-847), which is a sibling item. The per-class keys come from `sample_cache::load_class` at bake time. Their integrity relative to the *pinned* fold VK belongs to "Bake-input integrity" (unticked sibling): a different cache yields a different fold VK, which the node pin rejects.

D.2 Bridge-block wrapper. `canonicity.rs:819-822` uses `constant_verifier_data(bi.agg_vd)`, where `agg_vd` is `bridge_block_compressed_circuit().data.verifier_only` (fold_core.rs:286-291). Inside that chain, the compressed circuit verifies stage-2 under `constant_verifier_data(stage2.verifier_only)` (pipeline.rs:1036-1040). Stage-2 verifies stage-1 under `constant_verifier_data(stage1_data.verifier_only)` and pins the bridge AIR's preprocessed commitment `d_bb` (pipeline.rs:862-868). The proof is verified unconditionally. Its outputs are consumed only when `bridge_sel` = (block op digest ≠ 0) (gadgets.rs:175-201, 209-233). The dummy identity aggregate is a real proof under the same key whose outputs are ignored when bridge_sel = 0.

D.3 PoW/work and ring. In the production classed circuit, neither is a verified wrapped proof. Work is `work_inline_lab::direct`, the Work24Air symbolic constraints emitted inline over a witnessed row and statement. Building panics on any non-row, non-public entry or selector (work_inline_lab.rs:13-34), and the target bits are welded to the in-circuit nBits decode (canonicity.rs:928-935). Ring is an inline Poseidon2 Merkle recomputation of old and new roots over one sibling path (l.851-872), with the leaves welded to block PIs (l.877-888) and the slot to height bits (l.1106-1111). The relations are therefore circuit constants. `ClassSet.work_wrap_vd`, `ring_wrap_vd` and `ring_canonical_preproc`, and `FoldCore::work_proof_for`, are dead in the production circuit (grep: the only uses are their construction in fold_core.rs:266-279). This is stronger than key pinning, so the claim holds.

D.4 Release wrappers. Verified inside the stage-2 uniform circuit under *witnessed* `add_virtual_verifier_data` (pipeline.rs:872-876) with fixed `batch_common`, which is frozen from `release-common.bin` in production (pipeline.rs:1130-1140). The in-circuit `c_vk_commit_field(bvd)` (gadgets.rs:121-142) hashes the cap length, every cap element and the digest. It is equated, gated by `active`, with the stage-1 PI `BATCH_OFF_VK_COMMIT` (pipeline.rs:883-888). The bridge AIR equates that PI with the release row's `W_PARAM[RELEASE_VK_COMMIT]` (bridge_block24.rs:1443-1462). It also forces every release row's selected batch to be active (`bm*(1-active)=0`, l.1358) and active to imply count ≥ 1 (l.1355-1357, 1417-1420), so an inactive slot cannot carry a release that skips the gated checks. `D_release` is pinned unconditionally (pipeline.rs:878-881). So the key is the one registered for the chain, not one the block prover chooses. The full binding of param words to the registered chain id is the sibling "In-circuit release-batch verification" and was not argued in depth here. The sub-property's literal phrase "key fixed by the fold circuit" does not hold for release wrappers, by design. I recommend rewording (see the list additions).

Failure-mode cross-check: l.184 (component under witnessed VD, or constant key with unwelded PIs): block, bridge and stage keys are constant. Release uses a witnessed VD with an equated commitment (l.270 variant), which passes. l.272 ("active" flag prover-controlled): closed by `bm*(1-active)=0`. l.266 (identity aggregate consumed while unbound): outputs ignored when bridge_sel = 0.

Concrete confirmation scenarios (static reading only; no toolchain here):
- B: mutation test. Replace `c_bind_height_limbs` with the `_field_only_for_test` variant and confirm the existing `tests/history_height_gate.rs`-style negative fails. Prove a fold with forged block height limbs (`FORGE_HEIGHT_PI`, test-fixtures) and expect the prove to fail. Synthesize a predecessor with height 2^24-2 and confirm the next fold is unprovable.
- C: for each base-branch-free PI, a fault-injection test that sets the dummy inner PIs (`cyclic_base_proof` map) to non-genesis values for reg/null/q/id/network and expects proving to fail. Only `initial_root` should succeed (the known issue).
- D: a test proving the fold with a block wrapper proof from a non-baked key (e.g., a class key at a different FRI mode) and expecting failure. A release slot with a valid proof under a different release VK and a matching chain id should fail at `gated_eq(vk_commit, …)`.

**Issues filed**: none.

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- Pre-existing, Info-quality: dead component keys. `ClassSet.work_wrap_vd`, `ring_wrap_vd`, `ring_canonical_preproc`, `FoldCore.work_proofs` / `work_proof_for`, and the `_work_common` / `_ring_common` parameters are unused by the production circuit. Module docs still say the fold "verifies the block, work and coinbase-ring proofs" (canonicity.rs:2) and that "the fold verifies both [work and header-pow]" (work24.rs:3). This is not a soundness gap (the inline relations are stronger), but documentation and soundness-calculator layer counts may describe wrappers that are not in the circuit.
- `FoldCore::new` asserts `assert_wrapper_rows_bounded` for the work and ring wraps (fold_core.rs:302-303), which the fold does not verify. This is harmless.

**Items to add to enumeration lists**:
- **To `security-properties.md`**: reword l.58 (D) to say "under a key fixed by the fold circuit, or, for release wrappers, a witnessed key whose in-circuit commitment equals the registered release VK commitment". Drop "PoW/work wrap, ring" or replace it with "inlined work and ring relations".
- **To `security-properties.md`** (under Cyclic IVC fold soundness): `Base-branch inner public-input override — every value read from the cyclic inner proof's public inputs is, on the base branch, overridden or constrained by a circuit constant or a genesis-table pin, since the inner proof is unverified there.`
- **To `failure-modes.md`**: `Production circuit property (height bound, history welds, network checks) gated on a cargo feature (history) whose absence silently weakens the circuit; caught only by the VK pin.`
- **To `failure-modes.md`**: `Component documented as a verified wrapped proof but inlined (or vice versa), so the soundness budget or the reviewers' model counts or skips a layer that the circuit does not have.`
- **To `code-locations.md`**: `prover/fold/specie-fold/src/work_inline_lab.rs` (`direct`, `emit`), the production inline work relation; `prover/validity/src/air/work24.rs` (`Work24Air::eval`); `prover/fold/vendor/plonky2_goldibear/plonky2/src/recursion/cyclic_recursion.rs` (`conditionally_verify_cyclic_proof`, l.129-207).
- **To `spec-statements.md`**: `HIST_MAX_HEIGHT = 2^24 − 2` (SPEC-COMPANION.md:239) as the authoritative height bound the fold enforces.

**Missing from targets**:
- An exported advisory list (GHSA/CVE) for Plonky3 (Polygon and Telos) and plonky2 (Polygon and Telos GoldiBear) covering the period after the bases. It is needed to close A, and is already listed in `missing.md`. It could go under `targets/specie/deps/`.
- The pristine upstream bases (Telos Plonky3 @ cf7bd91, plonky2_goldibear @ 3244adf7) and their Polygon branch points, already in `missing.md`.

**Ambiguities / uncertainties**:
- D wording (see above): I read it as "a relation fixed by the fold circuit or bound to a registered commitment".
- Known operator item recorded once: the checked-in fold VKs, `docs/spec/verifier-profile.json` and the derived fixtures predate the recursion-profile raise (23/59/62). The constant keys argued in D are those of the source circuit, not of the stale pinned bytes. This is known and not filed.

## Coordinator notes (audit-execute run, 2026-12-20)

- Ticked in `security-properties.md`: B (l.55 Height canonicity and bounds), C (l.57 Predecessor public-input carry-forward), D (l.58 Component proof verification and key pinning). A (l.50 Upstream advisory coverage) deferred, left unticked. Grandchild l.56 (Cross-layer height-domain agreement) not ticked; it needs its own label.
- Proposed list additions recorded here only (operator: do not apply in this run): the D rewording (l.58, existing entry; append-only rule means it is surfaced, not edited), the new "Base-branch inner public-input override" sub-property, the two failure modes (feature-gated circuit property; inlined-vs-wrapped component miscounted in the soundness budget), the three code locations (`work_inline_lab.rs`, `work24.rs` `Work24Air::eval`, `cyclic_recursion.rs` l.129-207), and the spec statement HIST_MAX_HEIGHT = 2^24 − 2 (SPEC-COMPANION.md:239).
- Missing-from-targets entries are already in `missing.md`; none added.
