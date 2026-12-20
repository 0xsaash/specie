# Sub-property Audit Run: depth-1 A-D (fork integrity, cyclic IVC, block statement, header fields)

**Batch**: security-properties.md#vendored-proof-system-fork-integrity, #cyclic-ivc-fold-soundness, #block-statement-binding, #header-field-binding (four internal nodes; each argued on its own claim, with its whole subtree in view; children not ticked from this run)

Items audited:
- B (Cyclic IVC fold soundness): the argument closes for the production classed fold. The predecessor is verified under the fold's own verifier data, which every consumer pins natively. Height is `cond*h_prev+1` with a boolean `cond` and a canonical height below 2^24, so the base branch is reachable only at height 1. At the base step, every carried value except R_genesis is overridden by a constant or a genesis-table-checked value. The R_genesis exception is already filed (`genesis-state-root-not-pinned-in-fold-circuit`), so it was not re-filed. Component proofs are verified under circuit constants. Cited: `canonicity.rs build_cyclic_ivc_canonicity_classed` (lines 693-1186), the fork's `cyclic_recursion.rs`, `abi.rs verify_aggregate_impl`, spec #chainagg-step-chaining and #chainagg-base-case-pins.
- C (Block statement binding): the argument closes. One block-wrapper proof is verified under a one-hot selection of baked class verifier data, and its preprocessed commitment is pinned to the class constant. Its height limbs are tied to the canonical bits of the fold height, and its network pair to the genesis-pinned network. Every block PI the aggregate's equalities consume is read at the offset the AIR exports (26, 42, 90, 106, 118, 120, PI_CCB1..PI_NETWORK). The block PIs the fold leaves unread ([24,26), [38,42), [54,90), [94,106)) are constrained inside the same AIR (emission from the height era, owner and message digests shared with the WOTS part). Cited: `canonicity.rs` 693-847, 1106-1120, 1159-1183; `block_tx24.rs` PI table (2810-2837), `public_inputs_fee_msgs_active_slots` and eval 3312-3330, 3922-3934; `wrap.rs` 251-259.
- D (Header-field binding): the argument closes. All 99 header limbs of pow_words feed both the Poseidon2 PoW digest and the in-circuit Blake3 preimage. Non-root limbs are 16-bit range-checked and root limbs are canonical (`c_canonical_msg_word`, band check), the domain tag is fixed and the tail is zero. stateRoot, ringRoot, executionRoot, bridgeRoot, baseFee, hashPrevBlock, nBits, formatVersion and rulesVersion are each tied to an authoritative value. `id_latest` is the Blake3 output, and the external verifier compares it with the node's own header `pow_hash`. Cited: `canonicity.rs` 890-970, `gadgets.rs c_pow_hash_combiner` / `c_canonical_msg_word` / `c_assert_lt_p_band` / `c_blake3_hash`, `header.rs pow_words / pow_hash`, spec #pow-digest-def, #header-identifier-def, #header-fields-and-versions.

Items deferred:
- A (Vendored proof-system fork integrity): the in-tree half was argued and one gap was filed. The node's claim cannot be settled without the upstream bases and an advisory database. The claim is "differ from upstream bases only by documented, soundness-reviewed changes and include every applicable upstream soundness fix released after those bases". Checked in-tree: every `SPECIE LOCAL MODIFICATION` marker maps to an entry. The six advisory dispositions in `validity/vendor/PATCHES.md` match code (FRI shape checks, single-height openings #11, the claimed-value absorption #7, no `MultiField32Challenger`, no lookup tables registered by the fold builders). The #7 canonical-bit fix is present. The recursion core's current logic (verifier-data PI slicing, the unconditional digest/cap connect, `check_cyclic_proof_verifier_data`) is consistent with upstream plonky2 behaviour. Gap filed: the recursion-core records contradict each other and the code (Info). Not settleable: (i) whether the tree differs from Telos Plonky3 @ cf7bd91 and GoldiBear @ 3244adf7 only by the recorded patches, (ii) the intermediate forks' own divergence from Polygon, which the record explicitly leaves undocumented, (iii) completeness of advisory coverage after the bases. Suggested narrower scope: re-dispatch A's two children once pristine bases and an advisory list are under `targets/`. Run `diff -r` per vendored crate first. For advisories, check each GHSA against both the native verifier and the wrap circuit's replay.

Items skipped with reason: none.

Issues filed:
- `audits/aggregate-soundness/issues/plausible/plonky2-recursion-core-edits-recorded-as-type-instances.md` (Info; violates `#vendored-proof-system-fork-integrity/documented-divergence-completeness`)

Out-of-batch findings (not filed; for the coordinator):
- PoW node (`#proof-of-work-and-cumulative-work-soundness/per-block-pow-check-in-circuit`): `c_nbits_to_target` enforces sign bit = 0 and exponent in 1..32. It has no MAX_TARGET bound and no nonzero-mantissa rule. A zero mantissa gives target 0, which a hash cannot meet, so that case is harmless. MAX_TARGET correctness rests only on the node's native header validation, which binds every covered header through the `id_latest` comparison and hashPrev chaining. A proof-only consumer (light client) does not get it from the aggregate. Worth checking under the PoW and proof-only-consumer nodes.
- Weld-completeness node: the `finish_composition` PI-weld gate (`testkit.rs` 1897-2030) has no entry for the production classed fold. The block PIs the fold does not read ([24,26) emission, [38,42) in/out sums, [54,90) owner/spent/message digests, [94,106) fee digest) are neither welded nor waived by any gate. Reading the AIR, they are AIR-internal ties (emission at 3922-3934; owner/message digest shared with `BlockWotsAir` at `block_wots24.rs:372-374`), so nothing found is free. The guard that would catch a future regression is still missing.
- Known (operator), recorded once and not filed: the checked-in fold VKs, `docs/spec/verifier-profile.json` and derived fixtures predate the recursion-profile raise in the source (23/59/62). One rebake is pending.

Unanchored findings: none.

Missing from targets:
- Pristine `telosnetwork/plonky3` @ cf7bd91 and `telosnetwork/plonky2_goldibear` @ 3244adf73897aad38a038531fe2d00168ded50d8. Needed for A: diff each vendored crate (above all `plonky2/src/recursion/`, `fri/`, `gadgets/range_check.rs`, `p3-uni-stark`) to confirm the divergence is exactly the recorded patches. Expected under `targets/specie/deps/` (already in missing.md; still absent).
- Polygon Zero plonky2 and Plonky3 at the forks' branch points. Needed to review the intermediate Telos forks' own divergence, which `validity/vendor/PATCHES.md` says is not documented. One known fork-introduced soundness bug (the vacuous canonical-bit check, PLONKY2-MOD #7) shows the layer matters. Not in missing.md yet.
- An advisory list for Plonky3 and plonky2 (GHSA database export or the operator's `ADVISORIES.md`). Needed for A's "every applicable upstream soundness fix released after the bases"; the in-tree table lists six advisories and gives no cutoff date (already in missing.md as `ADVISORIES.md`).

Items to add to enumeration lists (proposed only; none applied in this run):
- To `security-properties.md` (under vendored-proof-system-fork-integrity): `Intermediate-fork divergence review: the Telos forks' own changes against Polygon plonky2/Plonky3 on code the production verifiers reach (recursion core, range-check and canonical-bit gadgets, FRI index heuristics) are recorded and soundness-reviewed.`
- To `security-properties.md` (under cyclic-ivc-fold-soundness/public-input-weld-completeness): `Classed-fold block-PI disposition: every block-wrapper PI is welded by the fold, exposed, or listed as AIR-internal with the AIR constraint that binds it, and a gate checks this for the production classed fold.`
- To `failure-modes.md`: `Pre-import edits to a vendored fork (applied before the first recorded commit) described as "type instances" or folded into an import note, so neither a per-edit log nor site markers cover them.`
- To `failure-modes.md`: `In-circuit header-limb decomposition duplicated (range-check loop in the fold builder and again inside the hash combiner), with one copy changed to a different width or index range without the other.`
- To `code-locations.md`: `prover/fold/specie-fold/src/canonicity.rs` `c_pin_header_limb`, `c_pin_network_from_genesis`, `lab_selected_block_key`, `build_cyclic_ivc_canonicity_classed` (NET/HIST offset asserts, base-fee select block, `hcanon_bits` ring-slot/height binding); `gadgets.rs` `c_pow_hash_combiner`, `c_canonical_msg_word`, `c_assert_lt_p_band`, `c_bind_height_limbs`, `c_bridge_fold_weld`, `c_all_zero12`; `vk.rs derive_fold_fixed_point_classed` (the goal-common fixed-point check that replaces the ignored `try_build_with_options` success flag); plonky2 fork `recursion/cyclic_recursion.rs` `from_slice` (both copies) and `plonk/circuit_builder.rs add_verifier_data_public_inputs`; `validity/src/header.rs pow_words`; `validity/src/air/block_wots24.rs` 372-374.
- To `spec-statements.md`: none new. #chainagg-public-input-layout, #chainagg-step-chaining, #chainagg-base-case-pins, #chainagg-network-binding, #pow-digest-def and #header-identifier-def cover what this run cited.

## Context loaded

- `security-properties.md` in full; `context/specie/TARGET.md`; `missing.md`; the two earlier sub-property run logs and the three plausible issues (research input only).
- failure-modes.md lines 120-303: the vendored-fork group, "Public inputs not bound end to end", "Cyclic IVC fold accepts a step without...", "Block statement exposed...", "Header fields not bound in-circuit...". Used below as a checklist.
- spec-statements.md: #chainagg-* (layout, PI count, network binding, step chaining, base case, bridge selector, PoW), #header-*, #pow-digest-def, #header-identifier-def, #agg-eq-*.
- Code: `canonicity.rs` (whole file), `gadgets.rs` 140-680, `abi.rs` 55-200, `fold_core.rs` 236-320 and 820-860, `vk.rs` 326-351, `sample_cache.rs` 30-170, `pipeline.rs` 40-160, `wrap.rs` 201-262 and 590-690, `pi_view.rs`, `testkit.rs` 1850-2030; `validity/src/header.rs` 1-250; `validity/src/air/block_tx24.rs` 2800-3130, 3225-3340, 3718-3745, 3900-3990; plonky2 fork `recursion/cyclic_recursion.rs`, `recursion/dummy_circuit.rs` 132-175, `recursion/conditional_recursive_verifier.rs` 80-150, `plonk/circuit_builder.rs` 465-480 and 1365-1385, `gadgets/range_check.rs` 30-65, `fri/recursive_verifier.rs` 386-392; Plonky3 `fri/src/verifier.rs`. Records: both PATCHES.md files, PLONKY2-/PLONKY3-MODIFICATIONS.md, VENDOR-README.md, FORK_COMMIT, and every `SPECIE LOCAL MODIFICATION` marker in both trees.

## Argument summary

### B: Cyclic IVC fold soundness

**Claim (strongest reading).** Let A be any proof bytes that `specie_verify_aggregate` accepts under the pinned fold VK, at height H. Then, except with negligible probability, there is a proof of the same circuit at height H-1 that the same verifier logic accepts, or H = 1 and the step is the genesis base case. The block-H component proofs were also accepted under keys the fold circuit fixes. Adversary: any prover choosing every witness, including `condition`, the inner proof, the dummy proof and its verifier data, the class selectors and all component proofs.

1. **The outer proof is the pinned circuit.** `verify_aggregate_impl` (`abi.rs:104-135`) decodes the VK from the node's pinned bytes. It decodes the proof canonically against `vk.common` and requires both `check_cyclic_proof_verifier_data(&proof, &vk.verifier_only, &vk.common)` and `vk.verify(proof)`. The first compares the last 8+128 PIs with the pinned digest and cap (`cyclic_recursion.rs:210-231`). `vk.verify` enforces the PI count (from common data, 587 per #chainagg-pi-count-and-vk-pin). All consumers reach this function: C-ABI `specie_verify_aggregate`, the daemon's `serve_verify` (`server.rs:153`, `:298`) and the history receipt (`abi.rs:269`). No other aggregate verify path exists (grep over `specie-fold/src`; `prove.rs:490` and `fold_core.rs:661` are prover self-checks).
2. **The predecessor is the same circuit.** `conditionally_verify_cyclic_proof` (`cyclic_recursion.rs:128-185`) connects the inner proof's digest/cap PIs to this circuit's `verifier_data_public_input`, unconditionally. It then verifies `select(cond, inner, dummy)` under `select(cond, own VD, dummy VD)`. When `cond = 1` the predecessor is verified under the outer PIs' VD, which step 1 ties to the pinned key. The goal common data equals the built common: the plonky2 build only warns on a mismatch (`circuit_builder.rs:1374-1378`), and `canonicity.rs:1188` discards the success flag, but `derive_fold_fixed_point_classed` (`vk.rs:336-344`) loops until `data.common == common` and asserts convergence. The pinned VK's common data is that fixed point.
3. **Ordering of the VD tail.** `add_verifier_data_public_inputs` registers digest then cap (`circuit_builder.rs:465-480`). `from_slice` reads them back in that order with NHO-generic offsets. The classed fold registers no PI after line 1025. The NET/HIST offsets are asserted at build (`canonicity.rs:1007-1022`) and match the spec table: network at 149, anchor 151, peaks 163..451, VD 451..587.
4. **Base/recursive selection.** `condition` is `add_virtual_bool_target_safe`. `new_height = cond*inner_h + 1` (line 1084) is connected to the height PI. `c_canonical_msg_word(new_height)` (line 1106) and `c_hist_height_bits(new_height)` (line 1091) give canonical 31-bit decompositions, the latter forcing bits 24..30 to zero, so 1 ≤ height < 2^24 with no field wrap. Induction on accepted proofs: the base step has height 1, and a recursive step has height = predecessor + 1 ≥ 2. So `cond = 0` is reachable only at height 1, and `cond = 1` never yields height 1. Holds against a prover choosing `cond`.
5. **Dummy-branch containment.** At `cond = 0` the dummy proof and its VD are free witnesses (upstream `dummy_proof_and_vk`), so every inner PI is free. Each inner PI the fold reads is either multiplied by or selected on `cond`, or pinned to a constant on all steps:
   - `inner_latest` → `r_in` (mul by cond; line 1043)
   - `inner_q_latest` → mul; `q_initial` is pinned to `q_genesis_at(ring_depth)` at every step (977-984)
   - `inner_id_latest` → mul; `id_initial` is constrained by `c_pin_network_from_genesis` to equal one row of the pinned genesis table (one-hot safe booleans, Σ = 1, `sel*(id - gid) = 0`)
   - `inner_cum` → mul (1075)
   - `inner_height` → mul
   - `inner_peaks` → `c_select12(cond, ...)`, otherwise F_1 derived from `id_initial` (1096)
   - `inner_bf/pl/load` → `select(cond, ..., BASE_FEE_GENESIS / 0)` (1169-1172)
   - `inner_reg/null_latest` → `mul_add(cond, ...)` in `c_bridge_fold_weld`; `reg/null_initial` are pinned to `Registry::seeded` / `Nullifier::seeded` roots at every step (`gadgets.rs:184-186`)
   - `inner_network` → connected to `network`, which the genesis table pins from `id_initial` (1061-1065)
   - **`inner_initial` → `initial_root` (R_genesis): not muxed and not pinned. This is the already-filed Info gap. Native `abi.rs:142` compares it with the node's constant.** Not re-filed.
6. **Carry-forward at `cond = 1`.** Each "initial" PI equals the predecessor's (`connect`, lines 1041, 1048, 1055, 1131-1132, network 1063). Each entering value is the predecessor's "latest" PI. The cum-work limbs of the predecessor are 16-bit, because each step outputs `le_sum` of 16 boolean bits (1079-1081). Nothing carried comes from a free witness.
7. **Component proofs under fixed keys.** Block: one proof `p` is verified against `lab_selected_block_key(class_sel, block_wrap_vds)`. All VDs are `constant_verifier_data`, the selectors are safe booleans with Σ = 1 (706-710), and the class commons are asserted equal at build (697). The bridge aggregate uses `constant_verifier_data(bi.agg_vd)` (821). Work is inlined as constraints (`work_inline_lab::direct`). The ring is an in-circuit Poseidon2 path (851-872). There are no witnessed VDs on the production path. The `bridge_n12`, `n12` and `direct` builders do witness VDs (`add_virtual_verifier_data`), but `FoldCore::new` (`fold_core.rs:298-300`) builds only the classed variant.

**Failure-mode cross-check.** I checked each failure mode in the "Cyclic IVC fold accepts a step without..." group. All are addressed except "base-case values supplied as witness": R_genesis, already filed. "Cyclic common-data fixed point not checked" is addressed via `vk.rs` (the ignored `_s` is compensated). "Height ... non-boolean condition" is addressed by `bool_target_safe`.

**Confirm/refute.** Mutation tests, each of which should make an otherwise honest negative test pass:
- Set `cond=0` with `height=2` (should be unprovable).
- Replace `builder.mul(condition, inner_cum[g])` with `inner_cum[g]` and prove a base step with a forged inner cum (should become provable, showing the mul is load-bearing).
- Drop `check_cyclic_proof_verifier_data` from `abi.rs` and present a proof of a different cyclic circuit with the same common data (should become accepted).
- Existing: the `consensus_gate` suite in `specie-fold/tests`.

### C: Block statement binding

**Claim.** For each covered block H, the aggregate attests exactly: there is a trace satisfying the designated class block AIR (`BlockWotsAir` over `BlockAir{economics, derive_emission}`), with the class's canonical preprocessed table, at public inputs whose height limbs encode H and whose network pair is the network of the pinned genesis. The aggregate's equalities hold on those PIs.

1. **Which statement.** The class wrapper (`wrap.rs verify_membership_block_proof_with_pi`) registers the inner PIs as its first `bundle.pis.len()` PIs, in AIR order (251-256). It then registers the 8 preprocessed-commitment PIs connected to the witnessed commitment (257-260). The AIR constraints enter the wrapper as circuit structure (`get_symbolic_constraints`), so the class VD digest fixes them. The fold pins the last 8 PIs to `canonical_preproc[class]` constants (837-847). The fold reads block PIs only at offsets below `PI_NETWORK+2 = NUM_PIS` (`block_tx24.rs:2836-2837`), so no statement read overlaps the preprocessed tail. `class_blocks` is one proof `p` replicated, so the Σ sel_i·pi_i reads equal `p`'s PIs exactly.
2. **Offsets.** The fold's literal offsets match the AIR's exported layout and the PI builder:
   - `ccb_off = 26` = `2*N2+2`
   - `opdig_off = 42` (op digest d, after `ain/aout` at 38..42)
   - `matured_off = 106` = `PI_MATURED`
   - `PI_FEE = 90`, `PI_HEIGHT = 118`, `PI_BRIDGE_OP_DIGEST = 120`, and the named PI_* constants for the rest
   These agree with `public_inputs_fee_msgs_active_slots` (3009-3120) and with eval's reads (3312-3330).
3. **Authenticated height.** The block's height limbs are connected to `le_sum(hcanon_bits[0..16])` and `le_sum(hcanon_bits[16..32])` (`c_bind_height_limbs`, line 1119). These are the canonical bits of the fold height (B.4). The AIR uses `PI_HEIGHT + 2^16·PI_HEIGHT+1` for the salt, era, expiry and fork domain (3726, 4044, 4152, 4336-4394). The ring slot is tied to the low `ring_depth` bits of the same canonical decomposition (1107-1111).
4. **Network.** The block's `PI_NETWORK` pair is connected to the fold `network`, which is pinned from `id_initial` by the genesis table (1065-1072, #chainagg-network-binding). The bridge aggregate's network/height are bound to the same values under `bridge_sel` (1149-1156).
5. **Aggregate equalities.**
   - Entering root = predecessor `r_latest` (B.6); exiting root = stateRoot.
   - Ring push leaf = `perm(ccb, has2·ccb1)`; ring pop leaf = `perm(matured, has2mat·mcb1)` (877-888). The AIR constrains `has2` and `ccb1` (3345, 3756-3759) and `has2mat` and `mcb1` (3441-3442, 3764-3768).
   - Parent base fee/occupancy = predecessor values or genesis (1159-1176). The AIR binds them to the base-fee model (3983-3986) and derives `PI_FEE` (4035-4036).
   - The op digest feeds executionRoot. `bridgeOpDigest` feeds the bridge weld.
6. **Unread block PIs.** [24,26) emission, [38,42) ain/aout, [54,66) owner digest, [66,78) spent_cin, [78,90) msg digest, [94,106) fee digest. Emission is forced equal to the era table selected from the height (3922-3934, `economics && derive_emission` true in production, `fold_core.rs:831`). The owner and message digests are read by both the block part and the WOTS part of `BlockWotsAir` (`block_wots24.rs:372-374`), so they tie two computations inside one AIR. The rest are outputs the AIR computes from its trace. None is an AIR input that the fold should have anchored. Their in-AIR correctness is the out-of-scope ledger-rule question. The argument closes under the scope paragraph's division.

**Failure-mode cross-check.** I checked each failure mode in the "Block statement exposed..." group:
- PI count/order/overlap: point 1.
- Height via field reconstruction without range checks: the production fold uses canonical bits; the field-only variant is the test-only `c_bind_height_limbs_field_only_for_test`.
- Ring slot from authenticated height: point 3.
- Network from bound genesis: point 4.
- Upper base-fee limbs forced zero: 1177-1178.
- Matured-coinbase bits: point 5.
- execRoot accumulator: offset 42 is the op digest d that `public_inputs_fee_msgs_active_slots` builds per def:execroot.

Padding inertness and native premises are separate children; I did not argue them.

**Confirm/refute.** Two fault injections:
- Swap `opdig_off` to 54 (the owner digest). An honest block should become unprovable (header execRoot mismatch). If it still proves, the weld is not load-bearing.
- Remove `c_bind_height_limbs` and prove a block whose AIR height ≠ fold height (should become provable).

### D: Header-field binding

**Claim.** Every header field the aggregate exposes or relies on equals, in-circuit, the corresponding bytes of the 292-byte header whose `hashPow` is the exposed `id_latest`. For non-tip blocks, it is the header whose `hashPow` is the next block's `hashPrevBlock`. The fields are the state, ring, execution and bridge roots, baseFee, hashPrevBlock, nBits, formatVersion and rulesVersion. Height is not a header field. It is bound through the block PI (C.3) and the native comparison.

1. **One limb stream drives both hashes.** `pow_words` (108 targets) has `[0] = DOM_POW` and limbs 99..108 forced to 0 (890-896). `c_pow_fold` folds all 108 into the Poseidon2 digest. `c_pow_hash_combiner` serializes limbs 1..99 as header bytes and then the 12 digest limbs (`gadgets.rs:453-513`). Neither hash has a separate copy of the header.
2. **No aliasing.**
   - Non-root limbs (1..41, 53..59, 95..99: nVersion, hashPrev, payloadRoot, nTime, nBits, nNonce, rulesVersion, extraNonce, baseFee) are `split_le(.., 16)`, both in the builder (897-900) and again in the combiner. Each therefore contributes exactly the two LE bytes of a 16-bit value. This matches `header.rs pow_words` (`u16s`, `bytes16`).
   - Root limbs go through `c_canonical_msg_word`. That is a 31-bit split plus `c_assert_lt_p_band`, which rejects bits 24..30 all set with nonzero low bits, i.e. every value ≥ p = 2^31-2^24+1. The top bit is a constant 0. So the 4 LE bytes are the canonical residue, matching native `root()`, which rejects limbs ≥ p.
   - The byte count is 4 + 4 + 100 + 192 + 48 = 348, the same as native `pow_hash`. `DOM_POW_OUTER` is big-endian in both, and the length is LE in both.
3. **Blake3.** This is the single-chunk path. Flags are CHUNK_START on the first block and CHUNK_END|ROOT on the last. Counter is 0. The block length is 64, and 28 on the final block. Message words are LE. Every bit entering `c_u32_add` and the XORs is boolean: from `split_le`, from constants, or from XORs of booleans. `c_u32_add` takes ≤ 3 terms with 18-bit splits, which is exact mod 2^32. `id_latest[g] = le_sum(out[g/2][16(g%2)..])`, i.e. LE 16-bit groups (#chainagg-public-input-layout). The non-production `c_blake3_pow` lane is unused.
4. **Field-by-field anchor.** Each check is tied to an authoritative source (AUDIT-GUIDE §8):
   - stateRoot ↔ `new_root` from the block PI, which is also the `r_latest` PI. Native compares it with the node header stateRoot (`abi.rs:145`).
   - ringRoot ↔ `ring_q_new`, the ring path from the carried `q`, which is also the `q_latest` PI.
   - executionRoot ↔ the block op digest.
   - bridgeRoot ↔ `c_bridge_root(reg_latest, null_latest, block_digest)`, which is also the reg/null latest PIs.
   - baseFee ↔ block `PI_FEE` limbs, with limbs 2,3 forced to 0. These are also the bf_lo/hi PIs.
   - hashPrevBlock ↔ `id_in`, which is the predecessor `id_latest`, or the genesis-table-pinned `id_initial` at the base step.
   - nBits ↔ `c_nbits_to_target` → work statement target → bitwise `hash ≤ target`.
   - formatVersion and rulesVersion ↔ `c_pin_header_limb` constants (`FORMAT_VERSION = RULES_VERSION = 1`). The pin compares `limb + 2^22` with `2^22 + value`, which is field equality.
   - payloadRoot, nTime, nNonce and extraNonce are hashed only. That is the documented non-binding (a separate child).
5. **External anchor.** `abi.rs:151-155` computes `pow_hash` of the node-supplied tip header. `.ok_or(5)` rejects a non-canonical root rather than taking the all-zero `Header::id()` sentinel. It then requires equality with `id_latest`. By Blake3 collision resistance, the circuit's tip header bytes equal the node's header. hashPrev chaining extends this to every ancestor, given the node's own parent-link validation (a node-side child).

**Failure-mode cross-check.** I checked each failure mode in the "Header fields not bound in-circuit..." group:
- Limb range/canonicity: point 2.
- Excluded limbs or tail: point 1.
- Non-production lane: point 3.
- Root equality, and bridgeRoot not constant in the bridge lane: point 4. bridgeRoot is zero only when `bridge.is_none()`, and production passes `Some`.
- Version pins and baseFee ↔ derived fee: point 4.
- Sentinel id: point 5.
- Parent link: point 4.

**Confirm/refute.** Fault injection: drop the `split_le` loop at `canonicity.rs:897-900`. The combiner still splits non-root limbs, so binding should survive; this demonstrates the duplication. Then also change the combiner's non-root branch to an 8-bit split. A header whose limb ≥ 2^16 should then become provable, which shows the combiner split is load-bearing. Test: `fold_core.rs` `precheck_header_canonicity_gates_the_three_welds`, plus a negative where a root limb is p + x.

### A: Vendored proof-system fork integrity (deferred; partial evidence)

- Markers: there are 16 `SPECIE LOCAL MODIFICATION` markers in the plonky2 tree and 17 in the Plonky3 / p3-uni-stark tree. Each maps to a numbered entry (#1, #6, #7, #8, #10-#13; P3 #1-#11). Entries without markers: PLONKY2 #2 (`arithmetic.rs`) and #3 (`serialization/mod.rs`), both VK-neutral. There are also Plonky3 FRI shape checks listed only in the PATCHES.md table (`fri/src/verifier.rs:36-40, 63-65, 148-150`), which the code does perform.
- Records vs code: `recursion/` has no KoalaBear instances and no markers. VENDOR-README claims "NHO=8 cyclic-recursion fixes"; PATCHES.md claims type instances only. Filed (Info). The current recursion logic is consistent (see the issue and B.2-3).
- Advisory dispositions, each matched against code:
  - GHSA-m23j: count checks (`verifier.rs:36-40`).
  - GHSA-f69f: `verify_query` single-height check (`:106-111`) and `native.rs`.
  - GHSA-vrmm: `two_adic_pcs.rs:271`, `:401`, replayed in `wrap.rs`.
  - GHSA-3g92: `mmcs.rs:125` width check.
  - GHSA-vj64: no `MultiField32Challenger` in `specie-fold` or `validity` src.
  - GHSA-hj49: no lookup-table registration in `specie-fold/src`. `LookupGate` and `LookupTableGate` are only deserializable through `SpecieGateSerializer`, so the pinned VK's gate list decides the matter; I did not decode the VK binary here.
- Not settleable without upstream: the byte-level divergence, the intermediate-fork divergence and the completeness of post-base advisories. Hence deferred.

## Ambiguities / uncertainties

- "Upstream bases" in A could mean the Telos forks only, or Polygon upstream as well. I read the stronger claim, Polygon fixes included, because the GoldiBear layer has already introduced one soundness bug (PLONKY2-MOD #7).
- C's division between "block AIR statement" (in scope via its PIs) and "ledger value rules" (out of scope) leaves the AIR-internal derivations of emission and digests to supply-integrity. I treated the unread PIs as closed on that basis.
