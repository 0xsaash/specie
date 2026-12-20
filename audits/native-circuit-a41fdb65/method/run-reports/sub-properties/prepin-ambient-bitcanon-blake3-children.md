# Sub-property Audit Run: preprocessed pin, ambient scoping, canonical bit gadgets, outer BLAKE3

**Batch**: four grandchildren in `security-properties.md`: line 150 (under Fixed circuit structure), line 152 (under No ambient context), line 160 (under Field and Word canonicality agreement), line 164 (under Hash-primitive agreement). Each was argued from its own code. No parent verdict was relied on.

Items audited:
- A (Preprocessed commitment pinned on every verify path): **the argument closes.** Every chain-facing path pins the designated preprocessed commitment:
  - Node aggregate verify (in-process or daemon) uses the compiled-in fold VK (`FoldVkFor`, `CheckFoldVkDigest`) plus `check_cyclic_proof_verifier_data`.
  - In the fold, the block wrap exposes the inner STARK's transcript- and Merkle-bound preprocessed commitment, and the fold equates it to the per-class `canonical_preproc` muxed by the same one-hot `class_sel` (`canonicity.rs:837-847`).
  - The bridge aggregate pins `d_bb` on the stage-1 wrap and `D_release` on every batch slot. The native release screen pins the same `D_release` suffix.
  - The native Plonky3 verifier re-derives the commitment from the AIR (`verify_inner`); it is used only prover-side.
  - No production composition verifies a STARK without a pin.
- B (Ambient context is scoped per block and per thread): **gap, filed as Info.** The signing domain and slots are scoped by RAII guards. Header base fee and parent triple are restored only by a hand-written `restore()`. That call is skipped on 21 early returns in `try_build_block_with_batch_witnesses` and on every panic in both build paths, so one block's values carry over on that thread. No current effect: every production reader sets the values first, and the constraints pin them. No cross-thread read was found.
- C (Canonical bit-decomposition gadgets): **the argument closes.** Every production decomposition of width ≥ 31 carries a sound canonical check:
  - fold `c_canonical_msg_word` and `c_hist_height_bits` (`c_assert_lt_p_band`);
  - vendored `low_bits(.., false, 31)` → `assert_canonical_bits`, in `wrap.rs` (PoW and query index) and in the plonky2 FRI recursive verifier, where `are_noncanonical_indices_ok` is false for KoalaBear;
  - AIR `word_cmp24` and `bridge_block24::check_canon` (is-max/inverse gadgets) and the block-AIR message-lane band.

  All other splits are ≤ 30 bits, or recombine as separate ≤ 16-bit halves or bytes (base-fee-next 32-bit columns). `split_low_high` has no production caller.
- D (Outer BLAKE3 agreement): **the argument closes.** For the fixed 348-byte stream, `c_blake3_hash` / `c_blake3_compress` / `c_blake3_g` match BLAKE3. I checked:
  - IV, message permutation, G order and rotations (16/12/8/7 as `rotr`), 7 rounds;
  - mod-2^32 adds (18-bit splits, ≤ 3 terms), XOR booleanity, the state layout and the output `v[i]^v[i+8]`;
  - chunk counter 0, CHUNK_START on block 0, CHUNK_END|ROOT on the last block, last block_len 28, zero padding.

  The byte stream equals native `PowHash` and Rust `Header::pow_hash` byte for byte: DOM_OUTER BE, LE32(292), the 292 header bytes rebuilt limb-wise LE in serializer order, and the 48-byte canonical LE digest. `pow_words[0]` is pinned to DOM_POW, and the id groups match `id_groups_kb`.

Items deferred: none.

Items skipped: none.

**Sub-leaves identified**:
- Inside A: `Node aggregate verifier uses only the pinned fold VK on both the in-process and daemon paths` — holds. FoldVerifier → `FoldVkFor` and `CheckFoldVkDigest` at init (`init.cpp:441`). The daemon's VK is bound to the pin (`CheckVerifyVk` / `PreflightVkDigest`, per the existing daemon issue).
- Inside A: `Wrap-exposed preprocessed commitment is the transcript-observed, Merkle-verified commitment` — holds. In `wrap.rs:243-260, 431-451`, the same `preproc_commit_t` targets are observed, exposed as the last 8 PIs, and connected to the Merkle root of the preprocessed openings.
- Inside A: `Designated per-class commitment equals the AIR-derived commitment` — holds by construction. The pin is taken from an honest sample proof (`fold_core.rs:254-258`, `gen_fold_vk.rs:33-34`, `sample_cache::fresh`). `prove_with_challenger` commits `air.preprocessed_trace()`, whose only per-block inputs are `segs` (fixed per class) and `ops[0] == CoinbaseInsert` (later CoinbaseInserts are remapped in both prover paths). Any drift only changes the prover's own VK, which the node's pinned digest then rejects (a completeness concern, not soundness).
- Inside A: `Bridge aggregate pins (d_bb stage-1, D_release per batch slot) agree with the native release screen` — holds (`pipeline.rs:857-881`, `vk.rs:207-222`).
- Inside A: `Ring and work STARK wraps are not verified in the production classed fold` — observed. The ring and work checks are inlined (`canonicity.rs:850-873`, `work_inline_lab::direct`), so `ClassSet::ring_canonical_preproc`, `work_wrap_vd` and `ring_wrap_vd` are dead inputs to the circuit. No pin is needed because there is no proof.
- Inside B: `Signing domain and slots are RAII-scoped` — holds (`TraceDomainGuard`, `TraceSlotsGuard`, `prove.rs:101-116, 245-250`).
- Inside B: `Base fee and parent triple reset on every exit` — **fails** (filed).
- Inside B: `No trace context is read on a thread other than the one that set it` — holds. The fan-outs are `trace_check` (only `air.eval`), `xmss_w24` leaf generation (wallet keygen, context-free), the rayon DFT in `config.rs` (context-free), and the daemon verify threads (`specie_verify_aggregate` only).
- Inside C: `Vendored assert_canonical_bits is sound for KoalaBear` — holds. EXP0=31, EXP1=24 const-asserted. The check is (hi_popcount−7)·y − 1 multiplied by lo_sum = 0, with y an unconstrained inverse_or_zero: a dishonest y only forces lo_sum = 0.
- Inside D: `Header byte reconstruction from limbs equals Serialize` — holds (limb order 1..99 equals serializer field order; root and digest limbs pass the canonical 31-bit band).

**Context loaded**:
- Docs: AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (part), SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`; `security-properties.md` header and lines 140-170.
- failure-modes.md lines 48, 109, 212, 224, 227, 290, 311, 317-322, 344-347, 383, 461.
- code-locations entries for blake3_pow, the uni-stark verifier and prover, `abi.rs`, `canonicity.rs` (ClassSet, preproc pin), `pipeline.rs` preproc commitments, `sample_cache`, `fold_core`, `trace_check`, `gadgets.rs` (blake3), and the signing_domain trace context.
- Prior runs consulted as research: `pi-interp-crosscomp-fixedstruct-ambient-children`, `canonicity-limb-intwidth-hashprim-children`, and grep hits in the header-binding / steplink runs. Existing issue consulted: `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs`.
- Code read fresh:
  - `p3-uni-stark/src/verifier.rs` (full) and `prover.rs:95-135`; `plonky3/fri/src/two_adic_pcs.rs:162-180`;
  - `wrap.rs:200-520`; `canonicity.rs:614-880, 890-945, 1060-1125`; `pipeline.rs:560-575, 695-715, 840-905, 1245-1275, 1510-1570`; `fold_core.rs:240-330, 516-560, 667-870`;
  - `prove.rs:100-118, 240-250, 500-555, 800-1180`; `abi.rs:1-300, 340-570, 600-790`; `vk.rs:1-260`; `sample_cache.rs:1-140`; `server.rs:122-162, 340-410`; `trace_check.rs:95-140`; `work_inline_lab.rs`;
  - `gadgets.rs:48-51, 259-520, 600-625`;
  - vendored plonky2 `split_join.rs`, `range_check.rs`, `split_base.rs:25-40`, `base_sum.rs:37-41`, `fri/recursive_verifier.rs:95-101, 255-300, 386-392`, `hash_types.rs:85-125`;
  - `block_tx24.rs:1160-1175, 1336-1400, 1591-1601, 2160-2180, 2425-2450, 3095-3115, 3237-3282, 3940-4040, 4210-4245, 4505-4517`; `bridge_block24.rs:157-164, 1866-1935, 2010-2012`; `word_cmp24.rs:150-190`; `base_fee_next_model.rs:1-80`; `work24.rs:1-80`; `xmss_w24.rs:140-195`; `header.rs:18-68, 88-225`;
  - node `blake3_pow.cpp` (full), `block.h:50-73`, `block.cpp:40-56`, `consensus_constants.h:31-33`, `aggregate_verifier_fold.cpp`, `release_verifier_fold.cpp`.

## Argument summary

### A: Preprocessed commitment pinned on every verify path

**Claim (strongest reading).** For every proof a chain-facing verify path accepts, the preprocessed (selector) commitment the constraints are evaluated against is a fixed value designated by the AIR. It is never a value carried in the proof. Adversary: any prover, plus a bridge registrant or relayer for release proofs.

1. **Native Plonky3 verifier** (`p3-uni-stark/src/verifier.rs:verify_inner`, lines 134-143, PLONKY3-MODIFICATIONS #1).
   - It recomputes `pcs.commit(air.preprocessed_trace() or zero column)` over `trace_domain(degree)` and rejects `PreprocessedMismatch` on any difference.
   - It does so before the transcript observes the commitment.
   - A wrong `degree_bits` panics in `commit` (`assert_eq!(domain.size(), evals.height())`). `verify_with_challenger` maps the panic to a reject; `verify_for_fold` propagates it.
   - `verify_with_preprocessed` ignores its `_vk` argument and calls `verify`, so it pins too.
   - Production use: prover-side sanity only (`pipeline.rs` `verify_for_fold as verify`). The node never verifies a STARK natively.
2. **Node aggregate verify** (`abi.rs:verify_aggregate_impl`).
   - The VK comes from `FoldVkFor(rules_version, ring_depth)` (`aggregate_verifier_fold.cpp:33-37`), compiled from `fold_vk.gen.h`, and its digest is checked at init (`init.cpp:441`).
   - `check_cyclic_proof_verifier_data` binds the inner cyclic verifier data to that VK, and `vk.verify` uses the VK's `constants_sigmas_cap`. So the plonky2-level preprocessed data is the pinned VK's.
   - The daemon path verifies under its baked VK, which the node binds to the same pin. This is recorded in the existing daemon issue, which concerns rulesVersion selection and rc mapping, not the pin.
   - Receipts reuse `verify_aggregate_impl`.
3. **In-fold block wrap.**
   - `verify_membership_block_proof_with_pi` (`wrap.rs:243-260`) witnesses the proof's preprocessed commitment as `preproc_commit_t`, observes it in the in-circuit transcript after the trace commitment, and registers it as the last 8 public inputs, after the STARK PIs.
   - For every query, the preprocessed row's Merkle path is hashed and `connect`ed to the same `preproc_commit_t` (`wrap.rs:431-451`).
   - The preprocessed openings feed the reduced-opening sum (`wrap.rs:494-505`), and the OOD evaluation is checked natively against the wrap's fixed AIR instance.
   - The classed fold computes `Σ class_sel[i]·p.public_inputs[len-8+k]` and connects it to `Σ class_sel[i]·canonical_preproc[i][k]` (`canonicity.rs:837-847`). `class_sel` is one-hot (`:700-710`) and is the same selector that muxes the class VK (`lab_selected_block_key`), so the pin and the VK always refer to the same class.
   - The inner `degree_bits`, query count and `log_max_height` are circuit constants of each class wrap.
4. **Designation.**
   - `canonical_preproc[i]` is the commitment of an honest sample proof for class i (`fold_core.rs:254-258`; `gen_fold_vk.rs:33-34`; `sample_cache::fresh` asserts that the wrap suffix equals the STARK commitment).
   - The honest prover commits `air.preprocessed_trace()` (`prover.rs:105-121`).
   - `BlockAir::preprocessed_trace` (`block_tx24.rs:3237-3273`) depends only on `depth`, `segs` and which `ops` are `CoinbaseInsert`. Both production builders map every CoinbaseInsert after index 0 to OutputInsert (`fold_core.rs:828-829`, `prove.rs:1131-1132`), and `segs` is fixed per class.
   - The forge seam (`forge_preprocessed_cell`) exists only under `test-fixtures`, which production `Cargo.toml` enables only through dev-dependencies or the `test-seams` feature.
   - The designated table is therefore the AIR's own table, and the node pins it transitively through the fold VK digest.
5. **Bridge aggregate and releases.**
   - `bridge_block_uniform_circuit` pins the stage-1 bridge-block wrap's preprocessed suffix to `d_bb` (`pipeline.rs:866-868`), the commitment of the zero column the AIR-less bridge-block uses (`:701-712`).
   - Every batch slot pins its wrap's suffix to `D_release` unconditionally (`:877-880`), and `vk_commit` is welded to the stage-1 summary under `active`.
   - The native screen `verify_batch_burn_wrap` pins the same suffix at `BATCH_NUM_PIS` (`vk.rs:207-222`). The stateful prover (`prove.rs:1087-1092`) applies the same pin.
   - The release wrap VK itself is registrant-designated through `vk_commit`. That is the threat-model design: the adversary designates its own release VK. Native and circuit treat it identically.
6. **Coverage of compositions.** The production fold builder is `build_cyclic_ivc_canonicity_classed`. The direct and transition builders verify block proofs under virtual VDs without the pin, but they are test-only and are not reached from `FoldCore`, the ABI or `gen_fold_vk` (prior run B, rechecked by grep for callers). Ring and work are evaluated inline, so there is no wrap to pin.

Failure modes 317-319 checked: no pin missing on any production path. The expected commitment comes from the same AIR, degree and config (`make_config2` under the frozen FRI mode). The width-only check is not used: `verify_inner` compares commitments, not just widths.

Known pending rebake: the checked-in fold VKs, `verifier-profile.json` and derived fixtures predate the recursion-profile raise (23/59/62). Recorded once as known; not pursued.

### B: Ambient context is scoped per block and per thread

**Claim.** Trace context set for block N is used only while building block N's trace, on every thread that reads it, and is reset on every exit, including panics.

1. **Inventory.** Production thread-locals: `TRACE_DOMAIN` (`signing_domain.rs:88-104`), `TRACE_SLOTS`/`LAST_SLOTS`, `TRACE_BASE_FEE`, `TRACE_PARENT` (`block_tx24.rs:1165-1170, 1591-1601`). The forge and escape cells and `FORGE_IGNORE_CAPS` are behind `test-fixtures`. `prove.rs:20`, `prove.rs:159` (fault-injection), `wrap.rs:142` (wit_log) and `native.rs:303` are not trace context.
2. **Domain and slots: RAII.** `TraceDomainGuard::set(net, height)` is used at `fold_core.rs:685` (whole `fold`), `prove.rs:812` (`build_block_from_body`) and `:892`. `TraceSlotsGuard::set(slots)` is used at `fold_core.rs:814` and `prove.rs:600, 968`. Their `Drop` restores the previous value on return and on unwind. `effective_slots` prefers `TRACE_SLOTS` (always set by the guard in production) over `LAST_SLOTS`.
3. **Base fee and parent: manual.** They are set at `fold_core.rs:819-821` and `prove.rs:1000-1002` and restored by a `restore()` closure on enumerated exits only. The step "reset on every exit" fails on panics in both paths and on 21 early returns in `prove.rs:1011-1123`. The leaked values persist on the thread: the caller `catch_unwind`s at `prove.rs:894`, `abi.rs:397` and `abi.rs:637` do not reset them, and the bundle path does not poison the prover.
4. **Why no current effect.**
   - Readers (`block_tx24.rs:2171, 2432, 3109`) are reached in production only after a set (`fold_core.rs`, `prove.rs`, and the bake samplers at `pipeline.rs:1392, 1884`).
   - The AIR and fold pin `PI_FEE` to the header baseFee and `PI_PARENT_*` to the inner aggregate or genesis (`block_tx24.rs:3983-3986`, `canonicity.rs:920-927, 1159-1176`). A stale value could only produce `BlockTraceUnsatisfiable`.
   - Filed as Info: `trace-base-fee-parent-thread-locals-not-restored-on-early-return-or-panic`.
5. **Threads.**
   - `trace_check::check_trace` fans out with `thread::scope`, but workers only run `air.eval`, which reads no thread-local.
   - `xmss_w24` leaf generation is wallet keygen.
   - The rayon DFT (`config.rs`) is context-free.
   - The daemon's proving runs on the accept loop thread. Its verify threads call only `specie_verify_aggregate`, which reads no trace context.
   - The bake's `TraceDomainGuard(Mainnet, 1)` scopes the sample and dummy builds. Their PI values do not affect the circuit structure or pins, and dummy bridge aggregates are unwelded when `bridge_sel = 0`.
   - No reader runs on a thread where the value is absent.

Failure mode 322 (ambient context crossing a thread or panic boundary): the panic half applies to base fee and parent (filed); the cross-thread half does not apply.

### C: Canonical bit-decomposition gadgets

**Claim.** Every in-circuit decomposition (fold, wrap, vendored plonky2 recursive verifier, consensus AIRs) whose width is ≥ 31 bits for KoalaBear, p = 2^31 − 2^24 + 1, admits only the canonical bit pattern of each field element.

1. **Primitive.** `split_le(x, n)` uses `BaseSumGate<2>` with `num_limbs = min(log_floor(p−1, 2) = 30, routed−1)`, so each gate sum is < 2^30 < p. Excess limbs are asserted zero and the recombination is connected to `x`. For n ≤ 30 the integer is < p, so the pattern is unique. For n = 31, x and x+p both decompose when x < 2^24 − 1.
2. **Every production width-31 site has a canonical check.**
   - `gadgets.rs:388` `c_canonical_msg_word` = `split_le(.,31)` + `c_assert_lt_p_band`: Π bits[24..30] · Σ bits[0..23] = 0. This rejects exactly [p, 2^31). Used for header root limbs, digest limbs (`:477, :488`) and the fold height (`canonicity.rs:1106`).
   - `gadgets.rs:421` `c_hist_height_bits` = 31-bit split + band + bits 24..30 = 0 (`canonicity.rs:1091`).
   - `wrap.rs:320, 384` `low_bits(.., false, EXP0=31)` → `assert_canonical_bits`. For KoalaBear (EXP0 31, EXP1 24, const-asserted at `hash_types.rs:119-124`): d = hi_popcount − 7, y = inverse_or_zero(d), (d·y − 1)·lo_sum = 0. This is sound for any y and complete for the honest y.
   - Vendored `fri/recursive_verifier.rs:274` `low_bits(x_index, n_log, are_noncanonical_indices_ok, F::bits()=31)`. Here `num_ambiguous = 2^24 − 1`, p_ambiguous ≈ 2^-7, which exceeds rate·1e-5, so the flag is false and the check is applied.
3. **Narrower sites.**
   - `c_u32_add` 18 bits (≤ 3 terms of 16 bits plus a 2-bit carry).
   - cum-work 17 bits (`canonicity.rs:1078`).
   - `pow_words` and nBits 16 bits.
   - Ring slot `ring_depth` (7) bits; it is also welded to the canonical height bits.
   - FRI PoW `assert_leading_zeros` → `range_check(31 − pow_bits)`.
   - `merkle_proofs.rs:238` (a constant index).
   - `c_slot_opening_root` ≤ 30 bits (test-only callers in `testkit.rs`).

   `split_low_high` has no fold caller. `exp(base, exponent, num_bits)` has no production caller.
4. **AIR level (production AIRs).**
   - `word_cmp24::emit_word_lt` (LB = 31, via `nonmem_order24`): is_max ∈ {0,1}, is_max·(high−127) = 0, (high−127)·inv = 1 − is_max, is_max·low = 0. This forces value < p.
   - `bridge_block24` `check_canon` is the same, gated by `cmp_rows`. Its D bits are used only as a 16-bit low half and a 15-bit high half in exact integer equations with borrow; bits 29 and 30 double as sign bits on `in_bw` rows.
   - Block-AIR message lane: MWLO 16 + MWHI 15 bits, z·low24 = 0, (7 − top)·inv = 1 − z. With z = 1 the value is ≤ 127·2^24 = p − 1. With z = 0, top ≠ 7. Every assignment gives a value < p.
   - Base-fee-next 32-bit columns (`BFN_BB`, `BFN_DELTA`, `BFN_RAW`) are recombined only as 8-bit bytes or 16-bit halves (`block_tx24.rs:3956-4038`). The widest single field recombinations are 29 bits (pl, e, aval) and 27 bits (rem, e3).
   - `header_pow24` (with its own band check) is non-production.

Failure modes 344-347 checked: no raw 31-bit split without a band, no call site passes `true` for KoalaBear, the canonical check is not mis-signed, and no low/high split of width ≥ 31.

### D: Outer BLAKE3 agreement

**Claim.** For every node-valid header, the in-circuit `c_pow_hash_combiner` outputs the same 32 bytes as native `PowHash` (C BLAKE3) and Rust `Header::pow_hash` (blake3 crate).

1. **Preimage.**
   - Native: `blake3_pow.cpp:PowHash` hashes `DOM_OUTER` BE (0x5350504F = 1397772367), LE32(292), `Serialize()` (292 bytes, layout in `block.cpp:40-56` with `OFF_*` from the generated constants), and `WordToBytes(PowDigest)`, 48 bytes of LE limbs.
   - Rust `header.rs:198-208` is identical.
   - Circuit (`gadgets.rs:453-515`):
     - The same 4+4 constant bytes.
     - Then, for limbs 1..98 in `pow_words` order, which is the serializer field order (`header.rs:140-188`; `blake3_pow.cpp:25-66`): 4 LE bytes from canonical 31-bit + zero bit for root limbs [41,53) ∪ [59,95), and 2 LE bytes from a 16-bit split for the rest.
     - Then 12 digest limbs as canonical 4-byte LE. `pow_words[0]` is pinned to `DOM_POW` (`canonicity.rs:891-892`), and limbs 99..107 are zero.
   - Total 348 bytes: 6 blocks, the last with block_len 28, zero-padded.
2. **Compression.**
   - `c_blake3_compress` state: cv[0..8], IV[0..4], counter lo/hi, block_len, flags. IV is the BLAKE3 IV.
   - Seven rounds, with columns (0,4,8,12)…(3,7,11,15) then diagonals (0,5,10,15),(1,6,11,12),(2,7,8,13),(3,4,9,14), and message pairs (2i, 2i+1).
   - `B3_PERM = [2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]` is applied after rounds 0..5.
   - G: a += b + mx; d = rotr(d^a, 16); c += d; b = rotr(b^c, 12); a += b + my; d = rotr(d^a, 8); c += d; b = rotr(b^c, 7).
   - `rotr` as `out[j] = x[(j+r) mod 32]` is correct. XOR is −2xy + x + y on booleans.
   - Add: `c_u32_add` sums the 16-bit halves (≤ 3·65535 < 2^18), carries ≤ 2 into the high half, and drops the high carry, so it computes mod 2^32.
   - Output: `v[i] ^ v[i+8]`.
3. **Hash mode.** All blocks use counter 0 (a single chunk ≤ 1024 bytes), CHUNK_START (0x01) on block 0 and CHUNK_END|ROOT (0x0A) on the last block. The root output is the 8 output words. Words are formed LE from bytes. Booleanity of every message bit follows from `split_le`, constants and the band.
4. **Identifier.** `id_groups[g] = le_sum(out[g/2][16(g%2)..+16])` equals `id[2g] | id[2g+1]<<8` (`id_groups_kb`, `abi.rs`). The verifier compares it with `hdr.pow_hash` of the node's tip header.
5. **Domain of inputs.** Headers with a non-canonical root are rejected natively (`PowWords` → nullopt → null id → "high-hash"), so every node-valid header is 292 bytes with canonical roots. The message length is constant, so multi-chunk, chunk-counter and variable-padding cases cannot arise.

Failure modes 48 and 461 were checked: the tag, length prefix and digest serialization agree. The C BLAKE3 is portable-only, so backend-dispatch divergence is limited to the Rust crates' own dispatch (standard, KAT-checked upstream; not re-verified, see Missing).

## Issues filed

- `/workspace/audits/native-circuit/issues/plausible/trace-base-fee-parent-thread-locals-not-restored-on-early-return-or-panic.md` (Info, B).

## Unanchored findings

None.

## Out-of-batch findings / out-of-scope observations (not filed)

- `abi.rs:385-389` and `:400` debug strings give stale header offsets ("mmr@128", "ringRoot@172", "executionRoot@220", "bridgeRoot@268"). The code uses `header::off::*` (RING_ROOT 140, EXECUTION_ROOT 188, BRIDGE_ROOT 236). Cosmetic, debug-only.
- `ClassSet::{work_wrap_vd, ring_wrap_vd, ring_canonical_preproc}` and the `_work_common` / `_ring_common` parameters are unused by the production circuit. These are dead pins: harmless, but misleading to a reviewer who assumes ring or work STARKs are verified in-fold.
- `FoldCore.work_proofs` is a `RefCell`, and `specie_fold_prove_bundle` takes `&FoldProver`. Concurrent bundle calls on one handle from several threads would race. I did not check whether the node ever does this. Liveness and memory safety are outside this property.
- Known pending rebake (fold VKs / verifier profile vs 23/59/62): recorded once.

## Missing from targets

- The crates.io `blake3` 1.8.5 sources (the `pure` feature in `specie-fold`; the default features in `specie-prover`, used for `Header::pow_hash` on the verify path). I needed them to confirm that the Rust implementation and its runtime SIMD dispatch match the C portable build on the 348-byte input. Source: crates.io (not fetched; already listed in `missing.md`).
- No toolchain, so the BLAKE3 KAT (C `PowHash` vs Rust `pow_hash` vs the `c_pow_hash_combiner` witness) and the thread-local leak tests in the filed issue could not be run.

## Items to add to enumeration lists (proposals only)

- **To `security-properties.md`** (under "Ambient context is scoped per block and per thread"): `Every trace-context setter is RAII-scoped — domain, slots, base fee and parent triple are restored by a Drop guard, not by per-exit restore calls.`
- **To `security-properties.md`** (under "Preprocessed commitment pinned on every verify path"): `Per-class designated commitment equals pcs.commit(BlockWotsAir::preprocessed_trace()) for the class's fixed (segs, ops) — a derivation check independent of the sample proof.`
- **To `failure-modes.md`**:
  - `Manual restore() of thread-local trace context skipped on early-return paths added between set and restore (not only on panic).`
  - `ClassSet or fold inputs carry pins (VK, preprocessed commitment) for components no longer verified in-circuit, so reviewers and tests assume a check that does not run.`
- **To `code-locations.md`**:
  - `prover/fold/specie-fold/src/prove.rs:1000-1150` (manual base-fee/parent set/restore and the 21 early returns).
  - `prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/base_sum.rs:37-41` (`num_limbs = 30` for KoalaBear).
  - `prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/recursive_verifier.rs:95-101, 274, 386-392`.
  - `prover/validity/vendor/plonky3/fri/src/two_adic_pcs.rs:162-180` (the commit height assert used by the native pin).
- **To `spec-statements.md`**: none.

## Ambiguities / uncertainties

- For B, I read "reset on every exit" literally, so it fails even though there is no current consequence. A reviewer could reasonably treat the sub-property as satisfied by "set before every read". I filed at Info for that reason.
- For A, "derived from the AIR" is met by construction, not by an independent derivation check. A test computing `pcs.commit(air.preprocessed_trace())` per class and comparing it with the baked `canonical_preproc` would close the gap. It needs a toolchain.
