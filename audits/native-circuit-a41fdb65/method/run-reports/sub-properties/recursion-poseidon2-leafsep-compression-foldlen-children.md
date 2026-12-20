# Sub-property Audit Run: recursion-field Poseidon2, leaf-type separation, bare-compression site separation, fold length binding

**Batch**: `security-properties.md` lines 163-169. These are the hash-primitive-agreement child (Recursion-field Poseidon2 agreement) and the three hash-injectivity children. Each was argued on its own terms. The ticked parents and the earlier run `hashsep-rejectcode-precedence-verdictkind-children.md` were used as research only, and every step below was re-derived from code.

**Items audited**:
- A (Recursion-field Poseidon2 agreement): **the argument closes.** I compared the constants of all W16 and W24 copies by script: the validity prover, the plonky2 hash module and gate, the C++ legacy W16, the GPU Merkle kernel (Montgomery form), C++ W24, Rust W24, and the W24 profile sha256. An independent Python model built from my reading of the round structure reproduces the W16 KAT pinned in the gate tests and all three W24 profile KATs, including the upstream Plonky3 random vector. The `Poseidon2KoalaBearGate` has three evaluation paths, plus its generator and the `ApplyMat4Gate` (`USE_EXTERNAL_PERMUTATION_GATE = true`, `USE_INTERNAL_PERMUTATION_GATE = false`); they all compute ext → 4 full → 20 partial → 4 full, with x^3 and the same diagonal. Every fold-level consensus weld uses `c_perm24`, never the W16 gate. One Info fragility in the recursion gate's generator serialization was filed.
- B (Leaf-type separation): **the argument closes, conditional on CICO** (already filed as `h2-truncated-permutation-binding-rests-on-undocumented-structured-half-invariant`, not re-filed). The separators are:
  - exec and bridge-op leaves: `op_type` in limb 0;
  - ring leaves: forward-computed nonzero commitments;
  - tree nodes: fixed-depth positional paths;
  - registry and nullifier leaves: structured pointer half;
  - history: tagged;
  - payload leaves: position and size.

  Native and circuit build identical preimages.
- C (Bare-compression site separation): **the argument closes, conditional on the same CICO invariant.** Every untagged `h2` site is either computed forward from authenticated or structured data, or opened only along a fixed-depth positional path into its own root PI. No verifier, on either side, takes the output of one site as the input of another. No new issue.
- D (Fold length binding): **the argument closes.**
  - Count-bound folds: tx digest (StructWord carries n_in/n_out, and the AIR ties it through `HCNT`), `batch_statement_digest` (count in the seed, and the AIR ties `BCNT`), `vk_commit` (cap_len in the seed), history root (count in the seed).
  - Fixed-length folds: chain_id, PoW digest, mint, nf_key.
  - Constant seed, no count: exec root, bridge-op digest, msg digest, fee digest. For these, a collision between lists of different lengths needs a CICO solution. The one place a fold *starts* from a carried value, the bridge aggregate's `bd_in`, is pinned to 0.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Recursion W16 permutation copies agree (validity permute16 / permute16_packed, plonky2 permute16 / Permuter31, Poseidon2KoalaBearGate eval x3 + generator, ApplyMat4Gate eval x3 + generator, GPU Merkle kernel)`. Closes; constants are byte-identical and the structure matches the KAT.
- Inside A: `Fold-level consensus welds use the W24 consensus permutation, not the recursion W16`. Closes. `c_perm24` is the only in-circuit W24. It is used by `c_vk_commit_field`, `c_bridge_root`, `c_pow_fold`, `c_hist_{leaf,node,bag_step}`, the ring path and the ring leaves (`canonicity.rs:858-888`). The W16 gate appears only in `wrap.rs` (MMCS leaf sponge, compress, FRI siblings) and `challenger.rs` (duplex transcript).
- Inside A: `In-circuit Plonky3 sponge and challenger constructions match native PaddingFreeSponge<16,8,8>, TruncatedPermutation<2,8,16> and DuplexChallenger<16,8>`. Closes: overwrite-mode absorb, first 8 lanes, swap by index bit, and `output_buf.pop()` sampling.
- Inside B: `Exec leaf preimage is identical native vs AIR`. Closes. AIR `op_type = sins + scb + scb2 + 2·smat + 3·slock + 3·srel + 5·sreg`. With `srel ⇒ sins` (`block_tx24.rs:3363`) and `sdel+sins+slock+sreg+smat = ia`, this gives 0/1/2/3/4/5 exactly as native. `IDX*_W = 0` for lock and register (`:3463-3464`). `RELG = 0` unless release (`:4473-4474`). The right half is `relpair` / `ONODE` / `oo` (`:3793-3797`).
- Inside B: `Payload tx and release leaves are length-disjoint for valid bodies`. Closes. Valid txs need ≥ 1 input (`MalformedNoInputs`) and an exact signature length (`wots_verify.cpp:33`, `xmss_verify.cpp:34`), so they are longer than 188 bytes. Coinbase count ≥ 1 at parse (`transaction.cpp:627`), so leaf 0 is always the coinbase and leaf 1 the matured leaf. `payloadRoot` is not recomputed in-circuit, so any residual ambiguity cannot cause a native/circuit disagreement.

**Context loaded**:
- Docs: AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (partial), SECURITY-ISSUE-TEMPLATE; `security-properties.md` (header and lines 140-213); `context/specie/TARGET.md`.
- failure-modes.md lines 320-360: the recursion-gate, Poseidon2-parameter, gate-switch and domain-separation entries.
- code-locations.md: the `exec_root.hpp`, `payload.hpp`, `history_w24.hpp`, ring, IMT, `transaction.cpp` and `payload_root.cpp` entries.
- Spec: `docs/spec/poseidon2-w24-profile.json` (constants sha256, schedule, KATs).
- Prior runs (research): `canonicity-limb-intwidth-hashprim-children.md`, `hashsep-rejectcode-precedence-verdictkind-children.md`, `ring-slot-leaf-matured-boundary-children.md` (grep).
- Code read:
  - W16: `prover/validity/src/{poseidon2.rs, config.rs}`; plonky2 `hash/poseidon2_koalabear.rs`, `gates/poseidon2_koalabear.rs` (all), `gates/apply_mat4.rs`; `node/consensus/{poseidon2.hpp, poseidon2_constants.hpp}`; `prover/cuda-dft/cuda/{merkle_lib.cu, gen_consts_m.h}`.
  - W24 and koalabear: `node/consensus/{poseidon2_w24.hpp, koalabear.hpp}`, `prover/validity/src/poseidon2_w24.rs`.
  - Fold: `prover/fold/specie-fold/src/{gadgets.rs, challenger.rs, wrap.rs 170-200 / 400-560, canonicity.rs 835-900, vk.rs 31-61, config.rs, gate_serializer.rs, fold_cache.rs 270-410}`.
  - Native leaves and digests: `node/consensus/{exec_root.hpp, history_w24.hpp, payload.hpp, registry_tree.hpp 230-250}`, `node/src/{ledger/payload_root.cpp, tx/transaction.cpp (StructWord, LockWord, RegParamsChainId, TxidWithDomain, DeserializeBlockBody), chainstate/block_transition.cpp 40-105, chainstate/bridge_state.cpp 129-145}`.
  - Rust and AIR: `prover/validity/src/{exec_root.rs, hash.rs, bridge_verify.rs 36-92}`; `air/block_tx24.rs` (selectors 3325-3420, matured 3428-3446, IDX 3447-3470, exec/bridge-op folds 3775-3830, msg fold 3886-3892, digest StructWord 4089-4118, HCNT 4282-4295, RELG 4466-4482); `air/bridge_block24.rs 1405-1442`.
- Scripts (outside targets): `/tmp/a_scripts/{cmp16.py, perm16.py, cpp16.py, perm24.py, gpu.py}`.

## Argument summary

### A — Recursion-field Poseidon2 agreement

**Claim.** Every Poseidon2 evaluated in-circuit at the recursion layer, together with its native twin, computes the designated permutation. There are two of them:
- W16, used to verify block STARKs and fold proofs in-circuit;
- W24, used for fold-level consensus welds.

A prover must not be able to choose weld values the node never computes, and an honest proof must not fail to verify.

1. **Single W16 definition.**
   - `prover/validity/src/poseidon2.rs` (`Consts::frozen`, `INTERNAL_DIAG`) and plonky2 `hash/poseidon2_koalabear.rs` (`EXTERNAL_CONSTANTS`, `INTERNAL_CONSTANTS`, `INTERNAL_DIAG`) are equal element-wise: 128 + 20 + 16 values, all < p (`cmp16.py`).
   - C++ legacy `poseidon2_constants.hpp` is equal too. Its shift-based internal layer equals the diagonal `[-2,1,2,1/2,3,4,-1/2,-3,-4,2^-8,1/8,2^-24,-2^-8,-1/8,-1/16,-2^-24]`, which equals the Rust hex values (`cpp16.py`). This W16 is used for no live consensus value: the header says so, and grep finds no users outside the header.
   - The GPU kernel constants are exactly the Montgomery forms `x·2^32 mod p` of the canonical constants. MU = −p⁻¹ mod 2^32 and R2 = 2^64 mod p are correct (`gpu.py`).
2. **Same structure in every W16 copy**: initial external layer; 4 × (add RC, cube, external); 20 × (add RC to lane 0, cube, internal `sum + d_i·x_i`); 4 × (add RC, cube, external). This holds for:
   - validity `permute16_into` (scalar and every SIMD variant share one generic body) and `perm_block` / `emit_perm`;
   - plonky2 `permute16`;
   - gate `eval_unfiltered` (`:211-315`), `eval_unfiltered_base_one` (`:318-408`), `eval_unfiltered_circuit` (`:410-525`) and the generator `run_once`;
   - CUDA `perm`.

   My Python model of this structure reproduces the W16 KAT `[1371112431, …]` for input 1..16 (`perm16.py`), so the reading of the structure is right. Gate details:
   - The constraint count is 157 = 1 + 8 + 48 + 20 + 64 + 16, matching `num_constraints`.
   - Degree 3: the round-0 S-box input is not stored, and every other S-box input is a wire.
   - The swap constrains `swap² = swap` and `delta = swap·(rhs − lhs)`.
   - `ApplyMat4Gate`'s three paths and its generator compute `[2 3 1 1; 1 2 3 1; 1 1 2 3; 3 1 1 2]`. It is linear with base coefficients, so treating values as an extension algebra is exact.
   - With the internal-permutation gate off, `permute_internal_mut_circuit` uses `mul_const_add_extension(DIAG_i, x_i, full_sum)`.
   - `Permuter31` for a generic `RichField` round-trips through u64 and is exact for 31-bit KoalaBear. `Poseidon2KoalaBearGate::new` panics for any other field.
3. **The in-circuit sponge and challenger match native.**
   - `hash_row_in_circuit` overwrites lanes 0..len per 8-chunk and permutes, which is `PaddingFreeSponge<16,8,8>`.
   - Merkle steps place node and sibling in lanes 0..8 / 8..16 with the swap driven by the index bit, which is `TruncatedPermutation<2,8,16>`.
   - `CircuitChallenger` overwrites the input into the state, permutes, fills `output_buf` with all 16 lanes and samples by `pop()`, which matches `DuplexChallenger<16,8>`.

   Completeness depends on this; soundness does not, because any deterministic transcript is sound.
4. **W24 definition.**
   - C++ `RC_BEG24 / RC_END24 / RC_PART24 / DIAG24 / SUM_COEFF24` equal Rust `EXT24 / INT24 / INTERNAL_DIAG24 / INTERNAL_SUM_COEFF24`, and all are < p.
   - The constants' sha256 equals `poseidon2-w24-profile.json` `round_constants_sha256`.
   - The structure is ext; 4 full; 23 partial (`SUM_COEFF·Σ + DIAG_i·x_i`); 4 full; truncate to lanes 0..11 for `h2`. It is identical in C++ `permute24`, Rust `perm_block` / `emit_perm` and fold `c_perm24` / `c_ext_layer24` / `c_int_layer24` (`gadgets.rs:53-118`).
   - The fold imports `Consts24::frozen()`, `INTERNAL_SUM_COEFF24` and `internal_diag_u32()` from the Rust crate, so it has one source.
   - My Python model reproduces all three profile KATs (`perm24.py`).
   - The C++ `KB::mul` is a canonical `(a·b) % p` on u64, with no Montgomery representation.
5. **The weld helpers equal their native twins.**
   - `c_bridge_root` equals `registry_tree.hpp:bridge_root` and Rust `bridge_root_12`: `h2(h2(h2(R,N),[BROT,0^11]),bd)`.
   - `c_hist_leaf` / `c_hist_node` / `c_hist_bag_step` / `c_hist_append` / `c_hist_root` equal `history_w24.hpp` `hist_leaf_of_groups` / `hist_tagged2` / `HistFrontier::append` / `root`: the acc seed is `[HBAG, count]`, and peaks are bagged high to low over occupied bits.
   - `c_pow_fold` equals `PowDigest` (acc = word0, 8 steps).
   - `c_vk_commit_field` equals `vk.rs:verifier_only_commit_field`: seed `[DOM_VK_COMMIT, cap_len]`, 12-chunking with zero fill.
   - The ring leaves `h2(ccb, has2·ccb1)` and `h2(matured, has2mat·mcb1)` equal the native `leaf_of`.

**Gap found (Info, filed).** `Poseidon2KoalaBearGenerator::id()` returns `"PoseidonGenerator"`, the same as three other vendored generators. The fold cache's generator serializer resolves tags by id string, so the mapping is correct only because the fold's list holds exactly one of these. See `fold-generator-serializer-poseidon2-koalabear-shares-poseidongenerator-id`.

### B — Leaf-type separation

**Claim (strongest reading).** For every pair of leaf kinds (exec op types 0-5, bridge-op leaves, payload items, ring slots, tree nodes versus leaves in the state, ring, registry and nullifier trees), no value is a valid leaf of two kinds. Both sides compute each leaf from the same preimage, so neither side can read a record as a different kind.

- **Exec / bridge-op.**
  - Native: `op_word` = `[op, txi, idx_lo, idx_hi, g_lo|0, g_hi|0, 0^6]`. `idx` is forced to 0 for ops 3/5 and gross is present only for op 4. The leaf is `h2(op_word, right)`, where `right` is C (0/1/2), `h2(LockWord, mint)` (3), `h2(coin, nf)` (4) or `h2(cid, cid)` (5). See `exec_root.hpp:48-65` and `block_transition.cpp:47-84`.
  - AIR: identical, per the sub-leaf above.
  - Different op types differ in limb 0, so two leaves of different kinds collide only via an `h2` collision whose first input half is structured (CICO).
  - The bridge-op digest reuses the same leaves for ops 3/4/5 in a separate accumulator (`BDACC`) and a separate PI, so mixing exec and bridge-op leaves is meaningless.
- **Ring.** The leaf is `h2(c0|0, c1|0)`. `[c0]` and `[c0, 0]` would coincide, but every present commitment is a forward permutation output. The chain is `sc0` (input lanes 2..11 forced zero, `:3482-3484`) → `ONODE` (`:3503`) → `sc1` (`INO = ONODE`, `:3488`). A zero commitment would need a CICO solution. Native code is the same (`hashsep…` A1, re-verified).
- **Tree nodes versus leaves.** The state, ring, IMT and history trees all use fixed-depth paths, with position bits derived from the index (`split_le` with a width below 31), so a node cannot be presented as a leaf. Each tree has its own root PI.
- **Registry and nullifier.** The leaf is `h2(v, h2(nv, [ni, 0^11]))`. The structured right half separates leaves from nodes, and the two trees have separate roots.
- **Payload.** There are no tags. Separation is by position (coinbase always present at 0, matured always at 1) and by size (valid tx > 188 bytes = release leaf). The witness digest is length-prefixed, and `covered == nrel` is checked at parse (`transaction.cpp:754`). Not consumed in-circuit.
- **Range-separated structured words.**
  - `aw = [lo16, hi16, 0^10]`;
  - token word `[BMNT, sel, 0^10]`, with BMNT > 2^16;
  - LAST word `[0x4C415354, 0^11]`;
  - `op_word` (op < 6).

  `op_word` and `aw`/LockWord share a shape, so `h2([1, 1, 0…], C)` equals the inner hash of a coin with amount 65537 and owner C. They sit in different positions of their hash trees, and no site takes one for the other. Observation only.

### C — Bare-compression site separation

**Claim.** No value produced at one untagged `h2` site is accepted, by the node or the circuit, as a valid value at another.

The untagged sites are:
- state, ring and IMT nodes;
- the ring leaf;
- the commitment inner and outer hashes;
- the coinbase salt;
- the exec and bridge-op leaves and folds;
- the msg, fee and tx-digest folds;
- the lock, release and register pairs;
- the mint inner hash;
- the inner `h2(R, N)` of the bridge root.

The tagged sites are history, bridge root (`BROT`), nf_key (`NULL`), derived salt (`BSLT`), chain_id (`CHID`), vk_commit, PoW (`POW_DOM`) and StructWord (`DOM_DIGEST`).

Acceptance points are of three kinds:
1. Merkle openings: fixed depth, position-bound, compared with that tree's root PI.
2. Openings of leaf preimages: input coins, matured and ring pop, IMT low leaves. Each is forward-computed from a structured half.
3. Fold digests: compared only with the PI or header field dedicated to that fold.

So there is no path by which a cross-site value reaches a check that accepts it. Values of identical shape at different sites, such as `h2(W, [small, 0^11])` for the IMT pointer, the derived salt and nf_key, are separated by range: tags are ≥ 2^30 and the index is below 2^depth. They are also never accepted at one another's sites. The argument still rests on the same CICO invariant that the existing Info issue records, and I found nothing new.

### D — Fold length binding

**Claim.** For every Word fold or Merkle–Damgård chain, two lists of different lengths whose digests are compared at a weld or header field cannot collide, unless the count is committed elsewhere.

- Count-bound:
  - tx digest: StructWord lanes 2/3 = n_in/n_out natively (`transaction.cpp:84-104`). In the AIR, `W0F → HCNT`, and `HCNT == NIN/NOUT` at tx end (`:4289-4295`).
  - batch statement: `batch_seed(count, domain)` natively. In the AIR, the seed lane 1 is `cnt_pi`, and the `BCNT` counter equals `cnt_pi` (`bridge_block24.rs:1411-1442`).
  - vk_commit: seed lane 1 = cap length.
  - history root: seed lane 1 = count.
  - `batch_witness_digest`: SHA-256 with u32 prefixes.
  - payloadRoot: RFC-6962 binds the leaf count structurally.
- Fixed length: chain_id (5 words), PoW (9 words), mint and coin commitments, nf_key, WOTS pk and XMSS paths.
- Constant `ZERO12` seed with no count: exec root, bridge-op digest, msg digest, fee digest. Suppose digests of lists of different lengths collide. Then either some step is a full-input collision `h2(d, l) = h2(d', l')` with `d, d'` forward-computed, i.e. fixed 12-lane halves (CICO), or the recursion reaches `ZERO12 = h2(d, l)` with `d` reachable (CICO).
- The only carried start value is the bridge aggregate `bd_in`. `c_bridge_fold_weld` pins it to 0 whenever `bd ≠ 0` (`gadgets.rs:196-203`), so no component can attest a suffix fold.

The argument closes under the out-of-scope Poseidon2 hardness. No count binding is missing on one side only: both sides use identical seeds.

**Issues filed**: `fold-generator-serializer-poseidon2-koalabear-shares-poseidongenerator-id` (Info).

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- `block_tx24.rs:3781-3787` emits a W24 permutation `RCFOLD` over `[oo, DOM_BRIDGE_COIN, 0…]` whose output `_rc` is never constrained against anything. It is a vestigial site: it costs trace width and is not a consensus check. The released-coin salt binding lives elsewhere (bridge release coin AIR).
- The legacy W16 commitment helpers (`hash.rs:commitment_of`, C++ `poseidon2.hpp:commitment`) remain in consensus-adjacent code but are used only by `dump_constants` and the KAT. Deleting them would remove confusion between the W16 and W24 commitments.
- The gate serializer accepts `Poseidon2BabyBearGate`, `Poseidon2InternalPermutationGate` (the BabyBear shifts) and Goldilocks `PoseidonGate`. These are reachable only through deserialized common data, and every common data the verifiers use is pinned (`canonical_batch_burn_common`, baked fold common), so this is not reachable from block content. Already covered by a failure-modes entry.

**Items to add to enumeration lists** (proposals only):
- **To `security-properties.md`** (under A): `Recursion transcript and MMCS constructions agree — the in-circuit sponge, Merkle compress/swap and duplex challenger replicate PaddingFreeSponge/TruncatedPermutation/DuplexChallenger exactly, so honest block STARKs verify in-circuit.`
- **To `security-properties.md`** (under A): `Accelerated prover permutations agree — GPU (CUDA Merkle) and SIMD-packed permutation paths compute the frozen W16 permutation.`
- **To `failure-modes.md`**: `Witness-generator id strings shared across vendored generators (several return "PoseidonGenerator") and tag resolution by id, so a cached prover key decodes the wrong generator when the serializer list changes.`
- **To `failure-modes.md`**: `Structured words of different kinds share a shape (op_word vs amount/lock word, IMT pointer vs tagged salt/nf words) and are separated only by value range or tree position; a widened range (tx_index, slot, tag) could make two kinds coincide.`
- **To `code-locations.md`**: `prover/cuda-dft/cuda/{merkle_lib.cu, gen_consts_m.h}` (GPU W16 permutation, Montgomery constants); `prover/fold/specie-fold/src/challenger.rs` (`CircuitChallenger`); `wrap.rs:hash_row_in_circuit` and the Merkle steps at 400-560; `gadgets.rs:c_perm24 / c_ext_layer24 / c_int_layer24`; `fold_cache.rs:359-410` (generator serializer); `node/consensus/poseidon2_constants.hpp`.
- **To `spec-statements.md`**: `docs/spec/poseidon2-w24-profile.json` — `permutation.schedule`, `compression` (`h2`: lanes 0..11, no feed-forward), `digests.round_constants_sha256`, `known_answer_tests`.

**Missing from targets**: none new. With no toolchain, the gate's `eval_fns` / `generated_output` / `permute16_matches_consensus_kat` tests and the C++ W24 KAT could not be run. The Python model stands in for them.

**Ambiguities / uncertainties**:
- A was read as covering both the W16 recursion permutation (proof verification) and the W24 weld permutation. The phrase "same permutation and constants as the node's consensus hash" literally names W24. The W16 gate cannot equal W24, so for W16 I took the claim to mean equality with the node's own native W16 (plonky2 `permute16` in the linked aggregate verifier).
- B, C and D close conditionally on CICO hardness of the truncated W24 permutation. This is recorded once in the existing Info issue. If the validator judges CICO to fall outside the "cannot break Poseidon2" exclusion, the three conclusions should be re-read with that in mind.
- Static reading only. The confirmation tests would be: run the plonky2 gate tests (`eval_fns`, `low_degree`, `generated_output`, `test_permute_{internal,external}_circuit`); run a differential `permute24` (C++) vs `perm_block` (Rust) vs a proven `c_perm24` on random canonical inputs; and fault-inject one constant in `c_int_layer24` and confirm the fold weld test fails.

## Coordinator notes (audit-execute)

- Ticked in `security-properties.md` by readback label: A (Recursion-field Poseidon2 agreement), B (Leaf-type separation), C (Bare-compression site separation), D (Fold length binding). Readback descriptions matched the dispatch.
- Per operator instruction, the proposed list additions above were not applied in this run; they are recorded here only.
