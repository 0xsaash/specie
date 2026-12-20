# Sub-property Audit Run: Arithmetic and encoding agreement — canonicality, limb, integer-width and hash-primitive children

**Batch**: `security-properties.md` → "Arithmetic and encoding agreement — shared primitives give identical results on both sides" (lines 158-170). Four children, each argued from its own code. The parent's composition verdict was not relied on.

**Items audited** (aviation-style readback):
- A (Field and Word canonicality agreement): **the argument closes.** Every in-circuit decomposition that reaches 31 bits carries a sound canonical-band check:
  - fold `c_canonical_msg_word` / `c_assert_lt_p_band` and `c_hist_height_bits`;
  - vendored `assert_canonical_bits` (with the #7 sign fix), reached from `wrap.rs` `low_bits(..,false,31)` ×2 and from the plonky2 FRI recursive verifier, where `are_noncanonical_indices_ok` is false for KoalaBear;
  - AIR `word_cmp24::emit_word_lt`, `bridge_block24` `check_canon`, and the block-AIR `MWLO/MWHI` message-lane band.

  Every other `split_le` is narrower than 31 bits, or is test-only or dead. Native decoders reject limbs ≥ p (spot-checked: `PowWords`, `IsCanonicalWord`, Rust `word_from_bytes_checked_12`, fold `word12_from_bytes_le`, `decode_proof_canonical`, `decode_verifier_only_canonical`). Native "mod p" helpers reduce only values that are always < p. No issue filed.
- B (Limb decomposition agreement): **the argument closes.** Every 16-bit LE split the circuit relies on for arithmetic or hashing is bit-range-checked at the rows where it is consumed: amounts, lock, release gross/fee, fee and fee_max, sec fee, expiry, base fee, registry balance, slot index lo/hi, id groups, network limbs, nTime/nBits/nonce/extraNonce limbs. It is split the same way as the native `amount_word_12` / `StructWord` / `LockWord` / `op_word` / `aux_word` / `PowWords`. The one height-limb weakness (block-AIR `PI_HEIGHT` limbs range-checked only at `grst` rows, recomposed mod p) is the known issue `block-air-sec-fee-era-reduces-height-mod-p-relies-on-fold-canonical-limbs`. It is closed in production by `c_bind_height_limbs` and is not re-filed.
- C (Integer-width agreement): **the argument closes.** Native C++ (`unsigned __int128` / `__int128`) and Rust (`u128`) realized fee, sec fee, release fee, conservation and coinbase sum agree with the AIR's exact limb equations. Every AIR limb equation was bounded below p, and every signed carry was checked to fit its window on the full node-valid domain (q∈[-64,63], kc∈[-2048,2047], cc∈[-2^14,2^14), c_k∈[-2^17,2^17)), so the field identities are integer identities and no node-valid block is unprovable for carry range. The 512-bit ASERT has no in-circuit counterpart: nBits is native-only, and the work/cum-work widths are covered by `header-version-height-linkage-pow-children`. Base-fee `__int128` is covered by `basefee-children`, which I re-read and rely on.
- D (Hash-primitive agreement): **the argument closes.**
  - W24 Poseidon2: the constants (RC_BEG/END/PART, DIAG, SUM_COEFF) were compared programmatically and are identical in C++ `poseidon2_w24.hpp` and Rust `poseidon2_w24.rs`, and all are < p. Round structure, linear layers, S-box, the H2 truncation (first 12 lanes, no feed-forward) and the Word folds are identical in C++ `permute24`, Rust `perm_block`, AIR `emit_perm` and fold `c_perm24`.
  - Outer BLAKE3: the fold's `c_blake3_*` gadgets compute single-chunk BLAKE3 over the same 348-byte stream as native `PowHash`.
  - Recursion-layer W16 Poseidon2: the plonky2 gate's three evaluation paths and its generator match `permute16`, whose constants are identical to the validity prover's and the C++ W16 tables. Fold-level consensus welds (bridge root, history leaf/node/bag, VK commit, PoW digest) use `c_perm24`, not the W16 gate, and match their native twins.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `In-circuit canonical-band check at 31 bits` — closes. All production sites were enumerated (list in argument A.2).
- Inside A: `Proof / VK byte canonicality on chain-facing verify paths` — closes for the aggregate, release proof and release VK: decode then re-encode must equal the input.
- Inside A: `Native "mod p" helpers only ever reduce values already < p` — closes (NullifierTree::limb0, coinbase_salt_12, wots_kp_for_leaf, op_word op/tx_index, domain tags; all DOM_* tags have high byte ≤ 0x58 < 0x7F).
- Inside B: `Unnormalized limb accumulators (IAMT, OSUM, ACB, ASEC, AREL) stay below p and inside their carry windows` — closes, but only because of the count caps (NIN/NOUT ≤ 32 at stxe, ≤ 2 coinbases, ≤ 512 signature inputs per block, ≤ MAX_BRIDGE_PROOFS releases). See failure-mode proposal.
- Inside D: `Recursion W16 gate evaluation-path agreement` — closes: eval_unfiltered / base_one / circuit / generator all apply initial external layer, 4 full, 20 partial, 4 full, x^3, the same constants, and ApplyMat4Gate is consistent across its paths.

**Context loaded**:
- Process docs; `security-properties.md` (paragraph, scope, adversary, lines 150-175); `context/specie/TARGET.md`; `missing.md`.
- `failure-modes.md` lines 320-380: the non-canonical encoding, limb, integer-width, Poseidon2 and recursion-gate sections.
- `code-locations.md`: blake3_pow, poseidon2_w24, koalabear, ledger.hpp, transaction.cpp, nullifier/registry trees, fold gadgets / canonicity / encoding / vk / abi, vendored split_join / range_check / poseidon2_koalabear.
- Earlier run logs: `arith-reject-entrypoints-mirror-parents`, `basefee-children`, `header-version-height-linkage-pow-children`, `coinbase-emission-children`, `txauth-expiry-fee-conservation`.
- Existing plausible issues, to avoid duplicates.

**Argument summary**

*A — Field and Word canonicality agreement.*
Claim (strongest reading): for every consensus value represented as field limbs, both sides accept exactly the canonical representatives (< p), with no reduction. Every in-circuit bit decomposition whose width can express a value ≥ p admits exactly one bit pattern per field element.
1. **Native decoders reject.**
   - `blake3_pow.cpp:PowWords` returns nullopt on any root limb ≥ 0x7F000001, so the header is rejected as "high-hash".
   - `transaction.cpp:IsCanonicalWord` is applied to every tx/body/release Word (decoder list in the parent log, spot-checked).
   - Rust `tx_wire.rs:word_from_bytes_checked_12` rejects.
   - Fold `abi.rs:word12_from_bytes_le` rejects.
   - `encoding.rs:decode_proof_canonical` and `vk.rs:decode_verifier_only_canonical` require re-encode == input. This defeats the plonky2 reader's `from_canonical_u32` reduction and trailing bytes. Tests exist for the v+p alias.

   C++ `permute24` aborts on a non-canonical limb (SPECIE_ENSURE), so a missing upstream check shows up as a crash, not a silent reduction (parent log, verdict-kind sibling).
2. **In-circuit wide decompositions, enumerated by reading every `split_le` / `low_bits` / bit-recon site.**
   - `gadgets.rs:c_canonical_msg_word` = `split_le(limb,31)` + `c_assert_lt_p_band`. The band asserts `Π bits[24..30] · Σ bits[0..23] = 0`, which rejects exactly [p, 2^31). It is used for the root limbs and the Poseidon digest limbs fed to BLAKE3, and for the fold height (`canonicity.rs:1106`).
   - `c_hist_height_bits` = 31-bit split + band + bits 24..30 zero.
   - Vendored `range_check.rs:assert_canonical_bits`: d = hi_popcount − 7 and y = inverse_or_zero(d), which is unconstrained. The constraint is (d·y − 1)·lo_sum = 0. With d = 0 this forces lo_sum = 0. With d ≠ 0 a dishonest y only adds the constraint lo_sum = 0, so the gadget is sound and complete. Sign fix #7 verified (EXP0 = 31, EXP1 = 24 for KoalaBear, const-asserted). It is live in `wrap.rs:320,384` and in the plonky2 `fri/recursive_verifier.rs:274`, where `are_noncanonical_indices_ok` gives p_ambiguous ≈ 2^-7 > rate·1e-5, so false.
   - AIR `word_cmp24::emit_word_lt` and `bridge_block24` `check_canon`: is_max ∈ {0,1}, is_max·(top7 − 127) = 0, (top7 − 127)·inv = 1 − is_max, is_max·low24 = 0. Correct.
   - Block AIR `MWLO/MWHI` (`block_tx24.rs:4219-4237`): popcount(bits 24..30) compared to 7 with z / inv. Correct.
   - Everything else is narrower than 31 bits:
     - 16/17/18-bit splits (`c_u32_add`, cum-work, nBits, pow_words);
     - ring_depth 7;
     - `c_slot_opening_root` ≤ 30 (test-only);
     - `assert_leading_zeros` → 31 − pow_bits;
     - RLHD2 29, FD_SLACK_BITS (< 31 by static assert);
     - base-fee and fee bytes.
   - `header_pow24`, `expand_msg24` and `txmsg_fold24` also have correct band checks, but none has a production caller. `CompactBlockAir` has no production caller.
3. **Native mod-p helpers.**
   - `NullifierTree::limb0` (x mod P) is applied to next_index < 2^30 and to DOM_NULLIFIER.
   - `RegistryTree::limb0` (no reduction) is applied to next_index and DOM_CHAIN_ID.
   - `coinbase_salt_12` takes (u32)height mod P and idx ∈ {0,1}.
   - `wots_kp_for_leaf` takes leaf < 2^16.

   All operands are < p on the node-valid domain, so reduce and reject coincide. The AIR feeds the same field values: `height_f` is a height bound to canonical bits < 2^24 by the fold.
4. **Fault-injection that would refute.** Re-run `encoding.rs` `canonical_tests`. Revert #7 and confirm `wrap.rs` accepts an x+p query index. Flip `c_assert_lt_p_band` to a product over bits[24..29] and confirm a header with a root limb in [p, 2^31) is then provable.

*B — Limb decomposition agreement.*
For each limb pair: native split → in-circuit split → range check → row where it is enforced.
- **Amounts.** `amount_word_12` is [lo16, hi16, 0^10] (C++ aborts and Rust asserts above A_MAX; decoders reject first). AIR `g_amt = sc0·(1−sreg)`: INO limbs 0,1 equal 16-bit `ARLO/ARHI`, and limbs 2..11 are zero.
- **Lock and release.**
  - `LockWord` [lo16, hi16].
  - AIR: LWORD = INO (range-checked); LKA is welded to the next lock seg's INO.
  - Release gross: `RELG_BITS` 16-bit at sc0, ≤ MAX_RELEASE_AMOUNT by limb borrow.
  - RELF: 16-bit.
- **Fee, fee_max, sec, expiry.** `StructWord` fee/expiry 16/16 (values > A_MAX rejected natively). AIR `FEEB`, `FMAXB`, `FSUMB`, `SECBITS` and `EXPB` are bit-recomposed at stxe/grst.
- **Base fee.** `PowWords u16s(baseFee,4)`. Fold `split_le(.,16)` on pow_words[95..98] with limbs 2,3 = 0. AIR PI_FEE from bytes `rw` (derive path).
- **Slot index.** `op_word` [op, txi, idx&0xFFFF, idx>>16]. AIR IDXLO/IDXHI are built from boolean path bits with preprocessed weights PLO = 2^l (l < 16) and PHI = 2^(l−16).
- **Heights.** AIR PI_HEIGHT lo/hi are 16-bit only at grst rows (expiry). The fold binds them to `c_canonical_msg_word(new_height)` bits 0..15 / 16..31 (`canonicity.rs:1106-1120`). Known issue, not re-filed. The test-only direct lane and the dead `build_cyclic_ivc_transition*_n12` builders use a field-only recomposition.
- **Network ids.** Native `[net&0xFFFF, net>>16]`. AIR PI_NETWORK lanes come from the fork table constants. Fold `c_pin_network_from_genesis` uses constants.
- **Identifiers.** hashPrev id groups: native `bytes16`; fold pow_words split 16, welded to inner `id_latest` = `le_sum` of BLAKE3 output bits.
- **Registry.** Balance is 4×16-bit (bits on rows 36..39) with an exact carry chain and a final carry of 0. Mono is only copied between old and new leaf preimages, so it is hash-bound and needs no range check.

*C — Integer-width agreement.* Every limb equation was bounded (all < 2^27 ≪ p):
- **Realized fee.** C++ `(u128)b·vsz/7527` equals Rust `u128`. AIR: byte convolution of b (16-bit ×2) × vsize (8,8,2 bits) = fee (16-bit ×2) × REF (103, 29) + rr, with rr + rd = 7526 and rr, rd 13-bit. Carries c_k ∈ [−2^17, 2^17); actual |c_k| ≲ 2^16.1.
- **Sec fee.** bps ≤ 20 and IAMT_lo ≤ 32·65535, so the needed cc ∈ [−10001, 640], which fits the 15-bit offset window.
- **Release fee.** rbps ≤ 40, so r_cc ∈ [−10001, 40]. The native `max(F_FEE,·)` is inactive on the valid domain (gross ≥ 21002 ⇒ ad valorem ≥ 16; compile-time guarded, already logged).
- **Conservation.** q needed ∈ [−36, 31] ⊂ [−64, 63].
- **Coinbase.** kc needed ≥ −(512+32+1) ⊂ [−2048, 2047], because sig-class load caps inputs (hence txs) at 512.
- **Emission.** Native guards era ≥ 64. The AIR has 27 eras plus a terminal flag with emission 0, and EMISSION_INITIAL >> 26 = 0.
- **Native signed intermediates.** `__int128 sin/sout` exactly. `sout ≥ sin` is redundant because realized ≥ 1 (base ≥ 2, vsize ≥ 7423); already logged in earlier runs.
- **512-bit ASERT.** Native C++ only. The Rust `difficulty.rs` is for KATs only, and nothing in-circuit uses it.

*D — Hash-primitive agreement.*
- **W24.**
  - Constants were extracted with a script and compared element-wise between C++ and Rust: beg / end / part / diag all equal, SUM_COEFF equal, and all 240 values < p. The fold imports Rust `Consts24::frozen`, `internal_diag_u32` and `INTERNAL_SUM_COEFF24`, so one source.
  - The internal layer `s_i = SUM_COEFF·Σ + DIAG_i·s_i` is the same in C++, Rust and the fold (`mul_const_add`).
  - The external layer (mat4 + column sums) is the same.
  - Order is the same everywhere: ext; 4 × (add RC, cube, ext); 23 × (add RC on lane 0, cube, int); 4 × (add RC, cube, ext).
  - H2 = lanes 0..11 in all four places.
  - PowDigest fold: acc = word0, acc = H2(acc, word_k), in C++ and `c_pow_fold`.
  - bridge_root, hist leaf / node / bag and VK commit fold were matched term-by-term with `history_w24.hpp`, the C++ bridge_root and `verifier_only_commit_field`.
  - WOTS message expansion: low 16 bits of the full-state lanes 0..15, in C++ `expand_seed_to_message`, Rust, and the AIR MEXP/MLANES.
- **Outer BLAKE3.**
  - The byte stream is DOM_OUTER BE ‖ LE32(292) ‖ header bytes ‖ 48-byte digest. The circuit rebuilds the header bytes from pow_words 1..98: 16-bit limbs as 2 LE bytes, root and digest limbs as 4 LE bytes of canonical bits. PW_OFF_* match `CBlockHeader::Serialize` order and offsets.
  - IV, MSG_PERMUTATION, the G-function rotations, flags (CHUNK_START on block 0, CHUNK_END|ROOT on the last block), counter 0 and last block_len 28 are all correct for a 348-byte single chunk.
  - `c_u32_add` sums fit in 18 bits.
  - The node's BLAKE3 is portable-only (SIMD compiled out).
  - The PoW compare reads both the hash and the target as LE 256-bit integers, MSB-first.
- **Recursion W16.** Read above (sub-leaf). Constants were compared by script across the plonky2 copy, `prover/validity/src/poseidon2.rs` and C++ `poseidon2_constants.hpp`.

**Issues filed**: none.

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- `abi.rs:494-516` (prover-side fold entry) parses header root limbs with `KoalaBear::from_canonical_u32`. That reduces mod p in release builds and panics on the debug assertion in debug builds. It only receives node-accepted (canonical) headers, and the in-circuit band check makes any non-canonical limb unprovable, so it has no effect on the verdict.
- `canonicity.rs:133-379`: the `build_cyclic_ivc_transition{,_bridge,2}_n12` builders have no caller, and their optional `bind_expiry_height` uses a field-only height recomposition. This is the same weakness as the test-only direct lane noted in the known issue. These are dead code and should be deleted or gated.
- Known pending rebake (recursion-profile raise 23/59/62): not touched.

**Items to add to enumeration lists** (proposals only):
- **To `failure-modes.md`**: `Signed carry window in an in-circuit limb equation (conservation q, coinbase kc, sec-fee cc, release r_cc, fee c_k) is sized from current count caps (MAX_INPUTS, coinbase count, top signature class, MAX_BRIDGE_PROOFS); raising a cap makes node-valid blocks unprovable without any failing test.`
- **To `failure-modes.md`**: `Canonical-band check present but placed on a standalone AIR (expand_msg24, txmsg_fold24, header_pow24) while the production AIR re-implements the decomposition; drift between the two copies goes untested.`
- **To `failure-modes.md`**: `Byte- or limb-convolution with output limbs (fee, delta, sec) not range-checked: carries in a wide window admit several field solutions for the output; check that every output limb is bit-decomposed on the row the convolution is enforced.` (Holds today: FEEB, SECBITS, RELFB.)
- **To `code-locations.md`**: `prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/poseidon2_koalabear.rs` (eval_unfiltered / eval_unfiltered_base_one / eval_unfiltered_circuit / Poseidon2KoalaBearGenerator; USE_EXTERNAL_PERMUTATION_GATE = true, USE_INTERNAL_PERMUTATION_GATE = false) and `gates/apply_mat4.rs` (ApplyMat4Gate, three paths).
- **To `code-locations.md`**: `prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/recursive_verifier.rs: are_noncanonical_indices_ok()` (false for KoalaBear, so the #7-fixed canonical check is live for every in-circuit plonky2 query index) and `gadgets/arithmetic.rs: inverse_or_zero()` (unconstrained helper the canonical check relies on).
- **To `code-locations.md`**: `prover/validity/src/air/block_tx24/compact.rs` (experimental compact layout, no production caller) and `canonicity.rs:133-379` (dead transition builders).

**Missing from targets**: none beyond what `missing.md` already lists (no toolchain; the KAT / fault-injection checks named above could not be run).

**Ambiguities / uncertainties**:
- Item A's native-decoder half was spot-checked here, and the full decoder enumeration comes from `arith-reject-entrypoints-mirror-parents`. My independent work was on the in-circuit half and on the mod-p helpers.
- Static reading only. The constant equality was checked by script, and the structural equality of the permutations by reading. A running KAT (`permute24` vs `perm_block` vs `c_perm24` on random canonical inputs, and the W16 gate's `test_eval_fns`) would confirm it.
