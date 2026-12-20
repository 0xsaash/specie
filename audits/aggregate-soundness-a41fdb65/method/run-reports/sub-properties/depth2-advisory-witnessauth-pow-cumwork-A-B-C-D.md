# Sub-property Audit Run: advisory coverage, fold witness authentication, in-circuit PoW, cumulative-work exactness (A-D)

**Batch**: `security-properties.md` l.50 (Proof-system soundness / Vendored proof-system fork integrity / Upstream advisory coverage); l.82 (Aggregate statement binding / Chain continuity / Fold witness authentication); l.84 and l.85 (Aggregate statement binding / Proof-of-work and cumulative-work soundness / {Per-block PoW check in-circuit, Cumulative-work arithmetic exactness}).

**Items audited**:
- B (Fold witness authentication): the argument closes for the recursive branch. Every bundle-supplied witness the fold consumes is anchored, in a circuit, to a value read from the verified predecessor's PIs or to a circuit constant: coin-state paths go through block AIR PI `old_root`, which is welded to `r_in`; the ring slot opening goes through the in-circuit Merkle update against `q_in`; coinbase preimages go through the ring old leaf; registry and nullifier splices go through the bridge aggregate's entering roots, which are welded to the carried roots. At the base case the state-root anchor is `initial_root`, which is not pinned in-circuit. That gap is already filed (`genesis-state-root-not-pinned-in-fold-circuit`) and is not re-filed here. Cited: `canonicity.rs build_cyclic_ivc_canonicity_classed` 711-888, 1040-1053, 1106-1111, 1122-1142; `gadgets.rs c_bridge_fold_weld` 165-204; `block_tx24.rs` eval 3441-3445, 3512-3533, 3756-3768.
- C (Per-block PoW check in-circuit): the argument closes for the sign bit, the exponent bound, mantissa placement and the full-width `hashPow <= T_dec` comparison over boolean, MSB-first, canonically ordered bits. Nonzero holds only through the inlined work AIR, which has no solution at T = 0. The MAX_TARGET rule is not enforced in-circuit. That gap is already filed (`fold-nbits-decode-omits-max-target-bound`, Info) and is not re-filed. Cited: `gadgets.rs c_nbits_to_target` 521-573; `canonicity.rs` 928-960; `header.rs target_from_nbits`/`meets_target`; spec #nbits-decode-def, #pow-hashpow-def.
- D (Cumulative-work arithmetic exactness): the argument closes. The work AIR forces `W*(T+1) + R = 2^256` as an integer equation, with `0 <= R <= T` and W, R < 2^256, so `W = floor(2^256/(T+1))` exactly. The fold accumulates 16 canonical 16-bit limbs with 17-bit split carries and a zero final carry. Cited: `validity/src/air/work24.rs Work24Air::eval`; `work_inline_lab.rs direct`/`emit`; `canonicity.rs` 1073-1083; `mmr.rs work_from_target`; spec rule:forkchoice (l.189).

**Items deferred**:
- A (Upstream advisory coverage): deferred again, for the same reason as the eight earlier runs. `targets/upstream/` and `targets/specie/deps/` still do not exist. The operator's init note says pristine bases and `ADVISORIES.md` were placed there, but they are not in this container. There is no network, and nothing in the tree lists the advisories published against Plonky3/plonky2 (Polygon or Telos) after the bases, so the "each published advisory" quantifier cannot be closed. I spot-checked two of the six recorded dispositions (`prover/validity/vendor/PATCHES.md` l.50-57) and both match the code. GHSA-m23j: `plonky3/fri/src/verifier.rs` l.35-40 rejects a query-count or round-count mismatch. GHSA-f69f: l.106-112 rejects anything but a single reduced opening at `log_max_height`. `MultiField32Challenger` (GHSA-vj64) is not used in `validity/src` or `specie-fold/src`. A re-dispatch needs `targets/upstream/ADVISORIES.md` (or GHSA exports for Plonky3/Plonky3, telosnetwork/plonky3, 0xPolygonZero/plonky2 and the Telos GoldiBear fork) and the post-base histories, with A dispatched alone.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside B: `Coin-state path anchoring`. The block AIR's first-segment running root and every R_{H-1} path root equal PI `old_root`, which the fold equates to the carried `R_latest`. The argument closes on the recursive branch. The base case rests on the unpinned `initial_root` (known issue).
- Inside B: `Ring slot opening anchoring`. The in-circuit ring Merkle update uses one shared sibling vector for the old and new leaf. The old root equals the carried `Q_latest` (or the `Q_genesis` constant), and the slot equals the low `ring_depth` bits of the canonical height. The argument closes.
- Inside B: `Coinbase-preimage anchoring via the ring leaf`. The block AIR ties its matured-insert output commitments to PIs `matured_leaf`/`mcb1`/`has2mat`. The fold re-hashes those PIs into the ring old leaf, which is authenticated against `q_in`. Empty slots force `matured_leaf = 0` and `has2mat*mcb1 = 0`, giving `h2(0,0)`, the empty-ring leaf. The argument closes, given AIR internals that are supply-integrity scope.
- Inside B: `Registry/nullifier splice anchoring`. When `bridge_sel` = 1, the bridge aggregate's entering roots equal the carried roots, and `reg_initial`/`null_initial` equal the genesis constants at every step. When `bridge_sel` = 0, the latest roots equal the entering roots and no splice is consumed. The argument closes. Splice-internal Merkle soundness belongs to the bridge-block AIR.
- Inside C: `Exponent band, including e = 0`. The circuit rejects e = 0 outright, which is stricter than the spec's formula. That is equivalent under the spec, because e = 0 always decodes to T = 0, which `0 < T_dec` forbids. Holds.
- Inside C: `Decoded-target nonzero by cross-component dependency`. `0 < T_dec` is enforced only because the inlined work AIR has no 256-bit W at T = 0. Holds today, but fragile. Already described in the filed MAX_TARGET issue, so not re-filed.
- Inside D: `Work AIR column-sum bound`. Every column equation's two sides stay below 2^22, which is much smaller than p, so the field equalities are integer equalities. Holds.

**Context loaded**: AUDIT-PROCESS/GUIDE/AVOIDING-FALSE-POSITIVES (head)/TEMPLATE; `security-properties.md` header, Out of scope and l.40-100; TARGET.md; operator init notes. Spec statements: #nbits-decode-def, #pow-hashpow-def, rule:forkchoice (l.189), #chainagg-pow-cumwork (l.345), the aggregate PI layout (l.321), the genesis/network paragraph (l.425) and the `work_proofs` description (l.859). Code-locations: `witness_bundle.hpp/.cpp`, `bundle.rs`, `fold_core.rs` (precheck, `witnesses_from_bundle`, `ring_statement_from_slot`, `fold`, `set_work_witness`), `canonicity.rs` classed builder (whole), `gadgets.rs` (`c_perm24`, `c_bridge_fold_weld`, `c_bind_bridge_domain`, `c_canonical_msg_word`, `c_bind_height_limbs`, `c_pow_hash_combiner`, `c_nbits_to_target`), `work_inline_lab.rs`, `work24.rs`, `header.rs`, `mmr.rs`, `ring_w24.rs`, and `block_tx24.rs` PI constants and eval excerpts. Prior research: `depth1-continuity-pow-genesis-fork-A-B-C-D.md` (C and B sections) and the advisory sections of the depth2/3/4 runs. Issues consulted, not re-filed: `fold-nbits-decode-omits-max-target-bound`, `genesis-state-root-not-pinned-in-fold-circuit`.

## Argument summary

### A. Upstream advisory coverage (deferred)

**Claim**: each advisory published against Plonky3 or plonky2 (upstream or the Telos forks) after the vendored bases is patched in the vendored code, or the affected code is unreachable in the production configuration.

- **Per-advisory half**: holds for the six recorded rows. I re-checked m23j, f69f and vj64 in this run. Earlier runs checked 3g92, vrmm and hj49, including the pinned-VK `luts = 0` check.
- **Completeness half**: cannot be argued. No advisory set is present in the tree. I do not list advisories from memory, because an unverifiable list would give false assurance.
- **What would close it**: diff the six-row table against the advisory export. For each new entry, trace the affected function to a production call site, or to a configuration invariant that holds on every production path.

### B. Fold witness authentication

**Claim (strongest reading)**: for any witness bundle W, if the fold circuit is satisfiable with predecessor P (verified, cond = 1) or at the base case (cond = 0), the proven transition `(R, Q, reg, null) -> (R', Q', reg', null')` is a function of the carried entering roots and the block. No bundle value reaches the proven outputs except through a check against a carried root or a circuit constant. Adversary: a prover who chooses W, every fold witness and the block proofs. Proof-system soundness of the component proofs is assumed (sibling items).

What the bundle carries (`bundle.rs` l.79-140): `s_paths` (AuthPath against R_{H-1}), `ring_slot` (index, leaf_old, siblings), `matured` (CoinbasePreimage amount/owner/salt), and `bridge` (RegPath/RegSplice/NullPath/NullSplice/SlotOpening per op).

1. **Coin-state paths.** Natively, `witnesses_from_bundle` (`fold_core.rs` 101-163) converts R_{H-1} paths into live siblings and rejects a bundle whose implied root ≠ header stateRoot. That check is only a prover-side gate. In-circuit:
   - The block AIR constrains the running root CR to PI `old_root` on the first segment: `sgen*(CR - r_old)` (`block_tx24.rs` l.3517).
   - CR chains across segments (l.3518-3519), and the last segment exits at PI `new_root` (l.3520).
   - Each path's live root equals CR (l.3512).
   - Each delete/insert/mature segment's R_{H-1} path (`rpo`) roots at PI `old_root` (l.3533).
   - The fold equates PI `old_root` to `r_in = cond ? inner.R_latest : initial_root` (`canonicity.rs` 1040-1046), and `new_root` to header stateRoot and `R_latest` (912, 965).

   On the recursive branch, the anchor is the verified predecessor's `R_latest` (PI offset 12..24 of the inner proof, read from `inner.public_inputs[RW..2RW]`). A stale or other-branch path fails the AIR's Merkle constraints. **Holds.** At cond = 0 the anchor is `initial_root`, a free PI. It is tied to the genesis value only natively (known issue, not re-filed).

2. **Ring slot opening.**
   - The in-circuit ring update (`canonicity.rs` 851-872) takes `statement = (leaf_old, leaf_new, q, q_new, slot)` and `siblings`, and recomputes both roots with the same siblings and the same `split_le(slot, ring_depth)` bits. The left/right select order matches native `root_from_path`.
   - `q` must equal `q_in = cond ? inner.Q_latest : q_initial` (1047-1053), and `q_initial` is asserted equal to the `Q_genesis(ring_depth)` constant (977-984).
   - `slot` equals `le_sum(hcanon_bits[0..ring_depth])` of the canonical new height (1106-1111).
   - The bundle's `ring_slot.index` and `leaf_old` never enter the circuit as trusted values. Index is native-only. `leaf_old` lands in `statement[0..12]`, which is connected to the fold's re-hash of block PIs (885-888).
   - `q_new` is welded to header ringRoot and `Q_latest` (913, 986).

   So the siblings are authenticated by `q_in` (Poseidon2 collision resistance, out of scope), and the one-slot update is forced. **Holds.**

3. **Coinbase preimages.**
   - `bundle.matured` is passed to `parse_block_body` and becomes matured-insert segments in the block trace.
   - The AIR ties the first matured-insert output commitment to PI `matured_leaf` (l.3764) and the second to PI `mcb1` (l.3765). It forces `has2mat` boolean (3442), `(1-has2mat)*mcb1 = 0` (3768), and `matured_leaf = 0` when no matured segment fired (3445).
   - The fold sets the ring old leaf to `c_perm24(matured_leaf ‖ has2mat*mcb1)` (881-888). The native slot leaf is `h2(c0, c1)` with missing entries zero (`ring_w24.rs leaf_of`), and an empty slot is `h2(0,0)`.

   So the preimages must open the commitments stored in the predecessor's ring at this height's slot: same count, same commitments. A fabricated preimage changes the commitment and breaks the ring-path check against `q_in`. Claiming "no matured coinbase" for a full slot gives `h2(0,0)` ≠ the stored leaf. **Holds.** That the AIR's insert commitment is computed from (amount, owner, salt) is an AIR-internal rule audited in supply-integrity.

4. **Registry and nullifier splices.**
   - `c_bridge_fold_weld` (`gadgets.rs` 165-204): `reg_initial`/`null_initial` are asserted equal to the genesis constants at every step.
   - `x_entering = cond ? inner_latest : initial`.
   - Under `bridge_sel` (digest ≠ 0), the bridge aggregate's entering roots `agg_pis[0..12]`/`[12..24]` must equal `x_entering`, its digest-in `agg_pis[24..36]` must be zero, and its digest-out `agg_pis[60..72]` must equal the block AIR's bridge-op digest.
   - The bridge aggregate is verified under a constant `agg_vd` (819-822).
   - Latest roots = `bridge_sel ? agg out : x_entering`, and they feed `bridgeRoot`, which is welded to the header (1134-1142).

   So every splice in the bundle is consumed by the bridge aggregate's AIR, whose entering roots are the carried ones. When there are no bridge ops, no splice affects the output. **Holds**, given the bridge-block AIR's internal Merkle soundness (sibling items l.95-98).

5. **Other-branch bundle.** All four anchors are carried PIs of the verified predecessor, and `hashPrev` is welded to the predecessor's `id_latest` (1054-1060). A bundle built against another branch's state either fails the constraints, or (if the prover also supplies that branch's predecessor) proves the correct transition of that other branch. Either way the result is never a different transition for the same predecessor. **Holds.**

**Failure-mode cross-check**: "value checked against a root also supplied in the bundle". None found: each check's anchor is an inner PI or a constant, never a bundle value. "Native precheck stands in for a circuit tie": the native prechecks (`precheck_header_canonicity` ring-Q check, `witnesses_from_bundle` root check, `precheck_sequential_bridge_witness`) all have in-circuit counterparts as listed above.

**Confirm/refute**: (a) A fault-injection prove with a bundle whose ring siblings are taken from a different Q: expect `check_trace`/plonky2 witness failure at the l.1051 `assert_zero`. (b) A bundle whose `matured` amount is incremented: expect a block-trace violation or a ring-leaf mismatch. (c) A bridge witness built against a stale registry root: expect `g_in` ≠ 0.

### C. Per-block PoW check in-circuit

**Claim**: for each folded header, the circuit enforces (i) sign bit 0, (ii) e ≤ 32, (iii) T_dec = CompactDecode(nBits) placed exactly, (iv) 0 < T_dec ≤ MAX_TARGET, (v) LE-integer(hashPow) ≤ T_dec, over the same nBits limbs and hashPow that define the block identifier.

1. **Limbs.** `pow_words[PW_OFF_NBITS..+2]` are split into 16 bits each (`gadgets.rs` 528-529). The same limbs are byte-split into the Blake3 preimage (`c_pow_hash_combiner` 482-484), so the decoded nBits is the identifier's nBits.
2. **Sign.** `hi[7]` is bit 23 = 0x00800000, asserted zero (531). (i) holds.
3. **Exponent.** For e ∈ 1..32 the circuit forms `ind_e = Π_k match(bit_k, e)` over the 8 boolean exponent bits, and connects `Σ ind_e` to 1. So the exponent byte lies in 1..32 and exactly one `ind_e` is 1. (ii) holds. e = 0 is rejected, which is stricter than the formula but spec-equivalent, since m ≫ 24 = 0 violates `0 < T_dec`.
4. **Placement.** Mantissa byte m (0 = LSB; byte 2 has its bit 7 forced to 0) goes to big-endian index `j = 34 - e - m`, and is dropped when `j > 31`. The value of j never goes below 0 because e ≤ 32 and m ≤ 2. This equals `m ≫ 8(3-e)` for e ≤ 3 and `m ≪ 8(e-3)` for e > 3, and it matches native `target_from_nbits` byte for byte (I checked e = 1, 2, 3 and e > 3). Output bits are boolean, since at most one `ind_e` is nonzero and each `(j, bit)` gets at most one mantissa bit per e. `pi[8j + 7 - bit]` is MSB-first. (iii) holds.
5. **Comparison.** `tgt_pi` is connected bit for bit to the work statement target (933-935), which the work AIR also asserts boolean.
   - The hash bit at step s is `out[w][8k + 7 - s%8]`, where byte = 31 - s/8. That is the MSB-first bit of Σ hashPow[i]·2^{8i}, with Blake3 output words packed LE, matching spec Def. pow and native `meets_target` (reverse, then a big-endian compare).
   - `ne = hb + tb - 2·hb·tb` is XOR. `eq_run` is the prefix-equality product. `lt_acc` adds `eq_run·(1-hb)·tb`, so at most one term is nonzero, at the first differing bit.
   - `le = lt_acc + eq_run` is asserted to be 1, which is exactly `hash ≤ target` over all 256 bits. The stray `builder.mul(hb, tb)` is unused and has no effect.

   (v) holds. Hash-bit booleanity relies on the Blake3 gadget, already ticked under "Header identifier derivation in-circuit".
6. **Nonzero.** T_dec = 0 is possible for e ∈ 1..32 with a zero mantissa, or with small e and a small mantissa. It is excluded only by the work AIR: at T = 0, `R ≤ 0` gives W = 2^256, which does not fit in 256 bits (see D). This holds by a cross-component dependency.
7. **MAX_TARGET.** No in-circuit bound exists, and the classed builder has no MAX_TARGET input. **Gap, already filed** (`fold-nbits-decode-omits-max-target-bound`, Info). Not re-filed. The aggregate's work is not inflated by this gap. Native `CheckProofOfWork` enforces the bound.

**Not bound, and documented as such**: `nBits = CompactEncode(T(h))`, i.e. canonical encoding and the ASERT value. The spec's "Proof coverage" remark disclaims ASERT, so this is not filed.

**Confirm/refute**: (a) A prove at nBits 0x207fffff under the depth-7 key (see the filed issue). (b) A negative test where hash = target + 1 fails `assert_one(le)`. (c) A KAT sweep of e ∈ {1, 2, 3, 4, 32} comparing in-circuit `tgt_pi` with `target_from_nbits`.

### D. Cumulative-work arithmetic exactness

**Claim**: for each block, the fold's work value W equals `floor(2^256/(T_dec+1))` exactly. The aggregate `cum_latest` is Σ W over blocks 1..H, as 16 canonical 16-bit limbs, with no wrap or overflow.

1. **Inlining is complete.** `work_inline_lab::direct` emits every symbolic constraint of `Work24Air` on a single row, and asserts the count is 2740. That count matches 512 (W, R bools) + 868 (carry bools) + 256 (target bools) + 16 (work groups) + 63 (columns) + 1024 (scan) + 1 (final). The emitter panics on any selector or next-row entry, so no constraint is dropped by a row gate.
2. **Integer equation.** For columns k = 0..62, `c_{k-1} + Σ_{i+j=k} w_i t_j + [k<32](w_k + r_k) = [k=32] + 256·c_k`, with `c_62` replaced by 0. Bytes are sums of boolean bits, so each is ≤ 255, and carries are 14 boolean bits, so each is ≤ 16383. The left side is ≤ 32·255² + 510 + 16383 < 2^21.1, and the right side is ≤ 1 + 256·16383 < 2^22. Both are far below p ≈ 2^31, so each field equation is an integer equation. Telescoping cancels the carries and gives `W·T + W + R = 2^256` exactly. The top column (i + j = 62) is covered, and the final column equation forces no carry past 256^63.
3. **Uniqueness.** The MSB-first scan enforces R ≤ T: `dec`/`ltr` latch at the first differing bit, `lt_here = (1-rb)·tb`, and the final check is `dec·(1-ltr) = 0`. The R-bit order `RBIT + 8(31 - s/8) + (7 - s%8)` matches the MSB-first `target_pi[s]`, and `tbyte(j)` re-derives LE bytes consistently. With `0 ≤ R ≤ T < T+1`, Euclidean division gives W = floor(2^256/(T+1)). At T = 0 the only solution is W = 2^256, which is unrepresentable, so the claim is unsatisfiable. For T ≥ 1, W ≤ 2^255.
4. **Work PI canonical.** `work_pi[g] = Σ_{j<16} wbit[16g+j]·2^j`, a canonical 16-bit limb.
5. **Accumulation** (`canonicity.rs` 1073-1083). `cum_in = cond·inner_cum[g]`, so it is 0 at the base case. On the recursive branch the inner proof is verified under the same circuit (cyclic VD binding, ticked), and its `cum_latest[g]` is a `le_sum` of 16 boolean bits, so by induction it is < 2^16. Each `s = cum_in + work_g + carry` is ≤ 2(2^16-1) + 1 < 2^17, and `split_le(s, 17)` is a unique decomposition because 2^17 < p. `cum_latest[g]` = the low 16 bits and the carry is bit 16. The final `assert_zero(carry)` rules out an overflow past 2^256, which makes it unprovable rather than wrapping. The PI slot `[56,72)` matches the layout (l.321), and the inner read offset `2RW + 2GW` matches the registration order.
6. **Native agreement.** `mmr::work_from_target` = `(~T/(T+1)) + 1` = floor(2^256/(T+1)), the same function. The external verifier compares the 16 limbs with node cumulative work minus genesis work (prior run, `abi.rs`, `DeriveAggVerifyInputs`), and nothing in this run contradicts that.

**Failure-mode cross-check**: wrap or overflow (the final carry is zero); non-canonical limbs (every limb is a bit `le_sum`); field-vs-integer aliasing (bounded column sums); an off-by-one in work (Euclidean uniqueness); quotient or remainder not range-checked (W and R are 256 boolean bits each); a dropped constraint during inlining (exact count, panic on selectors). None apply.

**Confirm/refute**: (a) A KAT on `work24` at T = 1, T = 2^232 - 1, T = 0x7fffff·2^232 and T = 2^256 - 1, compared with `work_from_target`. (b) A negative test with W+1 (and R adjusted) failing the column equations. (c) A fault test setting `inner_cum[15] = 0xffff` with `work_15 ≥ 1`, which must fail `assert_zero(carry)`.

**Issues filed**: none. Every gap found is already filed in this audit: `fold-nbits-decode-omits-max-target-bound` (C), `genesis-state-root-not-pinned-in-fold-circuit` (B, base-case state anchor).

**Unanchored findings**: none.

**Out-of-scope observations**:
- `fold_core.rs` `precheck_header_canonicity` checks the ring Q only when a predecessor is present, so at the base case a bad slot fails later in the prove. This affects liveness and diagnostics only.

**Items to add to enumeration lists** (not applied this run):
- **To `security-properties.md`** (under fold-witness-authentication): `Coinbase-preimage anchoring via the ring leaf — the matured-coinbase preimages the fold consumes are bound to the commitments stored in the predecessor's ring at this height's slot (count included), through the block AIR's matured PIs and the in-circuit ring path against Q_in.`
- **To `security-properties.md`** (under per-block-pow-check-in-circuit): `Decoded-target nonzero by explicit constraint — 0 < T_dec is enforced in the decode rather than only by the work AIR's unsatisfiability at T = 0.` (Hint quality; it currently holds.)
- **To `failure-modes.md`**: `A circuit predicate that holds only because an adjacent component has no solution at a boundary value (T = 0 in the work AIR standing in for the nonzero-target rule).`
- **To `code-locations.md`**: `prover/validity/src/air/block_tx24.rs` eval l.3441-3445 and l.3756-3768 (has2mat boolean, mcb1 mask, matured_leaf zero when no matured segment), and l.3512-3533 (CR/old_root/rpo anchoring); `prover/validity/src/ring_w24.rs leaf_of` (empty-slot leaf h2(0,0)).
- **To `spec-statements.md`**: none new.

**Missing from targets**:
- `targets/upstream/` (plonky3-telos-cf7bd91, plonky2_goldibear-3244adf7, plonky3-upstream-main, ADVISORIES.md). The operator notes say these were placed there, but they are absent from this container. They are needed for A. This repeats an existing `missing.md` entry.

**Ambiguities / uncertainties**:
- The B claim covers witness authentication against *carried* roots. At the base case the "carried" state root is `initial_root`, a free PI whose only authentication is native. I treat that as the known filed issue and do not count it against B's recursive-branch argument.
- For C, nonzero holds only through the work AIR. A future change that, for example, caches the work proof or lets the work statement admit W = 2^256 through a wider limb would silently drop it.
