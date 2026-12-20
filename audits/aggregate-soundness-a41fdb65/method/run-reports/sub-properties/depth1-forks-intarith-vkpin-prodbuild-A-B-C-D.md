# Sub-property Audit Run: depth-1 A-D (fork integrity, in-circuit integer exactness, VK/parameter pinning, production-build exclusion)

**Batch**: security-properties.md#vendored-proof-system-fork-integrity, #aggregate-statement-binding/in-circuit-integer-arithmetic-exactness, #verifier-designation-and-build-integrity/verifying-key-and-parameter-pinning, #verifier-designation-and-build-integrity/production-build-excludes-test-and-mock-verification. Each item was argued on its own claim; children were read and cited but are not ticked from this run.

**Items audited**:
- B (In-circuit integer arithmetic exactness): the argument closes for every integer relation the plonky2 fold, wrap and bridge-stage circuits enforce. Cumulative-work limbs are summed in 17-bit splits with the final carry asserted zero. The inlined work AIR keeps column sums below 2^22 with pinned 14-bit carries. Height is bounded below 2^24 by canonical bits. Every 31-bit decomposition has a band check or the patched `assert_canonical_bits`. Blake3 u32 adds take at most 3 terms in 18-bit splits. Hash ≤ target is a boolean MSB-first scan. Selectors are boolean and one-hot. Cited: `canonicity.rs` 693-710, 851-872, 890-960, 1074-1121, 1159-1178; `gadgets.rs c_u32_add`, `c_canonical_msg_word`, `c_assert_lt_p_band`, `c_hist_height_*`, `c_bind_height_limbs`, `c_nbits_to_target`, `c_all_zero12`, `c_hist_append`; `work_inline_lab.rs direct`; `validity/src/air/work24.rs eval`; plonky2 fork `split_join.rs split_le`, `range_check.rs low_bits/assert_canonical_bits`; `wrap.rs` 318-395. Not argued here: amount and fee sums inside the replayed block, bridge-block and batch-burn AIRs (see Ambiguities).
- C (Verifying-key and parameter pinning): the argument closes. Every in-tree verifier of untrusted proofs decodes key and common data from pinned bytes:
  - in-process aggregate and history-receipt verification: `FoldVkFor`, compiled in and digest-self-checked;
  - daemon verification: under the daemon's cached VK, whose bytes the node hashes against the pin on every verify-socket (re)connect;
  - release verification: frozen common data (`release-common.bin`, transitively pinned to a circuit-built common through the profile pin) plus only the verifier-only part of the supplied VK, canonically decoded and committed to the registered commitment.
  Outer FRI parameters come from the pinned common data. Aggregate verification touches no process-global or FRI-mode state. Cited: `abi.rs verify_aggregate_impl`, `specie_verify_history_receipt`, `specie_accept_batch_release_stateless`; `vk.rs verify_supplied_wrap`, `decode_verifier_only_canonical`, `verify_batch_burn_wrap`; `pipeline.rs canonical_batch_burn_common`; `server.rs serve_verify`; node `aggregate_verifier_fold.cpp`, `fold_vk.hpp`, `prover_client.cpp CheckVerifyVk/PreflightVkDigest`, `node_context.cpp VerifyHistoryReceiptForTip`, `init.cpp` 426-441; `cmake/GeneratedHeaders.cmake`. The pinned bytes themselves are stale (known; recorded once below).
- D (Production build excludes test and mock verification): **gap filed** as `fold-cdylib-shared-target-dir-admits-test-seams-build` (Info). The runtime-selection half closes:
  - mocks install only on regtest;
  - `-aggproof=0`, `-provefri≠0` and fold-less builds are refused on value-bearing networks;
  - the FRI mode is set and asserted through the ABI before any verification;
  - no Rust seam is exported over the C ABI;
  - C++ `SPECIE_TEST_SEAMS` code is reachable only from C++ tests;
  - the durable and sample caches affect only the daemon's bake, whose VK is digest-checked.
  The "cannot be compiled into" half does not close. Mock verifiers are compiled into every `specied` and gated only by chain type (no attack; recorded, not filed). The fold cdylib that the node links and RPATH-loads shares its path with `cargo test` builds that enable `test-seams` (filed).

**Items deferred**:
- A (Vendored proof-system fork integrity): deferred a third time for the same reason as `depth1-A-B-C-D.md` and `depth2-fork-bridge-history-hash-A-B-C-D.md`. `targets/upstream/` and `targets/specie/deps/` still do not exist, and no pristine Telos Plonky3 @ cf7bd91, plonky2_goldibear @ 3244adf7, Polygon branch points or advisory list exists anywhere in the container (re-checked this run with `find /`). Neither "differs only by documented changes" nor "includes every later upstream fix" can be argued from the tree. New in-tree evidence this run is below (debug-assert sweep and the patched `assert_canonical_bits` re-read). It found nothing beyond the already-filed Info issue. Suggested narrower scope, unchanged: once the bases and an advisory export are under `targets/specie/deps/`, re-dispatch A's two children separately. First run `diff -r` per vendored crate (`plonky2/src/recursion/`, `gadgets/range_check.rs`, `gadgets/split_join.rs`, `fri/`, `p3-uni-stark`, `plonky3/fri`, `merkle-tree`). Then check each advisory against both the native verifier and the wrap/fold replay.

**Items skipped with reason**: none.

**Sub-leaves identified** (each argued in this run):
- Inside B: `Multi-limb accumulator exactness`. Cumulative work is 16 limbs of 16 bits. Each step sums the predecessor limb (16-bit by cyclic induction), the work limb (16-bit `le_sum`) and a 1-bit carry into a 17-bit split, and asserts the final carry zero. **Closes.**
- Inside B: `31-bit decomposition canonicity`. Every decomposition of a full field element (header root limbs, digest limbs, height, wrap PoW and query samples) rejects values ≥ p, through `c_assert_lt_p_band` or the patched `assert_canonical_bits`. Decompositions narrower than 31 bits are exact by `split_le`'s zero-forced excess limbs. **Closes.**
- Inside B: `Inlined-AIR arithmetic exactness`. The work AIR inlined into the fold is a single row with no selectors (the emitter panics on any selector or next-row entry; the constraint count is asserted 2740). Its 63 column equations stay below p on both sides, so they are integer equations. With the last column pinned and r ≤ target, work = ⌊2^256/(T+1)⌋. **Closes.**
- Inside B: `Bitwise comparison and u32 arithmetic soundness`. These cover hash ≤ target, r ≤ target, the nBits exponent indicator and Blake3 adds and XORs, and they rest on every operand bit being boolean. Each input bit comes from `split_le`, a constant, or an XOR or one-hot product of booleans. **Closes.**
- Inside B: `Selector one-hotness`. Class, genesis-table and network selectors are `add_virtual_bool_target_safe` with Σ = 1 over a table far smaller than p. `bridge_sel` comes from `is_equal`, an inverse witness. **Closes.**
- Inside D: `Artifact identity of the linked verifier library`. The library the node loads is the one built with production features. **Gap (filed).**
- Inside D: `Mock verifiers compile-time exclusion`. **Gap, no attack; recorded, not filed** (see Out-of-scope/observations).

**Context loaded**:
- Process docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (headings and the Info rule), SECURITY-ISSUE-TEMPLATE. `security-properties.md` in full; `missing.md`; `context/specie/TARGET.md`, `research.md`. Research input: `runs/sub-properties/depth1-A-B-C-D.md` in full, the "Items audited" lines of the other four run logs, and titles and properties of the six plausible issues.
- failure-modes.md: "In-circuit hash and field arithmetic disagree...", including "Field-identity tricks"; "Vendored proof-system fork diverges..."; "Proof of work or cumulative work not exactly enforced"; "Verifier key or parameters selectable by the prover"; "Verifier runtime parameters not fixed..."; "Test, mock or forge code reachable in a production build". Used as checklists below.
- spec-statements.md: not re-read this run. The argument cites the rules already extracted and cited by earlier runs (#chainagg-pow-cumwork, #nbits-decode-def, #chainagg-pi-count-and-vk-pin, rule:aggproof).
- Code, fold crate: `Cargo.toml`; `config.rs` (whole); `abi.rs` 55-290 and 665-800; `vk.rs` 15-230; `server.rs` 122-420; `bin/specie-proverd.rs`; `pipeline.rs` 425-450, 560-580, 675-930, 1030-1160, 1545-1575; `gadgets.rs` 140-680; `canonicity.rs` 40-132, 676-1186; `work_inline_lab.rs`; `sample_cache.rs` 60-110; `native.rs` 290-335; `fold_cache.rs` 440-490; `prove.rs` 755-790.
- Code, validity and vendor: `validity/src/air/work24.rs` 1-258; `block_tx24.rs` test-fixtures gates. plonky2 fork `gadgets/range_check.rs`, `gadgets/split_join.rs split_le`.
- Code, node: `init.cpp` 340-560; `node_context.cpp` 425-440, 3975-4080, 5225-5290; `consensus/fold/` `aggregate_verifier.hpp`, `aggregate_verifier_fold.cpp`, `mock_aggregate.hpp`, `fold_vk.hpp` (+ gen header head), `prover_client.cpp` 395-420, 600-630, 760-860, `release_verifier.hpp`, `release_profile_pin.gen.h`, `history_receipt_verifier*.{hpp,cpp}`.
- Build and CI: `CMakeLists.txt` 25-60; `cmake/Rust.cmake`; `cmake/GeneratedHeaders.cmake` (grep); `cmake/gen_release_profile_pin.py`; `ci/prover-gate.sh` (grep and 340-450); `prover/fold/ci/cdylib_boundary.sh`; `ci/check_test_seams.py` 1-60; `ci/release_record.py` 40-75, 128-140; `ci/node_evidence.py` 90-120; `RELEASING.md` 1-60.

## Argument summary

### B: In-circuit integer arithmetic exactness

**Claim (strongest reading).** Some wrap, fold or bridge-stage plonky2 circuit may enforce a field equation that the design reads as an integer relation: a limb reconstruction, comparison, carry chain, height increment, work or cumulative-work sum, base-fee limb, or ring-slot or query index. For each such equation, the constraints present imply that every operand is a canonical integer in a range where the field equation has no wrap. A prover choosing every witness cannot satisfy the field equation with a non-integer or aliased assignment.

**Scope reading.** The fold and wrap circuits contain plonky2 constraints plus the wrap's verbatim replay of inner AIR constraints at ζ, which is extension-field arithmetic with no integer content. Integer relations inside the block AIR, the bridge-block AIR and the batch-burn AIR (fee split, amount sums, slack-based `gross ≤ cap`) are the AIRs' own constraints. The property paragraph assigns them to supply-integrity and bridge-release. The one inner AIR that is inlined as plonky2 constraints into the fold (`work24`) is treated here. Flagged under Ambiguities.

**Primitive facts used** (plonky2 GoldiBear fork):
- (P1) `split_le(x, n)` places n ≤ 31 bits in one `BaseSumGate` (limbs ≤ F::BITS). Excess limbs are asserted zero and the gate sum is connected to x. So for n ≤ 30 it forces 0 ≤ x < 2^n with unique boolean bits. For n = 31 every x < p has a decomposition, and so does x + p when x + p < 2^31. Canonicity needs an extra check.
- (P2) `c_assert_lt_p_band(bits)` sets is_max = Π bits[24..31] and low = Σ bits[0..24] (≤ 24 < p, so it is zero iff all are zero), and asserts is_max·low = 0. For p = 2^31 − 2^24 + 1, the values in [p, 2^31) are exactly those with bits 24..30 all 1 and low ≠ 0. So it rejects exactly the non-canonical decompositions.
- (P3) The patched `assert_canonical_bits` (PLONKY2-MOD #7) computes maybe_0 = 1 − (hi_sum − 7)·y. When hi_sum = 7, maybe_0 = 1 whatever y is, which forces lo_sum = 0. A prover's choice of y can only add constraints, never remove this one. `low_bits(.., false, EXP0)` thus yields canonical bits. Wrap PoW and query samples use exactly this (`wrap.rs:320`, `:384`).

**Steps (each with its anchor):**
1. **Header limbs.** Non-root limbs are `split_le(.,16)` twice, at `canonicity.rs:897-900` and in `c_pow_hash_combiner`, so they are exact 16-bit values by P1. Root and digest limbs go through `c_canonical_msg_word` (31-bit split plus P2), so they are canonical. Anchor: the tip header bytes hash to `id_latest`, which the native verifier compares with `pow_hash` of the node's header (`abi.rs:151-155`).
2. **nBits decode** (`gadgets.rs c_nbits_to_target`). It reads 16-bit splits of the nBits limbs, forces the sign bit to 0, and builds an exponent indicator as a product of bit or (1 − bit) over 8 boolean bits, with Σ_{e=1..32} ind_e = 1. So exactly one e matches the encoded exponent, which lies in [1, 32]. For a fixed e each output byte receives at most one mantissa byte (j = 34 − e − m is injective in m), so every target bit is boolean. Anchor: header nBits limbs (step 1). The missing MAX_TARGET bound is already filed (`fold-nbits-decode-omits-max-target-bound`); not re-filed.
3. **hash ≤ target** (`canonicity.rs:938-958`).
   - hb is an XOR output of the Blake3 gadget. XOR of booleans, `-2xy + x + y`, is boolean. tb is boolean by step 2.
   - ne is boolean; eq_run is a product of booleans.
   - lt_here = (1 − hb)·tb is nonzero only where ne = 1, and eq_run is 0 after the first difference. So at most one step_lt is nonzero, and le = lt_acc + eq_run ∈ {0, 1}.
   - `assert_one(le)` is therefore exactly the integer comparison of the two bit strings, MSB first. Byte and bit order were cross-checked against the nBits output layout (out_byte[0] is the most significant byte).
4. **Work** (`work_inline_lab::direct` over `work24::Work24Air`).
   - The emitter accepts only `Main{offset:0}` and public entries and panics on selectors, so this is a single-row relation with every constraint unconditional. The constraint count is asserted 2740.
   - In-row booleans: work bits, r bits, carry bits, target PIs, dec/ltr. Column k: carry_{k−1} + Σ_{i+j=k} w_i·t_j + [k<32](w_k + r_k) = out_k + 256·c_k.
   - Bounds: LHS ≤ 32·255² + 510 + (2^14 − 1) ≈ 2.10·10^6. RHS ≤ 1 + 256·(2^14 − 1) ≈ 4.19·10^6. Both are < p ≈ 2.13·10^9, so each column equation is an integer equation. The honest carry is ≤ 8194 < 2^14.
   - The last column is pinned with no carry out, so the telescoped sum is the integer identity w·(T + 1) + r = 2^256. The MSB-first dec/ltr scan forces r ≤ T (if a difference is decided, ltr must be 1).
   - So w = ⌊2^256/(T + 1)⌋ uniquely. T = 0 is unsatisfiable (w would need 257 bits).
   - Work PI groups are 16-bit `le_sum`s of bits. Anchor: target PIs connected bit-for-bit to step 2's output.
5. **Cumulative work** (`canonicity.rs:1074-1083`). For each g: s = cond·inner_cum[g] + work[g] + carry, then `split_le(s, 17)`; cum_latest[g] is the low 16 bits and the next carry is bit 16. At the end `assert_zero(carry)`.
   - work[g] < 2^16 (step 4).
   - inner_cum[g] < 2^16 when cond = 1: the predecessor is verified under this same circuit's VD (`conditionally_verify_cyclic_proof`, pinned natively by `check_cyclic_proof_verifier_data`), and its cum_latest are 16-bit `le_sum`s. When cond = 0 it is multiplied by 0.
   - So s < 2^17 and the split is exact (P1). The final carry is zero, so there is no wrap past 2^256.
   - Anchor: the native verifier compares the limbs with the node's own cumulative work (`abi.rs:162-166`). Limb order is LE 16-bit groups on both sides.
6. **Height** (`canonicity.rs:1084-1121`). new_height = cond·inner_height + 1.
   - `c_hist_height_bits(new_height)` does a 31-bit split, then P2, then forces bits 24..30 to zero, so 1 ≤ height < 2^24 and the field sum never wraps. By induction the predecessor's height satisfies the same bound.
   - `c_canonical_msg_word(new_height)` gives the 32-slot word used by `c_bind_height_limbs`. The block PI limbs are connected to `le_sum(bits[0..16])` and `le_sum(bits[16..32])`, so they are exact canonical 16-bit halves. The field-only reconstruction variant is test-only and unused (`c_bind_height_limbs_field_only_for_test`).
   - The ring slot is `split_le(slot, ring_depth)` (exact) connected to `le_sum(hcanon_bits[0..ring_depth])`, i.e. height mod 2^depth.
   - Anchor: native `pis[height] == height` (`abi.rs:167`).
7. **Base fee** (`canonicity.rs:922-928`, `1159-1178`). Header baseFee limbs 0..3 are 16-bit (step 1). Limbs 2 and 3 are asserted zero. The block PI_FEE limbs equal the header limbs through a one-hot select of a replicated single proof, which is exact. Parent fee and occupancy are selected (boolean `condition`) from the predecessor's 16-bit limbs or constants. The fold itself does no fee arithmetic.
8. **Blake3** (`gadgets.rs:264-296`, `298-356`).
   - `c_u32_add` takes ≤ 3 terms (asserted) and splits the 16-bit-half sums into 18 bits. 3·(2^16 − 1) + 3 < 2^18, so the sums are exact, and dropping bits 16-17 of the high half is reduction mod 2^32.
   - G uses 3-term and 2-term adds only. Every operand is boolean (constants, `split_le` bits, XOR of booleans, rotations).
9. **Selectors and zero-tests.**
   - Class selectors, genesis-table selectors and their Σ = 1 (`canonicity.rs:706-710`, `c_pin_network_from_genesis`): the table size is far below p, so exactly one is set.
   - `c_all_zero12` uses `is_equal`, the inverse-witness gadget, which is sound both ways.
   - `c_pin_header_limb` is a field equality (the 2^22 offset is a no-op).
   - The bridge uniform circuit's `gated_eq` uses `active`, which the bridge-block AIR forces boolean (earlier run). A nonzero non-boolean `active` would still force equality.
10. **Wrap circuit.** Its integer content is query indices and the PoW sample: canonical by P3, with the index connected to the witnessed `index0` that drives Merkle paths. Everything else is extension-field arithmetic.

**Failure-mode cross-check.**
- "Field-identity tricks (29-bit slack decompositions, limb sums without carry) relied on beyond the range where they are exact": not present in the plonky2 circuits. Every limb sum has an explicit carry split sized to its bound (steps 4, 5, 8).
- "Cumulative work accumulated in limbs whose carries are not range-checked or whose final carry is not asserted zero": step 5.
- "Per-block work not computed as floor(2^256/(T+1)) exactly": step 4.
- "hashPow-to-target comparison with wrong byte/bit order or strict vs non-strict": step 3 (non-strict ≤).
- "Height via field reconstruction without range checks": step 6.
- "Canonical bit decomposition of in-circuit challenges": P3. This is also its own child, not discharged here.

**Confirm/refute** (fault injections for when a toolchain is available):
- In `canonicity.rs:1078` change `split_le(s, 17)` to `split_le(s, 18)` and remove `assert_zero(carry)`. A cum-work wrap at 2^256 should become provable, which shows the final-carry check is load-bearing.
- Delete `c_assert_lt_p_band` from `c_hist_height_gate_bits`. A height of p + 5 encoded as 31 bits should then alias 5; expect the `height_limb_alias_lane` and `height_limb_binding` tests to fail.
- In `work24.rs` raise `CARRY_BITS` to 31. The column equations should then admit a wrapped carry; expect `work24` negatives to start passing forged work.
- Existing test hooks: `u32_add_contract`, `height_limb_binding`, `slot_opening_depth` (prover-gate 344-352).

### C: Verifying-key and parameter pinning

**Claim (strongest reading).** For every verifier that accepts proofs from an untrusted party (node aggregate verification in-process or through the daemon, history-receipt verification, release screen, light-serve receipts), all of the following hold:
- the key bytes (circuit digest and constants/sigmas cap), common data (gates, selectors, FRI config, challenge counts, PI count) and runtime parameters (inner FRI mode and the D_release pin) are the designated pinned values;
- none comes from the proof, the peer, the registrant beyond what the design allows, or a library default;
- a missing pin fails closed.

1. **In-process aggregate verification.**
   - `FoldVerifier::Verify` (`aggregate_verifier_fold.cpp:25-48`) takes `FoldVkFor(rules_version, ring_depth)`, compiled-in bytes from `fold_vk.gen.h`. An empty pin returns `VK_UNAVAILABLE`, which is fail-closed and covered by the verdict-mapping child.
   - `verify_aggregate_impl` decodes `VerifierCircuitData` (verifier-only plus common) from those bytes. It decodes the proof against `vk.common`, runs `check_cyclic_proof_verifier_data` (proof's VD tail equals the pinned digest and cap) and `vk.verify`. The outer FRI parameters, gate set and PI count are therefore those in the pinned bytes, not library defaults.
   - The path reads no process-global state. `network_of_genesis` is a static table and `Frontier::genesis` is pure. Its result is independent of the FRI mode and of every `OnceLock`.
2. **Pin integrity.** `CheckFoldVkDigest` compares embedded bytes with the embedded digest at startup (`init.cpp:441`). The generator runs at configure time and fails on drift from `conformance/` (`GeneratedHeaders.cmake`). This is generator-coupled; root C recorded that, and it is the separate child `generator-independent-pin-checks`.
3. **Daemon verification** (`-prove`).
   - The node's aggregate verifier becomes `VerifierClient`, which sends `OP_VERIFY` on the dedicated `.verify` socket.
   - `serve_verify` verifies with the `Arc` of VK bytes cached at bake time (`server.rs:122-160`).
   - `CheckVerifyVk` (`prover_client.cpp:805-818`) requests `OP_VK` on that same socket, which returns those same cached bytes. It compares SHA-256 of the returned bytes with SHA-256 of `FoldVkFor(...)`, at connect (`:404`) and on every reconnect (`:618`). A mismatch, or an empty pin, refuses the socket.
   - So the key used to verify is byte-identical to the pin (key-instance identity holds). The daemon ignores `rules_version` (`_rules_version`), but the node pins only ruleset 1, and the circuit forces the header's rulesVersion to 1, so the difference cannot produce an accept (see Observations).
4. **History receipts.** `VerifyHistoryReceiptForTip` passes `FoldVkFor(in.rules_version, RingDepth())`, empty → `HISTORY_VK_UNAVAILABLE`. It goes through the same `verify_aggregate_impl`.
5. **Release screen and release verification.**
   - `specie_accept_batch_release_stateless` uses `canonical_batch_burn_common()`. In production mode that is the `include_bytes!` of `release-common.bin`, through a mode-specific `OnceLock`.
   - `verify_supplied_wrap` checks: VK length bounds; cap height equal to the canonical common's; canonical decode of verifier-only data (re-encode equality); Poseidon2 commitment equal to the registered commitment. It then verifies with `common: canonical_common`. The supplied bytes therefore cannot replace gates, FRI or PI count.
   - `verify_batch_burn_wrap` then requires PI count = 57, the D_release suffix equal to `batch_release_preproc_commitment()`, and the statement equalities.
   - Pin chain: `gen_release_profile_pin.py` fails unless sha256(`release-common.bin`) equals the profile JSON's value. That value is compiled in as `RELEASE_COMMON_SHA256`. At startup `CheckReleaseProfilePin` compares it with sha256 of the circuit-built common, and D_release with the derived one (`init.cpp:433-439`, production mode). The runtime common therefore equals the pinned common, which equals the circuit the fold verifies in-circuit.
6. **Runtime FRI mode.**
   - `fri_params()` freezes the mode on first use, and `set_fri_mode` is compare-and-swap once. All `OnceLock`s derived from `make_config2()` (`D_RELEASE`, `D_BATCH_RELEASE`, `D_BRIDGE_BLOCK`, cached wrap circuits) are therefore built under the frozen mode.
   - The node calls `SelectAndAssertReleaseFriMode(prove_fri)` before any fold use whenever a verifier is wanted. `prove_fri` is forced to 0 on value-bearing networks (`init.cpp:365-371`).
   - `canonical_batch_burn_common()` reads `active_fri_mode()`, which does not freeze. It keeps separate PROD and DEV statics, so it cannot mix them.
   - The daemon calls `set_fri_mode(fri_mode)` first thing in `FoldCore::new`.
7. **In-circuit keys.** Component VDs in the fold are constants: block class VDs, the bridge aggregate VD, the stage-1 VD. Release VDs are witnessed by design and bound to the registered commitment in-circuit (earlier runs). Not re-argued.

**Failure-mode cross-check.** I checked each item in "Native key-pin checks missing, weak or applied to a different copy" (C-ABI accepts caller bytes; daemon copy; self-reported key; ignored selector; empty pin; generated header; cache-anchored only under env; daemon ignoring ruleset), "Key selection ... controllable by the prover" and "Runtime FRI mode ... selectable":
- The C-ABI takes caller bytes, but every caller passes pinned bytes.
- `CheckVerifyVk` hashes the bytes the daemon actually verifies with. `PreflightVkDigest` compares the self-reported STATUS digest, but it is only a preflight, and `CheckVerifyVk` is the binding check.
- An empty pin fails closed in every path.
- The env default of dev FRI (`SPECIE_FOLD_PROD` unset ⇒ mode 1) is overridden by the explicit setter, which the node calls before use. The aggregate verifier does not depend on the mode at all.
- Common data is never decoded from untrusted bytes. Aggregate common data comes from pinned bytes; release common data is frozen.
All closed.

**Known (operator), recorded once and not filed:** the checked-in fold VKs, `docs/spec/verifier-profile.json` (and so `release-common.bin` and the release pin header) and the derived fixtures predate the recursion-profile raise (23/59/62). One rebake is pending. Until then `CheckReleaseProfilePin` would refuse to start a production node (fail closed), and the pinned fold VK would reject source-built aggregates.

**Confirm/refute.**
- Run `specie_verify_aggregate` with the regtest KAT and a VK whose common data has `num_queries` reduced. The cyclic VD check should still pass if only the common data differs, because the digest is not recomputed from it. This shows that pinning the *bytes* (not only digest and cap) is what fixes the common data. Expected: such a VK is only reachable by changing `fold_vk.gen.h`, whose digest check would fail.
- Daemon: serve a different VK on `.verify` and confirm `CheckVerifyVk` refuses it.

### D: Production build excludes test and mock verification

**Claim (strongest reading).** In a production node (`specied` on mainnet or testnet), the prover daemon it spawns, and the light server:
- (i) no mock, null-accepting or scripted verifier, no forge seam, no development cache mode and no non-production FRI mode can be selected at runtime by configuration, environment or input;
- (ii) none of that code is compiled into the shipped artifacts.

**(i) Runtime selection: closes.**
- **Mocks.** `-provemock`/`-verifymock` → `EnableMockVerifier`/`EnableMockProducer` return false unless `ChainType::REGTEST` → `InitError` (`init.cpp:524-560`, `node_context.cpp:4056-4080`). No RPC or P2P path calls them (grep). A value-bearing node with mock flags fails at init. `NullVerifier` is the default only until init installs `FoldVerifier` or `VerifierClient` on every value-bearing node (`want_verify = value_bearing && !mock`). A fold-less build is refused on value-bearing networks (`init.cpp:514-522`).
- **Enforcement off.** `-aggproof=0` is refused on value-bearing networks (`init.cpp:355-362`).
- **Dev FRI.** `-provefri≠0` is refused on value-bearing networks (`:365-371`). The mode is set and asserted through the ABI (C step 6). The env default to dev applies only if nothing set the mode first. A daemon in dev mode produces a VK that fails `CheckVerifyVk`.
- **Forge seams (Rust).** They are gated by `#[cfg(feature = "test-seams"|"test-fixtures"|"fault-injection")]`. Every one is a thread-local or static that defaults off, set only by Rust functions. The C ABI exports only the twelve `specie_*` functions in `abi.rs` (plus `validity`'s wallet ABI), none of them seam-gated. `ci/check_test_seams.py` enforces the source gating.
- **C++ seams.** `SPECIE_TEST_SEAMS` is defined for all targets when `BUILD_TESTING=ON`. It gates bridge-seeding, snapshot-replacement and throw-injection methods that only C++ tests call. No RPC calls them; the light-serve `*ForTest` helpers are rate-limiter introspection.
- **Development cache.** The node sets `SPECIE_FOLD_SAMPLE_CACHE=1` and `SPECIE_FOLD_CACHE_DIR` for the daemon under `-prove`. The cache feeds only the daemon's bake: the production fixed point is anchored through `anchor_or_reject`. Any change to baked constants changes the VK, which `CheckVerifyVk` rejects. The in-process verifier never reads the cache.

**(ii) Compile-time exclusion: does not close.**
- (a) **Artifact identity (filed, Info).** The production cdylib is built into `prover/fold/target/release`, the same path that `cargo test --release` (dev-dep self-feature `test-seams`) and `--features fault-injection` write. The node imports and RPATH-loads that path, and nothing checks the features of the loaded library. CI runs this sequence routinely (`prover-gate.sh` 344-385 then `cdylib_boundary.sh`), and `node_evidence.py` builds against the same directory. Issue: `fold-cdylib-shared-target-dir-admits-test-seams-build`.
- (b) **Mock verifiers are compiled into every `specied`.** `mock_aggregate.hpp` is included by `node_context.cpp`, and `MockAggregateVerifier` and `MockFoldClient` are instantiated there. They are excluded only by the runtime chain-type check. This is exactly the enumerated failure mode "Mock aggregate or release verifier compiled into every build and excluded only by a runtime network check". It needs `-regtest`, an operator choice, on a chain whose genesis no value-bearing peer shares. There is no attacker path, so it is recorded, not filed; root C reached the same conclusion. The sub-property wording ("cannot be compiled into") is stricter than the code.

**Failure-mode cross-check** ("Test, mock or forge code reachable in a production build"), item by item:
- Mock compiled in with runtime gate: (b).
- Feature macro per target: `SPECIE_HAVE_FOLD` gates each verifier factory in one TU, and the history verifier notes the ODR care.
- Null verifier default with one refusal site: `init.cpp:514-522` is the single site, and `want_verify` covers all value-bearing paths.
- Test kits as unconditional public modules: `testkit.rs` is compiled into the cdylib unconditionally, but its forge functions are seam-gated. Not reachable through the ABI.
- Forge seams through feature unification: (a).
- C++ seams for every target: yes, but not reachable.
- Runtime test switches: none found on verification paths.
- Seam-gating CI patterns: not re-audited.
- Weaker gadget variants: `*_for_test` gadgets are `pub` and unconditionally compiled, but no production builder calls them (grep).
- `debug_assert` soundness checks: none on verifier paths. Sweep: `abi.rs:107` (precondition only); plonky2 `fri/verifier.rs:31`, matching upstream and covered by `validate_fri_proof_shape`; `merkle_proofs.rs` structural asserts.

## Issues filed

- `/workspace/audits/aggregate-soundness/issues/plausible/fold-cdylib-shared-target-dir-admits-test-seams-build.md` (Info; violates `#verifier-designation-and-build-integrity/production-build-excludes-test-and-mock-verification`).

## Unanchored findings

None.

## Out-of-batch findings and observations (not filed)

- **Mock verifiers compiled into `specied`** (D (b) above). Suggest moving `mock_aggregate.hpp`/`mock_release.hpp` and the `-provemock`/`-verifymock` handling behind a compile-time regtest/test option, so the claim holds literally.
- **Daemon ignores `rules_version`** (`server.rs` `_rules_version`). The in-process verifier returns `VK_UNAVAILABLE` (2) for a ruleset with no pin, while the daemon verifies under its baked v1 key and returns a reject (4/5). Verdict classes diverge between the two installations: "local gap, do not penalise" versus reject. It cannot become an accept, because the circuit pins rulesVersion = 1 in the header limbs. This belongs to the verdict-mapping child.
- **`verify_aggregate_impl`'s history-anchor check is `#[cfg(feature = "history")]`.** A fold library built with `--no-default-features` would skip it silently. That is harmless today: the anchor is derived in-circuit from `id_initial`, which is table-pinned and natively compared with gid. CMake uses default features. Matches the failure mode "Optional public-input block checked only under a feature flag".
- **`PreflightVkDigest` compares the daemon's self-reported STATUS digest.** It is only a preflight; `CheckVerifyVk` (hash of returned bytes) is the binding check. Noted for the key-instance-identity child.
- **Release record hard-codes `"SPECIE_FOLD_PROD": "1"` and reads `fold_default_features` from `Cargo.toml` text** (`release_record.py:135-140`). This is evidence for the release-record-binding child (cited in the filed issue).
- **Known (operator):** stale fold VKs, verifier profile and fixtures (23/59/62), one rebake pending. Recorded once under C.

## A: in-tree evidence gathered this run

- `assert_canonical_bits` in the fork carries the PLONKY2-MOD #7 marker. Its logic was re-derived above (B, P3) and is sound for KoalaBear (EXP0 = 31, EXP1 = 24).
- `split_le` (fork `gadgets/split_join.rs`) asserts excess limbs zero and connects the reconstructed sum, as upstream does. `range_check` = `split_le`.
- Debug-assert sweep over the verifier files of both forks found no soundness check enforced only in debug builds. This bears on the failure mode "Vendored fix enforced only by `debug_assert`".
- Everything else is as in `depth1-A-B-C-D.md` (marker inventory, six advisory dispositions matched to code, recursion-core record contradiction, already filed).

## Missing from targets

- Pristine Telos Plonky3 @ cf7bd91, plonky2_goldibear @ 3244adf73897aad38a038531fe2d00168ded50d8, Polygon Plonky3/plonky2 at the Telos branch points, and an advisory export (`ADVISORIES.md` or GHSA dump). Needed for A, both halves. Still absent (re-checked `targets/`, `/`). Already in `missing.md`; no new entry.
- The cargo toolchain (`nightly-2026-10-08`) or its source, to confirm the cdylib output-filename and uplift behaviour the filed issue relies on. Could be settled by running the reproduction in the issue in a container with cargo. Not a target dependency; note for the operator.

## Items to add to enumeration lists (proposed only; none applied)

- **To `security-properties.md`** (under production-build-excludes-test-and-mock-verification): `Linked-artifact feature identity: the fold library and daemon binary the node loads at runtime are the ones built with production features, checked by an exported build-info value at startup, and not an artifact another (test) build wrote to the same path.`
- **To `security-properties.md`** (under in-circuit-integer-arithmetic-exactness): `Inlined-AIR exactness: an inner AIR inlined as plonky2 constraints (work24) is single-row and selector-free, or its selectors are reproduced, and its column-sum bounds stay below p.`
- **To `failure-modes.md`**: `Production and test builds of a cdylib share one cargo target directory and profile; cdylib outputs carry no metadata hash, so a test build with forge features overwrites the library the node loads through RPATH.`
- **To `failure-modes.md`**: `Verifier-daemon request field (ruleset/version) ignored, so the daemon and in-process verifiers return different verdict classes for the same input.`
- **To `failure-modes.md`**: `Inner AIR inlined into a recursive circuit through a symbolic-expression emitter that silently drops selector or next-row terms (here it panics; a variant that maps them to constants would weaken the relation).`
- **To `code-locations.md`**: `cmake/Rust.cmake` (fold target dir, import, RPATH: lines 88-121, 167-176); `prover/fold/ci/cdylib_boundary.sh`; `ci/node_evidence.py build_current_revision`; `ci/release_record.py build_info`; `prover/fold/specie-fold/src/work_inline_lab.rs direct/emit`; `validity/src/air/work24.rs eval`; plonky2 fork `gadgets/split_join.rs split_le`; `node/src/consensus/fold/prover_client.cpp CheckVerifyVk/PreflightVkDigest`.
- **To `spec-statements.md`**: none new.

## Ambiguities / uncertainties

- **B's boundary.** I read "wrap and fold circuits" as the plonky2 circuits plus any inner AIR inlined into them as plonky2 constraints (`work24`). Integer relations inside the block, bridge-block and batch-burn AIRs, which the wrap replays verbatim (fee split, amount sums, `gross ≤ MAX_RELEASE_AMOUNT` slack), are AIR constraints that the property paragraph assigns to supply-integrity and bridge-release. If the coordinator intends "fee and amount sums" to include them, the in-AIR range checks need a separate dispatch, scoped to `block_tx24.rs` fee and amount columns and `bridge_block24.rs` AMT_LO/AMT_HI slack (lines ~1146, 1483, 2019).
- **D's literal wording.** "Cannot be compiled into a production node" is stricter than the design (runtime-gated mocks). I report D's runtime-selection half as closing and the compile-time half as not closing, with one Info filed and one observation.
- **Filed issue depends on cargo behaviour.** The cdylib filename without a metadata hash and the re-uplift of a fresh unit could not be executed here. The issue gives the exact reproduction.
