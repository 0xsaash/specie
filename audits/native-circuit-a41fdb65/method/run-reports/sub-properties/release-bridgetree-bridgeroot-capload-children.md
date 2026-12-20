# Sub-property Audit Run: Release / bridge tree insertion / bridge root composition / capacity load

**Batch**: `security-properties.md`, the depth-1 children of "Bridge operation agreement" (Release agreement, Bridge tree insertion agreement, Bridge root composition agreement) and of "Capacity-class agreement" (Capacity load agreement).

**Items audited**:
- A (Release agreement): the argument closes. Release grandchildren were argued as part of A:
  - Gross reserve debit on the running balance; chain-separated nullifier insertion with intra-block repeat rejection; released coin `H(H([net],dest),H(nf,BSLT))`.
  - `release_fee = floor(2·bps·gross/1e4)` in-circuit, equal to the native `max(F_FEE,·)` on every node-acceptable gross; FLOOR on net; MAX_RELEASE_AMOUNT.
  - Ramp `h ≥ AGG_LAG+1`; domain at block height.
  - Batch PI equalities (chain, anchor, burn, vk_commit via `c_vk_commit_field` ≡ `verifier_only_commit_field`, digest, count, `D_release`) and the 49/57 PI layout.
  - Shape fixed by the designated common data on both sides; outcome classification.

  Residuals:
  - Native/recursive plonky2 verifier equivalence for an arbitrary registrant-chosen verifier-only value is proof-system behaviour, so it is excluded.
  - The committed batch partition and proof bytes are not bound in-circuit. The spec says this is by design.
  - The known pending rebake of `release-common.bin` (see Ambiguities).
- B (Bridge tree insertion agreement): the argument closes for verdict and roots. Covered: predecessor membership and update, 12-limb MS-first ordering, the +∞ zero successor, new-key non-membership, slot-boundary openings (empty `j`, non-zero `j-1`) ≡ native `H`, and capacity exhaustion (unsatisfiable vs reject). One Info gap was filed: native registry exhaustion is classified as a local fault, not a reject. It is unreachable under current parameters.
- C (Bridge root composition agreement): the argument closes. `bridge_root = h2(h2(h2(reg,null),[BROT,0..]),bd)` is identical on both sides, through `c_bridge_root` and `registry_tree.hpp:bridge_root`. Per-op `REG/NULL/BD` chaining at row 63 is pinned to the aggregate PIs. The aggregate's `bd_in = 0` and `bd_out` equal the block AIR `BDACC`. The identity pass-through when `bridgeOpDigest = 0` matches native no-op blocks.
- D (Capacity load agreement): the argument closes. Native `max(ins, ⌊s_real/8⌋+1) ≤ C`, with `s_real = n_cb+ins+outs+locks+regs+matured+releases`, is equivalent to the fold's `ins ≤ C ∧ segs ≤ 8C−1` over the same term set, including matured and releases. The class-C circuit's physical shape (C signature groups, 8C−1 segments) enforces it in-circuit. The Rust and Lean mirrors match.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Committed witness partition not bound in-circuit`. The bridge AIR forces non-decreasing slots and active ⇔ count ≥ 1, but allows gaps and arbitrary splitting. It never sees wire `b_cnt`, proof or vk bytes. Spec §sec:bridgeinwire says "One set of release effects can have different valid batch partitions, proof witnesses and payload roots". Effects agree; verdicts can differ only if the committed proofs are invalid while other valid proofs exist. A prior run already recorded this as the "body-variant attestation" ambiguity. Not filed.
- Inside A: `In-circuit release fee omits max(F_FEE,·)`. This holds because of the compile-time assertion `2·bps·FLOOR/1e4 ≥ F_FEE` for every era (`block_tx24.rs:293-302`) together with net ≥ FLOOR. The argument closes; it is load-bearing on that assertion.
- Inside A: `Release ramp upper bound`. `RLHD2` is 29 bits, so in-circuit releases need `h − 7 < 2^29`. That is unreachable below `HIST_MAX_HEIGHT = 2^24−2`. The argument closes; the bound is noted.
- Inside B: `Native off-root next index equals boundary-derived slot`. `BridgeState::Decode` forces occupied = `[0,H)`, and the trees only append or LIFO-revert, so the unique empty slot with an occupied predecessor is `H`. The argument closes.
- Inside B: `Capacity exhaustion classification`. Nullifier full → `ReplayedNullifier` (reject). Registry full → `Internal` → `RELEASE_VERIFY_UNAVAILABLE` → `ENGINE_POISONED`. Circuit: unsatisfiable. Filed at Info.
- Inside D: `Lenient pre-checks use matured = 0`. `SubmitBlock` (node_context.cpp:2869) and the manual mint (2235) pass `n_matured = 0`, which is monotone-lenient. The authoritative `DeriveV9Transition` (3293) uses `matured.size()`. The argument closes.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`.
- `security-properties.md`: header plus lines 90-125.
- `failure-modes.md`: lines 185-266 (bridge/release/IMT/root/capacity).
- `code-locations.md`: bridge/release/capacity entries.
- Prior run logs, for research only: `bridge-position-sequential-register-lock-children.md` and `bridge-capclass-aggpi-history-parents.md`.
- Spec tex §sec:bridgeinwire and def:relayedextra (lines 925-960, 1160-1180).
- `docs/spec/verifier-profile.json` release section.

Code read:
- Native C++:
  - `chainstate/bridge_state.cpp` (ApplyBlock, Decode, RegisterChain/CreditReserve)
  - `chainstate/block_commit.cpp:120-215`, `block_prescreen.hpp`
  - `consensus/bridge_release_gate.hpp`, `node/consensus/bridge_release.hpp`, `registry_tree.hpp`, `nullifier_tree.hpp`, `indexed_merkle.hpp`
  - `poseidon2_w24.hpp` (commitment, salt, nf_key, leaves)
  - `ledger.hpp` (fees, L_cap)
  - `consensus/block_shape.hpp`
  - `node_context.cpp` (2225-2245, 2855-2935, 3267-3300, 5655-5670), `node_fold_client.hpp`, `node_producer_env.hpp`, `fee_assembly.hpp`
  - `coin_state_commit_sink_graft.cpp` outcome mapping
- Circuit:
  - `air/bridge_block24.rs`: full eval (1285-2136), header/witness types
  - `air/block_tx24.rs`: release ramp 4040-4052, fee/gross/max 4400-4500, op leaf 3776-3830, floor 3693-3712, SEGACC/BLOAD 3626-3660, fee assertion 293-302
- Fold:
  - `fold_core.rs` (build_real_bridge_aggregate, bridge precheck/screen, root selection 770-910)
  - `pipeline.rs` (bridge_block_uniform_circuit, wrap_bridge_block_uniform_cached, D_release, canonical commons)
  - `gadgets.rs` (c_vk_commit_field, c_bridge_root, c_bridge_fold_weld, c_bind_bridge_domain)
  - `canonicity.rs` bridge wiring
  - `screen.rs`, `vk.rs`, `encoding.rs`, `abi.rs` (release ABI, profile pin), `prove.rs:parse_block_body`
- Rust validity crate: `bridge_verify.rs` (batch_seed / digest, PI layout), `signing_domain.rs:domain_limbs`, `state_machine.rs` fees, `hash.rs` commitment
- Vendored plonky2: `validate_shape.rs`, `fri/validate_shape.rs`, serialization `read_verifier_only_circuit_data`

## Argument summary

### A: Release agreement
**Claim (strongest reading).** For every release section at height h, the node accepts it iff the composed proof (block AIR + bridge AIR + in-circuit batch verification + fold welds) is satisfiable. On acceptance both sides produce:
- the same registry debit (gross);
- the same nullifier key insertion;
- the same released coin at the same slot;
- the same fee credited to the coinbase.

1. **Ramp.**
   - Native: `PrescreenBody` rejects `releases ≠ ∅ ∧ h ≤ AGG_LAG` (VALUE_FAIL). `BuildBridgeOps`/`TotalReleaseFees`/`apply_releases` treat ramp releases as absent.
   - Block AIR (`block_tx24.rs:4041-4052`): `srel·(h − 7 − d) = 0` with d a 29-bit decomposition, so h ≥ 7 ⇔ h > AGG_LAG.
   - Fold `parse_block_body` and `build_real_bridge_aggregate` refuse ramp releases.
   - Upper bound h < 2^29+7 is far above HIST_MAX. Agree.
2. **Membership and chain uniformity.**
   - Native: each batch slice shares one `chain_id`, which must be `IsRegistered` on the running registry (after this block's registrations/locks).
   - Bridge AIR: on release rows `CHAIN_ID = Σ BSEL_m·PI_chain_m` (1389-1408). The registry leaf keyed `CHAIN_ID` opens against running `REG_IN` (pins 5-8, rail A r30). `CHAIN_ID ≠ 0` via `CHAIN_ID_INV`.
3. **Parameter opening and VK.**
   - Native (`screen.rs:accept_batch_release_inner`): `chain_id_12(params) = chain_id`, cfg envelope = 1 with limbs 2..11 zero, `params[VK]/params[BURN]` equal the stored reg words. Stored words fold to the same chain_id: `Decode` checks `RegParamsChainId(p) = key`, and register stores `t.reg_params` under `RegParamsChainId`.
   - Circuit: pins 0-4 fold `W_PARAM` to `CHAIN_ID` (`cmp_en`). Envelope constraints 1410-1416. `BURN`/`VK_COMMIT` W_PARAM limbs equal the batch PIs. So CR ⇒ identical words.
   - VK commitment: native `verifier_only_commit_field(vo) = reg_vk_commit` over the canonical decode (cap height prefix checked equal to the common's `cap_height`; `read_merkle_cap` reads exactly 2^h hashes). In-circuit, `c_vk_commit_field(bvd)` is the same fold (DOM_VK_COMMIT, cap length, flat cap‖digest, 12-chunks zero-padded) and is gated equal to the batch `vk_commit` PI (pipeline.rs:876-892).
4. **Statement PIs.**
   - Native `verify_batch_burn_wrap` requires `|pis| = 57`, `D_release` suffix = `batch_release_preproc_commitment()`, and PI_CHAIN = chain_id, PI_ANCHOR = `AnchorFor(cid)` (running registry anchor), PI_BURN = reg burn. It also requires PI_DIGEST = `batch_statement_digest(items, domain_limbs(h))` and PI_COUNT = b_cnt.
   - In-circuit (uniform bridge circuit), each slot's proof is verified with the same `D_release` constants connected to `bp.public_inputs[49..57]`, and the same gated equalities to the bridge AIR batch PIs hold.
   - The bridge AIR's anchor PI = `ANCHOR`, which is the registry leaf's anchor (pin 5 hashes `ANCHOR` into the opened leaf).
   - The bridge AIR digest is seeded `[DOM_BURN_BATCH, count, net_lo, net_hi, fork_lo, fork_hi, 0..]`, with fork from `fork_pair_table` at `PI_HEIGHT` and network = `PI_NETWORK`. It folds `H(acc,[gross]) → H(·,dest) → H(·,nf)` per release in order (pins 35-37). This equals `batch_seed`/`batch_statement_digest`.
   - `c_bind_bridge_domain` welds `PI_NETWORK/PI_HEIGHT` to the fold network and the block height when bridge ops exist.
   - The layout is 49 statement + 8 = 57 in both code paths and in `verifier-profile.json` (`statement_public_inputs` 49, `wrapper_public_inputs` 57).
5. **Proof shape.**
   - The release wrap is a plonky2 proof. Native decodes against the designated common (`decode_proof_canonical`, re-encode equality), and `verify` runs `validate_proof_with_pis_shape` against common. Degree bits, opening counts and FRI shapes all come from common, not from the proof.
   - In-circuit, the shape is fixed by `batch_common` at construction, and verifier data is `add_virtual_verifier_data(cap_height)`.
   - The registrant controls only cap ‖ circuit_digest. Both verifiers bind those through the same commitment. Whether recursive and native plonky2 verification agree for arbitrary verifier-only data is a proof-system property (excluded).
6. **Nullifier.**
   - Key: native `nf_key = h2(cid, h2(nf,[NULL,0..]))`; bridge AIR pins 17-18 compute the same.
   - Freshness: native `contains_key` then splice. Circuit: low leaf with `LOW_KEY < key < next` (or next = 0) opened in running `NULL_IN`, and `NULL_OUT` chained per op.
   - Intra-block repeat: rejected on both sides (sequential running root).
   - Non-canonical nf: rejected at parse; never reaches the circuit.
7. **Reserve.**
   - Native: `rs.amount = eff.gross`; `apply_releases` pre-checks per-chain sums, then inserts the nullifier and debits sequentially.
   - Circuit: 4×16-bit limbs `new + gross + c = old + c'·2^16`, final carry 0 (no underflow). The same `ANCHOR`/`MONO` columns hash into the old and new leaf (pins 5, 14), and the pointer `P2` is held from pin 7 to 16, so only the balance changes.
   - Other chains: untouched (single leaf rewrite).
   - The aggregate pre-check is equivalent to sequential debits, because the phase contains debits only.
8. **Fee and amount.**
   - Native: `CheckRelease` gives gross ≤ A_MAX, ≤ 1e9, `fee = max(F_FEE, ⌊gross·2bps/1e4⌋)`, `gross − fee ≥ FLOOR`.
   - Block AIR: RELG is 32-bit; `MAX − gross ≥ 0` (4483-4492). RELF satisfies `rbps·gross = RELF·1e4 + r`, 0 ≤ r ≤ 9999. `INO = gross − RELF` with 16-bit limbs. The floor gate covers `sc0·srel`.
   - The bridge AIR also caps gross ≤ MAX_RELEASE_AMOUNT (rows 36-37).
   - The max(F_FEE) term is redundant for gross ≥ FLOOR (compile-time assertion). For gross < FLOOR both sides reject.
   - AREL sums RELF into the coinbase equation; native `TotalReleaseFees` does the same. `bps` agreement is the separate security-fee schedule item; a related issue is already filed.
9. **Released coin.**
   - Native `bridge_released_coin_12(net,dest,nf)` = commitment over salt `h2(nf,[BSLT])` (raw nf).
   - Bridge AIR pins 28-31 compute the same, then `H(coin, nf)` becomes the release leaf right child. The leaf is `H([4,TXI,SLOT,gross_lo,gross_hi,0..], ·)` (pin 33), which equals the block AIR's leaf (`RELG` in limbs 4-5, `RELPAIR`). That ties the block AIR's inserted coin and slot to the bridge AIR's derivation.
10. **Partition.**
    - Native: `1 ≤ m ≤ 4`, `b_cnt ≥ 1`, `Σ = n_rel`, contiguous slices, one chain per slice.
    - Circuit: one-hot BSEL on releases; slot non-decreasing (`BDIFF`); active ⇔ count ≥ 1; count PI = number of releases in the slot.
    - The effects agree. The wire partition is not bound in-circuit; this is a design choice (sub-leaf above).
11. **Outcome classification.**
    - Block-fixed conditions are block rejects: shape/count/chain mismatch/non-canonical words/empty proof or vk → BadReleaseProof → VALUE_FAIL; verifier rc > 0 (Malformed, ParamMismatch, ProofOrVkRejected, PiUnbound, AmountRange, BelowFloor, AmountLimitExceeded) → BadReleaseProof; gate → BRIDGE_MISMATCH.
    - Local faults are unavailability: rc < 0 (−1 bad args/unknown network, −2 non-canonical local reg words, −3 caught panic), missing verifier with require, a registered chain missing reg words/anchor (checked after `IsRegistered`, so the order is right) → `RELEASE_VERIFY_UNAVAILABLE`.
    - In the accept path every proof-dependent panic site is caught internally and returns a rejection code. `decode_proof_canonical` and `verify_supplied_wrap` both use `catch_unwind`, and `amount_word_12` runs only after the range checks.
    - Every input comes from the parent and same-block state at block height h, never from the tip.

**Conclusion A.** The argument closes, apart from the excluded proof-system equivalence and the known rebake.

Confirm by test:
- `tests/release_native_fold_parity.rs`, extended with a VK whose cap height prefix differs, a gross of 1e9+1, a gross at the FLOOR boundary in each bps era, and a batch whose second release names another chain;
- mock-prove a two-batch, same-chain block through `build_real_bridge_aggregate`, with the node `ApplyBlock` on the same body (expect equal `REG_OUT/NULL_OUT` and bridgeRoot).

### B: Bridge tree insertion agreement
**Claim.** For registrations (registry) and releases (nullifier), the node's insertion succeeds iff the bridge AIR's insertion constraints are satisfiable on the running root, and both produce the same post-root.

1. **Predecessor.**
   - Native `low_leaf(k)`: the leaf with `word_lt(v,k) ∧ (is_inf(next) ∨ word_lt(k,next))`.
   - Circuit: the low leaf (`LOW_KEY`, next pointer) is hashed (pins 5-8 registry / 19-20 nullifier) and opened in `REG_IN`/`NULL_IN` (rail A half 1 / rail B half 1).
   - Comparator windows (rows 0-11, 12-23) shift `SH_A/SH_B` one limb per row starting at limb 11, so the most significant limb is compared first. This equals `imt::word_lt`. The borrow arithmetic gives strict `<`. Window 2 accepts `next = 0` via `C_BALLZ` (= `is_inf`). Limbs are canonicity-checked.
   - In a well-formed sorted list the satisfying leaf is unique, so the predecessor is the same as native.
2. **Update.**
   - Registry: the new low leaf `H(vslot_old, H(cid,[j]))` (pins 9-10) keeps the payload and repoints next. The new leaf `H(H(cid,H(anchor_genesis,[REG,0..])), H(low.next))` (pins 11-13) equals `register_chain`'s splice and `leaf_hash`.
   - Nullifier: pins 21-23 equal `insert`'s splice and `leaf_hash` (`next_index % p` with index < 2^30).
3. **Non-membership.**
   - Strict `LOW_KEY < k < next` excludes k being present.
   - Register `CHAIN_ID ≠ 0` equals native's zero refusal (in any case unreachable: hash).
4. **Slot boundary.**
   - Register: rail B half 1 opens slot `ALLOC_IDX` as empty (0) in `MID_ROOT` and writes `H_APP_LEAF` → `REG_OUT`. Rail B half 2 opens `PREV_LEAF` at `ALLOC_IDX−1` in `MID_ROOT`, and window 3 requires `0 < PREV_LEAF`.
   - Release: the same, with rail A half 2 doing the append (`MID_ROOT` → `NULL_OUT`).
   - Native allocates `j = H`. `Decode` enforces `leaves = [0,H)` and the trees are append-only with LIFO revert, so occupied = `[0,H)`. The unique empty slot with an occupied predecessor is `H`. Same root.
5. **Capacity.**
   - `ALLOC_IDX` = a 30-bit `MB_IDX` (r30, register) or `MA_IDX` (r62, release), and also `MB_IDX+1` at r62. So `ALLOC_IDX ∈ [1, 2^30−1]`. A full tree has no empty slot, so it is unsatisfiable.
   - Native nullifier full → reject. Native registry full → `Internal` → unavailable/poison. This is the Info issue filed; unreachable since 32·(2^24−2) < 2^30.

**Conclusion B.** The argument closes; Info gap filed.

Confirm by test:
- a node test with `H = 2^30` on each tree (expect Internal vs ReplayedNullifier);
- mock-prove a registration whose key sorts above all keys (next = 0) and one below the first non-sentinel key, cross-checking against `conformance/registry_kats.json`/`nullifier_kats.json`.

### C: Bridge root composition agreement
1. **Formula.**
   - Native `bridge_root = h2(h2(h2(reg,null),[0x42524F54,0..]), bd)` (`registry_tree.hpp:240-245`).
   - Circuit `c_bridge_root`: `perm(reg‖null)`, then `perm(·‖[DOM,0..])`, then `perm(·‖bd)`, taking the first 12 lanes. This is the same as `hash_two_n12`.
   - It is welded to header word `PW_OFF_BRIDGEROOT` (canonicity.rs:1141).
2. **Chaining.**
   - Bridge AIR: `REG_IN/NULL_IN/BD_IN` of segment i+1 = `REG_OUT/NULL_OUT/P_TMP2` of segment i (row 63). The first and last rows are pinned to PIs. NOP keeps REG; non-release keeps NULL; NOP keeps BD (`r34_nop`). Non-NOP ops are a prefix.
   - `c_bridge_fold_weld`: with a non-zero digest, `agg.reg_in/null_in` = entering latest, `agg.bd_in = 0`, `agg.bd_out = block BDACC`, latest = `agg` outs.
3. **Identity.**
   - With a zero digest (no lock/reg/rel segments), latest = entering and the aggregate is ignored.
   - Native: no v2/v3/releases ⇒ `ApplyBlock` is a no-op and `bd = 0`.
   - Releases at h ≤ AGG_LAG are rejected natively (prescreen) and unsatisfiable in the block AIR.
   - Genesis bridge root = `bridge_root(reg_genesis, null_genesis, 0)` pinned at the base (canonicity.rs:426).
4. **Native connect.** Compares `BridgeRoot(bd)` after `ApplyBlock` with the header bytes. Byte compare of canonical encodings.

**Conclusion C.** The argument closes.

Confirm by test: diff the C++ `bridge_root` against `c_bridge_root` on random inputs (conformance `registry_kats.json` bridge-root vector), plus a block with only a lock (digest ≠ 0, NULL unchanged).

### D: Capacity load agreement
1. **Native.** `block_capacity_load = max(ins, ⌊s_real/8⌋+1)` with `s_real = n_cb+ins+outs+locks+regs+n_rel+n_matured` (`ledger.hpp:47-110`). The class is the smallest of {128,256,512} ≥ load. The authoritative check is `DeriveV9Transition` with `matured.size()` from `ComputeRingTransition`.
2. **Fold.** `parse_block_body` builds segs = coinbase + matured + inputs + outputs + lock + register + releases, and n_real = signatures = inputs. It rejects `n_real > C ∨ segs > 8C−1`. Since `⌊s/8⌋+1 ≤ C ⇔ s ≤ 8C−1`, this is the same predicate over the same terms. The class passed to the fold (`DeriveLoadClassFromBlockWire`, `BlockSegParams`) uses the bundle's matured count.
3. **In-circuit.** The class-C circuit has exactly C signature groups and 8C−1 segment slots, with padding tagged inactive. A block exceeding them cannot be laid out without dropping segments, which breaks the state/exec/bridge digests. The AIR's `SEGACC`/`BLOAD` (no matured term, ceil) is the base-fee L(h), not L_cap; it is a separate, ticked item.
4. **Mirrors.** Rust `state_machine::block_capacity_load` and Lean `CapacityFormula` use the same floor+1 and term set.

**Conclusion D.** The argument closes.

Confirm by test: blocks with `s_real ∈ {1023, 1024}` at class 128 (native class 128 vs 256; fold accepts at 128 iff s ≤ 1023), with matured = 2 included.

**Issues filed**:
- `native-registry-full-registration-classified-local-fault-not-reject` (Info).

**Unanchored findings**: none.

**Out-of-scope observations**:
- On REGTEST with `NullReleaseVerifier` and `require_verify = false`, `ApplyBlock` skips release-proof verification and the witness canonicity/LocalStateMissing checks. A regtest node therefore accepts release proofs the circuit rejects. This is limited to the dev network: startup requires a verifier elsewhere, and the toggle is test-only.
- `SubmitBlock` and manual mint use `n_matured = 0` in pre-checks. This is lenient and superseded by `DeriveV9Transition`.

**Items to add to enumeration lists**:
- **To `security-properties.md`**, under Release proof and public-input binding: `In-circuit release fee equals native release_fee on every node-acceptable gross` (relies on the `2·bps·FLOOR/1e4 ≥ F_FEE` const assertion; drop the max term only while it holds).
- **To `failure-modes.md`**:
  - `Tree-full condition classified differently between the two indexed trees natively (reject vs local fault), or vs circuit unsatisfiability`.
  - `Compile-time parameter assertion that makes an in-circuit simplification (fee max term, amount caps) equivalent is removed or weakened without changing the AIR`.
- **To `code-locations.md`**:
  - `prover/validity/src/air/block_tx24.rs` lines 293-302 (release-fee/F_FEE const assertion).
  - `prover/fold/specie-fold/src/gadgets.rs:c_bridge_root/c_bridge_fold_weld/c_bind_bridge_domain` (143-232).
  - `prover/fold/specie-fold/src/pipeline.rs:bridge_block_uniform_circuit` (839-922).
  - `node/src/chainstate/bridge_state.cpp:Decode` (H/leaf-range invariants).
- **To `spec-statements.md`**: §sec:bridgeinwire "One set of release effects can have different valid batch partitions, proof witnesses and payload roots." (spec tex line 946).

**Missing from targets**: none.

**Ambiguities / uncertainties**:
- Known pending rebake, recorded once: the in-circuit batch slot verifies against `dummy_batch_burn_wrap().common` (built from source), while the native production screen and fold decode use `release-common.bin`. The startup pin (`CheckReleaseProfilePin`) compares the source-built common's SHA against `release_profile_pin.gen.h`, which is derived from the checked-in profile. These currently predate the recursion-profile raise (23/59/62), so production startup or verification would mismatch until rebaked. No further effort spent.
- The committed witness partition and proof bytes are not bound in-circuit (spec-sanctioned). Whether "the node rejects a body with garbled committed proofs that a different valid proof set would satisfy" counts as a property violation is a design question already raised by a prior run. Not filed here.
- Equivalence of the native and recursive plonky2 verifiers for arbitrary registrant-chosen verifier-only data is assumed (proof-system scope).
- The batch does hang together: A, B and C share the bridge AIR/fold context. D is disjoint but small, and it was argued fully.
