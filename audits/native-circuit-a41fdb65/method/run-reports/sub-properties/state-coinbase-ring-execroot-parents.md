# Sub-property Audit Run: state-tree / coinbase / ring / executionRoot parents

**Batch**: `security-properties.md` top-level parents at lines 73, 80, 85, 91. These are internal nodes, audited as parents: each argues the parent claim, then judges whether its children, as written, compose to it.

## Items audited
- A (State-tree update agreement (placement P1–P9): the node and the circuit apply the same operations at the same slots and reach the same state root). The parent argument closes. Native `BuildBlockOps` → `BuildPlacedBlock` → `ApplyPlaced` (`indexed_engine_inc.hpp:apply_block_placed`, `indexed_ledger.hpp:ledger_apply_block_placed`) is checked against the block AIR's per-segment two-path update (`block_tx24.rs:3482-3530`). The circuit's op sequence is forced to equal the node's because the executionRoot leaf is built from the same cells that drive the leaf update (`block_tx24.rs:3775-3811`). The P2/P3 verdicts coincide: running path plus parent (RP) path in-circuit, against `consumed`/`created` plus a running-tree check natively. Tree hashing matches (`state_tree.hpp:RadixTree`, `state_engine.hpp:PersistTree`). No issue filed.
- B (Coinbase and emission agreement: the coinbase is accepted by the node if and only if the circuit accepts it, with the same value split). The parent argument closes. Native `validate_block` (`ledger.hpp:481-618`) and `TotalReleaseFees` (`block_prescreen.hpp`) are checked against the AIR coinbase block (`block_tx24.rs:3728-3760`, `3900-3933`, era 4350-4395, release fee 4421-4498). The terms, count, salt and integer exactness agree, and the value split is bound through `ringRoot` (`canonicity.rs:877-887, 913`). No issue filed.
- C (Coinbase ring and maturity agreement: the ring transition and matured-coin insertion agree between node and circuit). The parent argument closes. `NodeContext::ComputeRingTransition` (`node_context.cpp:3191-3240`) and `CoinbaseMaturityRing` are checked against the fold's inline ring update (`canonicity.rs:851-887, 978-986, 1047-1054, 1107-1111`) and the block AIR's matured PIs (`block_tx24.rs:3428-3441, 3759-3768`). Slot, pop, replace, leaf encoding, matured order and count, and the empty-pop regime all agree. No issue filed.
- D (Execution-root and bridge-op digest agreement: the node and the circuit compute the same `executionRoot` and `bridgeOpDigest` from the same operations). The parent argument closes. `ComputeExecutionRoot` / `ComputeBridgeOpDigest` (`block_transition.cpp:212-269`, `exec_root.hpp`) are checked against the AIR's DACC/BDACC folds (`block_tx24.rs:3775-3825`). The leaf layout, seed, order, absence of padding, the coinbase exclusion and the bridge subset agree. DACC is welded to header `executionRoot` (`canonicity.rs:914`). BDACC is welded to the bridge aggregate and `bridgeRoot` in the production bridge lane (`canonicity.rs:1121-1150`, `gadgets.rs:165-204`). No issue filed.

## Items deferred
- None of A-D.

## Items skipped (with reason)
- None.

## Sub-leaves identified
- Inside A: `Op-kind state-effect routing agreement`: op types 0/1/2/4 touch S, op types 3/5 and the block's own coinbase do not, and the routing is the same natively (`TouchesStateTree`, `BuildPlacedBlock`) and in-circuit (`NNODE`/`ONODE` sc1 transition with `sicm1 - scbc1 - scb2c1 + matc1`, `sdcm1`). The argument closes. No existing child names this, but A depends on it.
- Inside A: `Neutral rows open an empty slot`: coinbase, lock, register and padding rows perform an empty-to-empty update. Coinbase rows also need the slot empty in the parent (they have `sins=1`). The honest witness supplies `i_first` / `i_last` slots that are empty in the parent and unused by the block (`witness_emitter.cpp:BuildStateWitnesses` 100-150, 189-201). The argument closes on the completeness side.
- Inside B: `Coinbase equation integer exactness`: `ACB - em - Σsec - Σrel = kc·2^16` on the lo limb and `-kc` on the hi limb, with `kc ∈ [-2048, 2047]` (`block_tx24.rs:3901-3916`). All limb sums are below 2^26, far under p/2, so the field equations imply the integer equation. Completeness needs `n_tx + n_rel + 1 ≤ 2048`; the node bounds this by 512 (L_cap) + 32 (`MAX_BRIDGE_PROOFS`) + 1. The argument closes.
- Inside B: `Release fee max(F_FEE, ·) omitted in-circuit is equivalent on the valid domain`: the AIR uses `floor(2·bps·a/1e4)` with no F_FEE floor. Any release with net ≥ FLOOR has a ≥ 21000, so the ad-valorem term is at least 16 > F_FEE. The compile-time assert at `block_tx24.rs:~293-309` pins this. The argument closes, but only because of the current parameters (guarded).
- Inside C: `Matured count forced by the ring leaf alone`: `leaf_old = h2(matured_leaf, has2mat·mcb1)` together with `(1-has2mat)·mcb1 = 0` and `(1-t1_last)·matured_leaf = 0` forces the in-circuit matured count and order to equal the popped list (0, 1 or 2 entries), independently of `executionRoot`. The argument closes.
- Inside D: `Bridge-op digest is a function of the executionRoot op sequence`: BDACC folds the same `leaf` cell as DACC, on the subset of rows where `slock+srel+sreg` is set. Natively, `BuildBridgeOps` shares `AppendBodyOps` with `BuildBlockOps` (same `txi`, same ramp gate, `eff_index = 0` for locks and registrations). Equal executionRoot therefore implies equal bridgeOpDigest. The argument closes.

## Context loaded
- `security-properties.md`: the full file. `failure-modes.md`: lines 145-185 (placement, coinbase, ring, exec-root sections) plus the grep hits for carry, ordering and capacity. `spec-statements.md`: placement P1–P7/P9 (lines 107-149), def:ring (489-497), rule:cbsalt (521-523), rule:coinbase (565-569), blockproof fee split (713), def:execroot (649), P7 path binding (695). Also the spec tex `rule:coinbase` and P8.
- Code read:
  - Node: `node/src/chainstate/block_transition.{hpp,cpp}` (all), `block_commit.cpp` (Connect 64-281), `block_prescreen.hpp`, `coinbase_ring.hpp`, and in `node_context.cpp`: ComputeRingTransition, DeriveV9Transition, DeriveCheckedEffects, VerifyBlockRootsForAdmission. `node/consensus/exec_root.hpp`, `ledger.hpp` (emission, fee functions, validate_inner, validate_block, validate_placement, apply_block), `ring.hpp`, `state_tree.hpp`, `indexed_tree.hpp`, `indexed_engine_inc.hpp` (spend/create placed, apply_block_placed), `indexed_ledger.hpp` (placed apply), `src/ledger/coin_state.cpp` (ApplyPlaced), `src/ledger/ledger_abi.cpp` (ValidateAssembled), `src/consensus/bridge_op_ceiling.hpp`, `src/consensus/fold/witness_emitter.cpp` (BuildStateWitnesses), and the `coin_state_commit_sink_graft.cpp` connect call.
  - Circuit: `prover/validity/src/air/block_tx24.rs`: column map; preprocessed trace 3237-3277; eval 3294-3530 (flags, prefix, TXIDX, index-bit accumulation, Merkle and RP paths, CR chain); 3540-3600 (buckets); 3692-3830 (commitment/floor/lock, coinbase salt and PIs, matured PIs, op-type, leaf, DACC, BDACC); 3897-3933 (coinbase equation, emission); 4040-4051 (ramp); 4350-4498 (era, sec fee, release fee/gross). Also `air/ring24.rs`, `exec_root.rs`, and `state_machine.rs` constants. In `prover/fold/specie-fold/src/`: `canonicity.rs` (classed lane 676-1206), `gadgets.rs:c_bridge_fold_weld`, `vk.rs`, `bin/gen_fold_vk.rs` (lane pinning), and `prove.rs` (BlockAir construction).

## Argument summary

### A: State-tree update agreement

Claim (strongest reading): for every parent state S_prev (root R_prev = parent `stateRoot`) and every body, the node's ApplyPlaced verdict (OK/REJECTED) and post-root equal what the block proof can attest. That is, (i) every node-accepted placed block has an honest trace with `r_new` equal to the node root, and (ii) every accepting trace whose `op_digest` equals the node-recomputed `executionRoot` applies exactly the node's ops and reaches the node's root.

1. **The circuit op sequence equals the node's.** Each active non-coinbase segment folds exactly one leaf at its sc1 row (`g_dacc = (sc1 - scbc1 - scb2c1)·ia`). The leaf is `h2([op_type, TXIDX, IDXLO_W, IDXHI_W, RELG_LO, RELG_HI, 0^6], RIGHTB)` (`block_tx24.rs:3797-3806`).
   - `op_type = sins + scb + scb2 + 2·smat + 3·slock + 3·srel + 5·sreg`. The flags are boolean, `sdel+sins+slock+sreg+smat = ia`, `srel ⇒ sins`, and `scb`/`scb2` exclude the others. So op_type ∈ {0,1,2,3,4,5} uniquely.
   - `IDXLO_W`/`IDXHI_W` are constant across the segment and equal the path-bit accumulation at `smlast` when `sopw` is set (`3448-3468`). They are zero for lock, register, coinbase and inactive rows.
   - `RIGHTB` is the sc1 perm output `oo` (the commitment C) for ops 0/1/2. It is `h2(C, NF)` for releases and the sc0 output carried in `ONODE` for locks and registrations.
   - The fold is welded to header `executionRoot` (`canonicity.rs:914`). The node recomputes executionRoot from its own op list at connect and admission (`DeriveCheckedEffects` 3864, `VerifyBlockRootsForAdmission` 3926). Under Poseidon2 collision resistance, the circuit's folded sequence of (op_type, tx_index, slot, right Word) therefore equals the node's.
2. **The same cells drive the state update.** At sc1:
   - `next[ONODE] = sdcm1·ia·o` and `next[NNODE] = (sicm1 - scbc1 - scb2c1 + matc1)·ia·o`, with the same `o = oo(i)` that the leaf uses (`3503-3507`).
   - The path bits whose accumulation gives `IDXLO_W` are the same `BIT` cells that order the old and new Merkle inputs (`3490-3498`).
   - So op 0 deletes C at the slot, op 1/2/4 insert C at the slot, op 3/5 and coinbase rows are no-ops, and the slot is the exec-root slot (P7).
   - The node routes identically: `TouchesStateTree` = {0,1,2,4}, and `BuildPlacedBlock` groups matured, then per-tx inputs/outputs, then releases (`block_transition.cpp:26-40, 154-183`).
3. **The verdicts coincide (P1–P3).**
   - P1: in-circuit, slot < 2^30 by the 30 path levels (PLO for 16 levels, PHI for 14). Natively, `i >= LEDGER_CAPACITY (2^30)` rejects.
   - P2: in-circuit, the running-path old leaf must be C (`smlast·(o - CR)`) and the parent path must hold C (`RPNODE` at sc1 = `sdcm1·ia·o`, `smlast·(sdel+sins+smat)·(rpo - r_old)`). Natively, `spend_at_placed` requires `i ∉ consumed`, `i ∉ created` and `set_load(c) ∋ i`. That is equivalent to "in the parent, not yet consumed", which is equivalent to the running and parent checks together.
   - P3: in-circuit, the running old leaf must be 0 and the parent leaf 0. Natively, `create_at_placed` requires `i ∉ consumed` and `!key_present`. That is equivalent to the running and parent emptiness checks together.
   - Every cross-op interaction gives the same verdict on both sides: spend a created slot, create at a consumed slot, double spend, double create. This includes matured slots, because they go into the node's `created` set.
4. **The root computations match.**
   - Leaf = C, empty = `W12ZERO`, `parent = h2(left, right)`, with LSB-first path bits from the leaf (bit 0 → node on the left). This holds in `state_tree.hpp:root_rec/extend` (`zero[k] = h2(zero[k-1], zero[k-1])`), in the identical `PersistTree` (`state_engine.hpp:675-710`), and in the AIR (`INO = bit ? (sib, on) : (on, sib)`; PLO = 2^(r-2)).
   - Depth is 30 on both sides (`LEDGER_DEPTH`, `STATE_DEPTH`).
   - CR chains through segments: `sgen` sets it to `r_old`, `smlast` hands off to the next segment, and `sfin` gives `r_new`. The fold welds `r_new` to header `stateRoot` and `r_old` to the previous aggregate's latest root.
5. **Padding is neutral.**
   - `ia` is constant within a segment, never rises again once it drops, and is zero after `sfin`. An inactive row forces all op flags to 0. That gives an empty-to-empty update with no fold.
   - Tail rows past `real` inherit `ia = 0`.
   - The completeness side is the `i_last` sub-leaf above.
6. **P4/P6/P9.**
   - P4: neither side checks allocator policy. `ApplyPlaced` takes recorded slots, and the circuit takes any path.
   - P6 and P9 are outside the state root.
   - P8 is reorg, which is out of scope (`state-consistency`).

Composition of children: the six children (P1, P2, P3, P5, root computation, padding) cover steps 3-5. Step 1-2 ("the circuit applies exactly the node's op set, routed by kind") is carried by D's child "the same witnessed operations determine both the state transition and the root" and by the unlisted routing sub-leaf. A therefore composes only together with D's binding child plus the routing sub-leaf. I recommend adding that sub-leaf under A (see below).

### B: Coinbase and emission agreement

Claim: the node accepts the coinbase list (count, amounts, owners) iff the circuit does, and both sides use the same commitments.

1. **Count.**
   - Natively, `1 ≤ n_cb ≤ MAXCB=2` (`DeriveV9Transition`, `validate_block`).
   - In-circuit, segment 0 is always a coinbase: preprocessed `SCB` from `ops[0]`, and `prove.rs:1131` maps later CoinbaseInsert segments to OutputInsert. `scb·(1-sins) = 0` makes it active.
   - A second coinbase exists only on segment 1 and only when `has2_pi = 1` (`3340-3346`). There is no third.
2. **Salt.** Both sides use `h2([h mod 2^32 mod p, 0^11], [j, 0^11])`. Natively this is `CoinbaseSalt` / `coinbase_salt_12`. In-circuit it is `SALTPERM` / `SALTPERM1` with `height_f = PI_HEIGHT` limbs (`3724-3746`), and `economics = true` in production (`prove.rs:1134`).
3. **Commitments are exposed and bound.**
   - `ccb_pi = oo` at the seg-0 sc1 row, and `ccb1_pi = oo` at the seg-1 sc1 row (the latter is 0 when `has2 = 0`).
   - The fold computes `leaf_new = h2(ccb, has2·ccb1)` and welds the ring `Q'` to header `ringRoot` (`canonicity.rs:877-887, 913`). The node checks header `ringRoot` against `ComputeRingTransition` with `this_cb` built from the body.
   - So the commitments (and hence amounts and owners, i.e. the value split) are equal.
4. **Amounts.** The AIR range-checks each amount to two 16-bit limbs (`ARLO`/`ARHI`, `g_amt`), which gives ≤ 2^32-1 = A_MAX. The node rejects amounts above A_MAX. Coinbase amounts are floor-exempt on both sides: in-circuit `g_floor` excludes `scb`/`scb2` via `out`.
5. **Emission.**
   - In-circuit there is a one-hot over eras 0..26 plus a terminal flag, with `height = 210000·k + rem` and `rem ≤ 209999` (non-terminal) or `height ≥ 27·210000` (terminal, by a 32-bit borrow check). Emission is `Σ e_k·(5e7 >> k)`, and 0 when terminal.
   - Natively it is `era ≥ 64 ? 0 : 5e7 >> era`.
   - Since 5e7 < 2^26, eras ≥ 26 give 0 on both sides. They are equal for every height below p.
6. **Total equation.** In-circuit: `ACB = em + Σ_tx SEC + Σ_rel RELF` (exact, see sub-leaf). Natively: `Σcb = emission(h) + Σ sec_fee_of(tx) + TotalReleaseFees`, with `required ≤ MAXCB·A_MAX`.
   - Per-tx SEC equals native `sec_fee` (prior run, child "Security-fee schedule").
   - RELF equals native `release_fee` on the valid domain (sub-leaf).
   - The node's `required > 2·A_MAX` branch cannot be satisfied in-circuit either, because ACB ≤ 2·(2^32-1). So the verdicts are equal.
7. **Release fees only post-ramp.** Natively, `Prescreen::ReleaseHeight` rejects releases at h ≤ AGG_LAG. In-circuit, `srel·(h - 7 - d) = 0` with d range-checked (`4042-4051`). Both reject.

The children (emission, total equation, count and salt, PIs and presence bits) compose to B. Two inputs are proved elsewhere: per-tx sec-fee agreement (Fee agreement) and release-fee agreement (Bridge release). Commitment-function agreement belongs to the hash-primitive parent.

### C: Coinbase ring and maturity agreement

1. **Native ring.** `ComputeRingTransition` rebuilds an N-slot ring (N = `nCoinbaseMaturity` = 2^`nRingDepth`) from ancestors h-1 … h-N+1. It pops block h-N's coinbase as `matured_out` and pushes `this_cb` at `h mod N`.
   - Leaf = `h2(c0, c1)` with absent lanes 0. The root is binary Merkle with LSB-first indices (`coinbase_ring.hpp`).
   - Genesis has an empty body (`GetBlockBody` at height 0), so the genesis root is the empty ring (`RingGenesisRoot`).
2. **Circuit ring.**
   - The fold's inline two-leaf update recomputes old and new roots up the same path with shared siblings. The path bits come from `split_le(slot, ring_depth)`, and `slot = le_sum(hcanon_bits[0..ring_depth])`, i.e. `h mod 2^d`.
   - `Q` is linked to the previous `q_latest`, or to `q_genesis_at(ring_depth)` at the base case.
   - `Q'` is welded to header `ringRoot` and to `q_latest`.
   - The select order (`bit=1 ⇒ (sibling, node)`) matches the node's `level[2j], level[2j+1]`.
3. **Pop agreement.** `leaf_old = h2(matured_leaf, has2mat·mcb1)`.
   - The block AIR exposes the first matured segment's C as `matured_leaf` (0 if none) and the second as `mcb1`. At most two are allowed (`has2mat ∈ {0,1}` counts the later ones).
   - Those Cs are the same `o` cells inserted into S (`NNODE = matc1·ia·o`).
   - Induction over heights: the chained circuit ring equals the node's derived ring, since both are "slot k mod N holds block k's coinbase for k ∈ (h-N, h], else empty". So the popped leaf equals the node's `h2(m0, m1)`. That forces the matured list, count and order to equal the node's.
   - The node inserts `matured_out` (via effects → `BuildBlockOps`) in the same order at `bb.matured_slots`, and the exec root binds those slots (A).
4. **Empty-pop regime.**
   - For h < N the slot was never written after genesis. For h = N it is the genesis slot, which is empty. Natively the pop is empty for h ≤ N (the loop never reaches k = h-N < 0, or reaches genesis with an empty body). In-circuit `leaf_old` must be `h2(0,0)`, which forces zero matured segments.
   - For h > N both sides pop block h-N.
   - The first spendable height is h+N on both sides.

The children compose to C. Ring depth is a separate child (node `nRingDepth`, VK selection, fold `ring_depth`); I relied on `ConsensusInvariantsHold` (N == 1<<d) and did not re-verify it per network.

### D: Execution-root and bridge-op digest agreement

1. **Leaf layout.**
   - Natively, `op_word = [type, tx_index, idx&0xFFFF, idx>>16, (op4: a&0xFFFF, (a>>16)&0xFFFF), 0…]`, with idx forced to 0 for ops 3/5. Right = C for 0/1/2, and `h2(commitment, mint)` for 3/4/5, using `LockWord` / mint for locks, `(cid, cid)` for registrations, and `(coin, nf)` for releases.
   - In-circuit (step A1): `RELG` is zero unless `srel`, is constant within the segment, and is the 16-bit-checked gross with gross ≤ MAX_RELEASE_AMOUNT < 2^32. The release net is tied to gross − RELF.
   - The lock right is the sc0 perm of `[a_lo, a_hi, 0^10] ‖ LWIN`. `LockWord` is `[a&0xFFFF, (a>>16)&0xFFFF, 0…]`.
   - The register right is the sc0 perm of `(INO, INO)`, i.e. `h2(cid, cid)`.
2. **Indices.**
   - Natively, `tx_index` is 0 for matured, 1..n_tx for txs (locks and registrations take their tx's index), and n_tx for releases.
   - In-circuit, `TXIDX` starts at 0 and increments at `stxs` (the first delete after a non-delete). Every tx has at least one input, and consecutive txs are separated by an output, lock or register row. `stxs·anyrel = 0` means no tx can start after a release.
   - The exec root binds `TXIDX` in any case.
3. **Fold.** Seed `0^12`, one `h2(d, leaf)` per op in P5 order, with no padding leaves (inactive rows have `g_dacc = 0`) and the block's own coinbase excluded. The circuit's sc1 row is never the last row, so `DACC` at the last row is the final digest. The node's `execution_digest` skips op 4 at h ≤ AGG_LAG, which is dead code because Prescreen rejects such releases.
4. **bridgeOpDigest.**
   - Natively, `BridgeOpDigestFromBody` uses the same `AppendBodyOps` and `op_leaf`, folding lock, release and register ops. It is zero if there are none.
   - In-circuit, `BDACC` folds the same `leaf` cell on sc1 rows with `slock+srel+sreg`, starting from 0.
   - In the production lane (`Some(bridge)`, `fold_core.rs:307`, `gen_fold_vk.rs:86`), `bridge_sel = (digest ≠ 0)` gates the aggregate weld, and `bridgeRoot = c_bridge_root(reg, null, digest)` is welded to the header. The node checks `BridgeRoot(bd)` against the header at connect.

The children (leaf layout, fold, bridge-op digest) compose to D.

## Open risks and how to settle them (no toolchain here)
- **Hash-site equivalence (`emit_perm` output = `hash_two_n12`).** All four parents assume this for tree, ring, exec and salt hashing. Settle it by running `conformance/execution_kats.json`, `tree_corpus.txt` and the ring KATs through both `specie_core` and `exec_root_w24` / `BlockAir` `check_trace`. Also inject a fault by flipping `pend_out` lane selection in a copy and confirm that the full-block differential fails.
- **In-circuit and native coinbase commitment derivation.** Settle it with a differential test: a block with a 2-output coinbase where `amount1 = 0` and `amount0 = A_MAX`, plus a 2-output total of 2·A_MAX. Expect the node to accept and `check_trace` to pass.
- **kc range completeness at the extreme.** A block with 512 txs whose `SEC_LO` values are all near 65535 and 32 releases with `RELF_LO` near 65535 should prove. kc is about -545, well within ±2048. A `check_trace` harness on a synthetic trace settles it.
- **Empty-pop boundary.** Prove blocks at h = N-1, N, N+1 on regtest (N = 8) with 0/1/2 coinbase outputs at h = 1. Expect matured counts 0, 0, |cb(1)|, and both sides agree.
- **Exec-root fault injection.** Use `refold_op_digest_for_test` / `forge_skip_last_fold_for_test` (test-only) to confirm that a single dropped or reordered leaf breaks the weld.

## Issues filed
- None.

## Unanchored findings
- None.

## Out-of-scope / out-of-batch observations
- The classed fold's no-bridge lane (`build_cyclic_ivc_canonicity_classed(.., None)`, `canonicity.rs:915-918`) pins header `bridgeRoot` to 0 and never consumes `PI_BRIDGE_OP_DIGEST`. Block AIRs with lock, release or register rows would verify under it with the bridge ops unbound. Production pins only the `Some(bridge)` lane (`gen_fold_vk.rs:86`, `fold_core.rs:307`); `cyc_none` is built only in the `--bridge` measurement branch. Even under that lane, the node would reject at connect because `bridgeRoot = 0` cannot match `BridgeRoot(bd)`. Not filed. This holds only while the None lane is never pinned.
- Native `execution_digest`'s `height <= AGG_LAG` release skip and `BuildBlockOps`'s ramp drop are unreachable at connect, because `PrescreenBody` and SubmitBlock reject such releases first. Harmless redundancy.
- Known, recorded once: the checked-in fold verifying keys, `docs/spec/verifier-profile.json` and derived fixtures predate the recursion-profile raise (23/59/62). A rebake is pending. No further effort spent.

## Items to add to enumeration lists
- **To `security-properties.md`** (child of State-tree update agreement): `Op-kind state-effect routing agreement — op types 0/1/2/4 change S and 3/5 and the block's own coinbase do not, identically natively and in-circuit, and the executionRoot op_type is computed from the same flags that route the leaf update.`
- **To `failure-modes.md`**: `A fold lane or circuit variant (for example a no-bridge lane) that leaves a block public input (bridgeOpDigest) unconsumed is pinned or selected on some network, so bridge operations proved by the block AIR are bound to nothing.`
- **To `failure-modes.md`**: `An in-circuit fee formula omits a native max/min clamp (release_fee max(F_FEE, ·)) and agrees only because current constants keep the clamp inactive on the valid domain; a schedule change would make them diverge.`
- **To `code-locations.md`**: under `prover/fold/specie-fold/src/canonicity.rs`, add sub-items for the classed-lane ring inline update (851-887), the matured/coinbase leaf welds and the `bridge.is_none()` bridgeRoot zero pin (915-918). Under `node/src/chainstate/block_prescreen.hpp`, add `PrescreenBody` ReleaseHeight.
- **To `spec-statements.md`**: P8 (reorganization), from `specie-data-structures-spec.tex:371`. Its absence leaves the P1–P9 enumeration incomplete. It is out of scope here (state-consistency) but belongs to the cited range.

## Missing from targets
- None.

## Ambiguities / uncertainties
- "Coinbase accepted iff circuit accepts" (B) is read as verdict equality on the coinbase rules. The body `emission` wire-field check is a native parse rule under Body interpretation and was not argued here.
- The C argument relies on ring-depth equality across node, fold and VK. That child was not argued per network.
