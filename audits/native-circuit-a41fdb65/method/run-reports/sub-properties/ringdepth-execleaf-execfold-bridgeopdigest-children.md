# Sub-property Audit Run: ring depth / execution leaf / execution fold / bridge-op digest children

**Batch**: `security-properties.md#coinbase-ring-and-maturity-agreement/ring-depth-agreement` plus the three children of `#execution-root-and-bridge-op-digest-agreement`.

Batch coherence: B, C and D share one context: the native `block_transition.cpp` / `exec_root.hpp` against the block AIR's leaf, DACC and BDACC region and the fold welds. A (ring depth) needs a separate context: chainparams, VK designation, daemon argv, bundle envelope and the fold's ring gadget. It overlaps with the others only at the fold circuit. Splitting it out would have been cleaner. I argued it anyway because the context it needs is small.

## Items audited
- A (Ring-depth agreement): the argument closes for mainnet, testnet and regtest, as far as designation and the circuit go. The node's `nRingDepth` and `nCoinbaseMaturity` are tied by an always-on `assert(ConsensusInvariantsHold)` in every network constructor. Those values reach `FoldVkFor`, `MakeFoldVerifier`, the daemon argv, the daemon VK-digest handshake and the bundle envelope. The fold circuit's ring path length, slot bits and `Q_genesis` all take the same `ring_depth`. Caveat: I could not check statically which depth the checked-in VK bytes were baked at, and they are the known-stale rebake. No issue filed.
- B (Execution-leaf layout agreement): the argument closes. Per op type, the native `op_word` / `op_leaf` (`exec_root.hpp`) and the AIR's `leaf_in` (`block_tx24.rs:3776-3807`) build the same tags, the same tx_index (`TXIDX` against `txi`), the same slot limbs (zeroed for locks and registrations), the same release gross limbs and the same right Word. The bridge-block AIR's leaf (`bridge_block24.rs:1621-1633`) matches as well. No issue filed.
- C (Execution fold agreement): the argument closes apart from one gap that is already filed (`block-air-matured-insert-position-unconstrained-exec-root-off-p5`). Seed, fold direction, no-padding (`g_dacc` gated by `ISACT`) and coinbase exclusion agree. The leaf's slot and commitment cells are the same cells that drive the Merkle update. The AIR does not force the matured segments to come first; that is the known issue. No new issue filed.
- D (Bridge-op digest agreement): the argument closes. BDACC folds the same `leaf` cell on lock, release and register rows only. Natively, `BuildBridgeOps` shares `AppendBodyOps` (same txi and ramp gate). In the aggregate, `bridge_sel = NOT all_zero(PI_BRIDGE_OP_DIGEST)` is derived in-circuit (`gadgets.rs:175-201`). The node takes no separate branch: with no ops, `ApplyBlock` is a no-op and `bridgeRoot = bridge_root(reg, null, 0)`, which matches the circuit's identity branch. Both fold paths build the bridge-aggregate op stream in P5 order with the same tx_index values. No issue filed.

## Items deferred
- None.

## Items skipped
- None.

## Sub-leaves identified
- Inside A: `Depth-to-VK provenance`. The designated VK for a depth is the one actually baked at that depth. `gen_fold_vk` picks the output directory from `depth == 7`, and any other depth goes to `regtest/`. The JSON metadata records no ring depth. The argument closes only for the designation logic; the byte provenance is not checkable statically and the bytes are known stale.
- Inside A: `Single depth source per process`. The node never calls the depth-less `specie_fold_prover_new()` (FoldProver::new defaults to 7). The daemon gets the network and depth from the same chainparams. `specie_fold_prover_new_with_ring_depth` does not cross-check the network against the depth. The argument closes for production callers.
- Inside C: `Leaf cells are the update cells`. For ops 0/1/2/4, `RIGHTB` uses `oo(sc1)`, the cell that feeds `ONODE` (delete) or `NNODE` (insert). `IDXLO_W/IDXHI_W` equal the path-bit accumulators `IDXFLO/IDXFHI` at `smlast` whenever `SOPW`. For locks, the leaf's lock word comes from `INO[0..2]` at sc0, the same cells as the AOUT conservation bucket. The argument closes.
- Inside D: `Bridge aggregate leaf stream equals the block's bridge leaves`. Under `bridge_sel=1`, `agg_pis[24..36] = 0` and `agg_pis[60..72] = block digest`. The aggregate's leaf layout (`bridge_block24.rs:1621-1633`) and its stream order and tx_index (`fold_core.rs:404-470`, `prove.rs:1262-1370`) match the block AIR's. The argument closes.

## Context loaded
- Lists: `security-properties.md` (full); `failure-modes.md` 165-185 (ring and exec-root sections) plus 126; `spec-statements.md` `#def-wordfold`, `#placement-p5-order`, `#def-execroot-leaf`, `#def-execroot-fold`, `#register-exec-leaf`, `#bridgelock-exec-leaf`, `#release-exec-leaf`, `#def-bridgeroot`, `#chainagg-bridge-branch`, `#chainagg-bridge-sel-zero-preimage`, `#genesis-network-pins`, `#conformance-normative-scope`, `#foldprod-depths`; and the matching `code-locations.md` entries (grep for exec leaf, op digest and ring depth).
- Native: `node/consensus/exec_root.hpp` (all); `node/src/chainstate/block_transition.{hpp,cpp}` (all); `node/src/tx/transaction.cpp` (`LockWord`, `ReadTxFrom`, `derived_mint_commitment`); `node/consensus/ledger.hpp` (`validate_inner` MalformedNoInputs, `validate` MalformedNoOutputs, register `outputs.size()!=1`); `block_prescreen.hpp` (ReleaseHeight); `bridge_release_gate.hpp` (`CheckRelease` gross bounds); `bridge_state.cpp:576-606` (`ApplyBlock`); `node_context.cpp` (`DeriveV9Transition`, `DeriveCheckedEffects` 3855-3866, `RingDepth`, ring-witness depth 3500-3510); `chainparams.cpp` (invariants, per-network depth, genesis ringRoot); `consensus/ring.hpp`; `fold_vk.hpp`; `witness_bundle.hpp`; `init.cpp` depth plumbing (grep).
- Circuit: `prover/validity/src/air/block_tx24.rs` 3294-3535 (flags, TXIDX, index bits, Merkle), 3536-3560 (buckets), 3775-3843 (leaf, DACC, BDACC, lock binding), 4040-4090 (ramp, bridge position), 4425-4495 (RELG); `bridge_block24.rs` 520-690, 1595-1640; `prover/fold/specie-fold/src/canonicity.rs` 790-920, 1100-1160; `gadgets.rs` 144-230, 591-599; `fold_core.rs` 370-470; `prove.rs` 1240-1380 and the `RING_SLOTS` uses (all `#[cfg(test)]`); `pipeline.rs` 1160-1215; `abi.rs` 288-325; `ring_w24.rs` constants; `fold_cache.rs` depth pins; `bin/gen_fold_vk.rs` 17-21; `conformance/{mainnet,regtest}/fold_vk.json`.
- Earlier run logs `state-coinbase-ring-execroot-parents.md` and `ring-slot-leaf-matured-boundary-children.md`, and the issue `block-air-matured-insert-position-unconstrained-exec-root-off-p5.md`, read as research only.

## Argument summary

### A: Ring-depth agreement
Claim: on each network the node can run, these all use the same `d`: the ring slot count `N` the node uses for maturity and ring roots, the `ring_depth` the node uses to pick the fold VK and to parameterize and check the daemon, the bundle's `ring_depth` byte and sibling count, and the circuit's ring path length, slot bits and `Q_genesis`.

1. **The node has one depth per network, fixed at startup.**
   - `chainparams.hpp:57-59` defaults to `nCoinbaseMaturity=128`, `nRingDepth=7`. Regtest sets 8 and 3 (`chainparams.cpp:214-215`). Nothing else assigns either field outside chainparams (grep of `node/src`), so there is no CLI or config override.
   - Every constructor asserts `ConsensusInvariantsHold`, which requires `nCoinbaseMaturity == 1<<nRingDepth` (`chainparams.cpp:111-127`, asserts at constructor lines 29, 61 and regtest). TARGET.md says assertions stay on in Release (`-UNDEBUG`).
2. **Ring transitions use `N`, and the depth is derived from `N`.** `ComputeRingTransition` uses `CoinbaseMaturityRing(N)` (`node_context.cpp:3203-3204`). The ring-witness path computes `depth = log2(N)` and builds `specie_core::CoinbaseRing(depth)` (`:3504-3510`). By step 1, `log2(N) = nRingDepth`. Genesis `ringRoot = RingGenesisRoot(1<<ring_depth)`, and the regtest constructor passes 3. The mainnet and testnet genesis hashes are pinned, so a wrong genesis depth would fail the hash assert.
3. **VK designation.**
   - `FoldVkFor(rv, d)` returns `FOLD_VK` for d=7 and `FOLD_VK_REGTEST` for d=3, and nothing for any other depth (`fold_vk.hpp:56-58`).
   - `MakeFoldVerifier(RingDepth())` (`init.cpp:504`) and the aggregate-verify path (`node_context.cpp:5262`) both pass `nRingDepth`.
   - Testnet (d=7) shares the mainnet VK. That is consistent with `#conformance-normative-scope`, which lists only mainnet and regtest keys.
4. **Daemon.** `MakeProverDaemonClient(SigningNetworkId, fri, RingDepth())` (`init.cpp:466`) passes the depth in argv. The daemon bakes `specie_fold_prover_new_with_ring_depth(net, fri, d)`. Its VK digest is then checked against `FoldVkFor(RULES_VERSION, d)` at spawn and on every verify reconnect (code-locations `CheckVerifyVk` / `PreflightVkDigest`). A daemon at the wrong depth therefore fails the handshake. The node never calls the depth-less `specie_fold_prover_new` (no callers in `node/src`).
5. **Bundle.** The emitter takes `ring_depth` from the ring slot's sibling count, which is built at `log2(N)`. `DecodeWitnessBundle` requires the depth byte to equal `m_client->RingDepth()` (`node_fold_client.hpp:61`). Rust `decode_envelope` requires it to equal the prover's depth. The maximum is 7 on both sides (`kRingDepthMax`, `RING_DEPTH_MAX`), which covers both 3 and 7.
6. **Circuit.**
   - In the classed lane, the ring update is inline: `split_le(slot, ring_depth)` and `RW*ring_depth` siblings (`canonicity.rs:851-871`).
   - The slot equals `le_sum(hcanon_bits[0..ring_depth])`, i.e. `h mod 2^d` (`:1107-1111`). Natively it is `h mod N`.
   - `Q_initial` is pinned to `q_genesis_at(ring_depth)` (`:978`).
   - The ring24 AIR wrap at its default depth 7 (`pipeline.rs:1176-1194`) is built only as a bake sample (`fold_core.rs:268-270`, `_ring_common` unused in `canonicity.rs:680`). The production constraint system never verifies it, so it cannot impose depth 7 on regtest.
   - `RING_SLOTS` (128) appears in `prove.rs` only inside `#[cfg(test)]` modules.
   - The VK is built from a circuit that takes `ring_depth` as input (`derive_fold_fixed_point_classed`), so the VK binds the depth.

**Gap (not filed: tooling fragility, no adversary path).** `gen_fold_vk.rs:17-21` picks the output directory with `is_mainnet = (depth == 7)`. Any other depth overwrites `regtest/fold_vk.*`. The VK JSON records no ring depth (`conformance/*/fold_vk.json`), and no code checks that a designated VK was baked at the depth it is selected for. Today the directory mapping is the only provenance. The checked-in bytes are also the known-stale rebake (recorded once; no further effort).

To confirm: bake with `RING_DEPTH=3` and `RING_DEPTH=7` and compare the sha256 to `FOLD_VK_REGTEST_SHA256` / `FOLD_VK_SHA256` after the pending rebake. Fault injection: set regtest `nRingDepth=4`, `nCoinbaseMaturity=16`. Expect `FoldVkFor` to return empty (`VK_UNAVAILABLE`) and the daemon bake to have no pin. Also run a KAT of `q_genesis_at(3)` (Rust) against `RingGenesisRoot(8)` (C++).

### B: Execution-leaf layout agreement
Claim: for every op the node folds, the in-circuit leaf preimage `[A_i ‖ W_i]` equals the native one, cell for cell.

1. **op_type.**
   - In-circuit `op_type = sins + scb + scb2 + 2·smat + 3·slock + 3·srel + 5·sreg` (`block_tx24.rs:3776-3780`).
   - The kind flags are boolean and one-hot: `sdel+sins+slock+sreg+smat = ia` (`:3354`).
   - `srel ⇒ sins` (`:3357`), so a release gets 1+3 = 4.
   - `scb` and `scb2` imply `sins` and exclude every other kind (`:3379-3382`, `:3342`). Coinbase rows get 2, but they are excluded from the fold (C).
   - Delete gets 0, output 1, matured 2, lock 3, register 5. This matches `OP_*` (`consensus_constants.h:58-65`, `exec_root.hpp:26-29`) and `#def-execroot-leaf`.
2. **tx_index.**
   - In-circuit: `TXIDX` is 0 on the first row and steps by `next[STXSW]` at segment boundaries (`:3387-3389`). `stxs = sdel·(1-prevdel)` (`:3406`).
   - A new transaction's first delete must follow an output or a lock/register segment (`:3409`). No transaction may start after a release (`:3413`).
   - Natively, `txi` is pre-incremented per transaction (`block_transition.cpp:46-48`). Locks and registrations reuse their transaction's `txi`. Releases use the final `txi = n_tx`, and matured inserts use 0 (`:99`).
   - The two counts agree only if every node-valid transaction has at least one delete and at least one output or bridge row. That holds: `validate_inner` rejects zero inputs (`ledger.hpp:342`), v1 rejects zero outputs (`:414`), and v2/v3 require exactly one output (`transaction.cpp:265,280`, `ledger.hpp:467`).
   - With no transactions, releases get `TXIDX = 0 = n_tx` on both sides.
3. **Slot limbs.**
   - In-circuit, `IDXLO_W/IDXHI_W` are constant per segment and equal the path-bit sums at `smlast` when `SOPW = ia·(1-scb-scb2-slock-sreg)` (`:3447-3468`). They are forced to zero for coinbase, lock and register rows and for inactive rows.
   - Natively, `op_word` zeroes `idx` for ops 3 and 5 and otherwise uses `idx&0xFFFF`, `idx>>16` (`exec_root.hpp:52-54`). Slots are `< 2^30` (parser checks, e.g. `transaction.cpp` `in.index >= LEDGER_CAPACITY`), so the high limb is below 2^14 on both sides.
4. **Release amount limbs.**
   - In-circuit, `RELG_LO/HI` are zero unless `srel` and constant within the segment. At sc0 each is a 16-bit recomposition and their total is `≤ MAX_RELEASE_AMOUNT` (`:4472-4493`). The same cells feed the release-fee and net constraints (`:4438-4451`).
   - Natively, `a[4] = gross&0xFFFF`, `a[5] = (gross>>16)&0xFFFF`, with `gross ≤ MAX_RELEASE_AMOUNT ≤ A_MAX < 2^32` (`bridge_release_gate.hpp:64-71`). No bits are dropped.
   - The gross used is the wire gross, not the net, on both sides.
5. **Right Word.**
   - Ops 0/1/2: `RIGHTB = oo(sc1)`, the commitment cell that feeds the tree update (C), against native `C`.
   - Lock: `RIGHTB = ONODE(sc1) = oo(sc0) = perm([a_lo, a_hi, 0^10] ‖ LWIN)`. `INO[2..12]` is forced to zero for non-register rows (`:3481-3483`), and `LWIN = INO[N2..]` (`:3839`). Native: `h2(LockWord(a), mint)`, with `LockWord = [a&0xFFFF, (a>>16)&0xFFFF, 0…]` (`transaction.cpp:139-144`).
   - Register: `INO[i] = INO[N2+i]` (`:3485-3487`), giving `h2(cid, cid)`. Native: `(cid, cid)` (`block_transition.cpp:72-73`).
   - Release: `relpair = perm(oo(sc1) ‖ NF)` against native `h2(eff.coin, nf)`.
   - Where an in-circuit value is a witness (LWIN, cid, NF), the node's recomputation of executionRoot at connect and admission pins it to the native value, under Poseidon2 collision resistance.
6. **Bridge-block AIR.** The leaf is `[tag(3/4/5), TXI, SLOT_LO, SLOT_HI, s_rel·AMT_LO, s_rel·AMT_HI, 0^6] ‖ pair` (`bridge_block24.rs:1621-1633`). The lock pair is `h2(amount_word_12(a), mint)`, the register pair `h2(cid, cid)`, and the release pair `h2(coin, nf)` (trace builder 547-601, 668-677). This is the same layout.

Hash-site equivalence (`emit_perm` output = `hash_two_n12`) is assumed, as in the parent run. Test: run `conformance/execution_kats.json` through both `exec_root.hpp` and `BlockAir::check_trace`. Add vectors for a lock at tx 3, a register, a release at slot ≥ 2^16 with gross ≥ 2^16, and a block with no transactions but with releases.

### C: Execution fold agreement
1. **Seed and fold.** In-circuit, `DACC` is zero on the first row (`:3814`), with `next = perm(DACC ‖ leaf)` when `g_dacc` (`:3808-3815`). Natively, `d = W12{}` and `d = h2(d, leaf)` (`exec_root.hpp:80-87`). This matches `#def-wordfold` and `#def-execroot-fold`.
2. **No padding, one leaf per op.**
   - `g_dacc = (sc1 - scbc1 - scb2c1)·ia`: one fold per active segment, at its sc1 row, with the block's own coinbase segments excluded.
   - `ISACT` is boolean, constant within a segment and monotone non-increasing (`:3348-3352`), so padding is a suffix and is never folded.
   - The sc1 row is never the last row, so the last-row PI equality (`:3817`) captures the final digest.
   - Natively there is no padding.
3. **Order.**
   - Transactions are contiguous and in trace order. Within a transaction, outputs must follow deletes (`:3375`). A lock or register must come directly after its transaction's end (`:4071-4087`). Releases trail (`:3413` plus the OUT-after-DEL rule).
   - Matured segments are not forced first. This is filed: `block-air-matured-insert-position-unconstrained-exec-root-off-p5` (Low). It is the one gap, and it is not re-filed.
   - Permuting releases, or inputs within a transaction, corresponds to a different body. The node rechecks executionRoot against its own body, so that is not a disagreement.
4. **Same witnessed ops drive R→R′ and the root.**
   - The leaf's commitment for ops 0/1/2/4 is `oo(sc1)`. The same cell is copied into the delete path (`next[ONODE]·sc1 = sdcm1·ia·oo`) and the insert path (`next[NNODE]·sc1 = (sicm1+matc1-scbc1-scb2c1)·ia·oo`) (`:3503-3505`). `srel ⇒ sins`, so a release inserts.
   - The leaf's slot limbs are the path-bit accumulators (B3). The `BIT` cells drive the old-root path, the new-root path and the parent-root (RP) path (`:3492-3498`, `:3524-3529`).
   - Lock and register rows do not touch S (`sdcm1 = sicm1 = 0`).
   - Natively, `DeriveV9Transition` derives the effects, the placed block and `ComputeExecutionRoot` from one `ops` vector (`node_context.cpp:3302-3313`).
   - For the bridge state, the bridge-aggregate's leaves are welded to the block digest (D), so its registry and nullifier transitions run over the same bridge ops.
5. **Ramp.** Native `execution_digest` skips op 4 at `h ≤ AGG_LAG`, and `AppendBodyOps` drops such releases. `PrescreenBody` rejects bodies with them (`block_prescreen.hpp:40`). Fold `fold_core.rs:372` rejects them too, and the AIR makes release rows unsatisfiable there (`:4040-4050`). The verdicts agree.

To confirm: use `forge_skip_last_fold_for_test` / `refold_op_digest_for_test` (test seams) to show that a dropped leaf breaks the weld. A `check_trace` run with `ISACT=1` on a padding segment should fail.

### D: Bridge-op digest agreement
1. **Subset and order.**
   - In-circuit, `g_bdacc = sc1·(slock+srel+sreg)` folds the same `leaf` cell, starting from zero (`:3819-3827`). Coinbase rows cannot carry bridge flags (`:3380`).
   - Natively, `BuildBridgeOps` is `AppendBodyOps(…, include_coin_ops=false)`: the same transaction loop, `txi` and ramp gate. `ComputeBridgeOpDigest` keeps ops 3/4/5, zeroes `index` for 3/5 (as `op_word` already does) and folds `op_leaf` (`block_transition.cpp:233-269`).
   - This matches `#def-bridgeroot`.
2. **Zero iff none.** With no bridge rows, BDACC stays at 0 and the native fold returns `W12{}`. With one or more ops, the digest is a Poseidon2 output, and zero only through a zero preimage (spec `#chainagg-bridge-sel-zero-preimage`).
3. **Branch selection.**
   - `bridge_sel = NOT c_all_zero12(block_digest)`, where `block_digest` is the class-selected block AIR `PI_BRIDGE_OP_DIGEST` (`canonicity.rs:823-831`, `gadgets.rs:175-176`). The prover does not choose it.
   - When `sel=0`, the registry and nullifier roots carry over unchanged.
   - When `sel=1`, the aggregate's entering roots equal the carried roots, its `bd_in = 0` and its `bd_out = block digest` (`gadgets.rs:183-201`).
   - `bridgeRoot = c_bridge_root(reg, null, digest)` is welded to the header (`canonicity.rs:1143`).
   - The node does not branch. `ApplyBlock` touches the registry or nullifiers only for register, lock and release (`bridge_state.cpp:585-606`; the burned-fee callback feeds only the registration check). With no ops, the state is unchanged and `BridgeRoot(0)` equals the circuit's identity branch.
4. **Completeness of the `sel=1` branch.** Both fold builders (stateless `fold_core.rs:404-470`, stateful `prove.rs:1262-1370`) push lock and register ops at `txi = i+1` in transaction order, then releases at `n_tx` in release-section order. Combined with B6, the aggregate's digest equals BDACC for every node-valid bridge block.

To confirm: three blocks. (i) Only releases with `n_tx = 0`: expect tx_index 0 on all three sides. (ii) Register then lock in the same block: expect a nonzero digest and matching roots. (iii) No bridge ops: the identity branch with no aggregate. Compare the native `BridgeRoot` with the fold's `bridge_root_12`.

## Issues filed
- None.

## Unanchored findings
- None.

## Out-of-batch findings
- The Lean `RingWelds` and the ring lemmas hard-code depth 7 / 128 slots (code-locations entry for the formal ring welds). The regtest depth 3 is outside the model. This belongs to `#mirror-and-reference-faithfulness/lean-model-and-premise-inventory/completeness-premises-cover-the-nodes-domain`, which a sibling dispatch should own. Not filed.
- `specie_fold_prover_new(network_id, fri)` (`abi.rs:290`) builds at depth 7 for any network, including regtest. `specie_fold_prover_new_with_ring_depth` does not cross-check the network against the depth. Production callers always pass the chainparams pair, so this is not reachable today. Fragility only.
- `bridge_op_fold24.rs` (a standalone single-op fold AIR used by tests and the testkit) omits the op-4 gross limbs that the block AIR and the bridge-block AIR include (per code-locations). It is not on the production path. Not filed.
- Known, recorded once: the checked-in fold VKs, `verifier-profile.json` and fixtures predate the recursion-profile raise (23/59/62). No further effort spent.

## Items to add to enumeration lists
- **To `failure-modes.md`**: `A designated verifying key's baked ring depth is inferred from its output location rather than recorded and checked, so a re-bake at an unintended depth silently replaces another network's key.`
- **To `failure-modes.md`**: `The in-circuit tx_index counter advances only at a delete run that follows an output or bridge row, so a node-valid transaction shape with zero inputs or zero outputs (if ever admitted) shifts every later tx_index.` (Holds today because v1 needs ≥1 input and ≥1 output and v2/v3 need exactly one output.)
- **To `code-locations.md`**: under `prover/fold/specie-fold/src/bin/gen_fold_vk.rs`: lines 17-21, the `is_mainnet = depth == RING_DEPTH` output-directory choice. Under `prover/fold/specie-fold/src/fold_core.rs`: lines 370-470, the stateless bridge-op stream (tx_index, order, ramp reject). Under `node/src/chainstate/bridge_state.cpp`: `ApplyBlock` 576-606. Under `prover/validity/src/air/bridge_block24.rs`: the `op_w` leaf pin at 1621-1633.
- **To `security-properties.md`** (child of Ring-depth agreement, optional): `Depth-to-VK provenance — each designated fold VK is checked to have been baked at the ring depth it is selected for.`
- **To `spec-statements.md`**: none needed.

## Missing from targets
- None. (The VK bytes' baked depth cannot be checked without running `gen_fold_vk`, which is a toolchain limit, not missing material.)

## Ambiguities / uncertainties
- For A, I read "verifying key uses the same depth" as "the designation and circuit logic select and build the key at the node's depth". I did not verify the binary VK content, which is the known-stale rebake.
- For B, C and D, hash-site equivalence between the AIR `emit_perm` / compact binding and the native `hash_two_n12` is assumed, as in the parent run. The KAT runs above would settle it.
