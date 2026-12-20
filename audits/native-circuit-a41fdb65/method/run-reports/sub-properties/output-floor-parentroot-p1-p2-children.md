# Sub-property Audit Run: output floor / parent-root independence / P1 / P2

**Batch**: `security-properties.md#output-floor-and-amount-range-agreement`, `#parent-root-independence-agreement`, `#slot-range-agreement-p1`, `#input-slot-agreement-p2` (depth-1 children of Transaction validity agreement and State-tree update agreement)

**Items audited**:
- A (Output floor and amount-range agreement): the argument closes. The AIR FLOOR gate `g_floor = SFLRW + OCM0·SLKTX + sc0·SRELW` (`block_tx24.rs:3698-3710`) hits exactly the outputs the node floors (`ledger.hpp:validate_inner`, at least 2 outputs or v2). Coinbase and matured coins are exempt on both sides. The A_max bound comes from 16-bit `ARLO`/`ARHI` limbs with zeroed upper lanes, matching the decoders' `amount <= A_MAX`. A nonempty commitment holds on both sides because it is a Poseidon2 output.
- B (Parent-root independence agreement): the argument closes. Circuit membership and emptiness are checked against PI `r_old` (`rprev` fold, `block_tx24.rs:3524-3534`), which the fold binds to the parent's root. The node's value gate reads the parent-state oracle (`block_commit.cpp:126`, with `OnConnect` asserting live root == parent `stateRoot`), and its placement gate is slot-keyed and equivalent to S_prev checks. Both sides use one base fee per block (header `baseFee` / `PI_FEE`). Every intra-block chained spend is rejected on both sides.
- C (Slot range agreement (P1)): the argument closes. There are 30 boolean `BIT` levels on `SM` rows. `IDXLO`/`IDXHI` recompose them with preprocessed `PLO`/`PHI` (16+14 bits), so slot < 2^30 = CAPACITY. On `SOPW` segments the slot word `IDXLO_W`/`IDXHI_W` must equal the recomposition and enters the execution leaf at lanes 2/3 (`block_tx24.rs:3447-3469, 3797-3803`). The node checks `< LEDGER_CAPACITY = 2^30` at decode and apply (P7 via the executionRoot weld).
- D (Input-slot agreement (P2)): the argument closes. In-circuit, a delete needs leaf C in both the running path (`o == CR`) and the parent path (`rpo == r_old`). An insert needs EMPTY in both. Together these forbid a second consumption of any slot and any spend of a slot created in the same block (output, matured or release). The node does the same with slot-keyed `consumed`/`created` sets (`indexed_engine_inc.hpp:spend_at_placed/create_at_placed`, `indexed_ledger.hpp:placed_detail`, `ledger.hpp:validate_block/validate_inner`).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `FLOOR set equivalence — in-circuit output adjacency (PREVOUT/HASNEXT) holds iff the tx has >= 2 outputs, because outputs of one tx are contiguous and every tx starts with a delete` — closes (relies on the node rejecting zero-input txs and on the executionRoot binding op order and tx_index).
- Inside A: `v2 change floor — SLKTX is forced to 1 exactly for txs whose end is followed by a BridgeLock segment, and a lock op is forced by executionRoot op 3` — closes.
- Inside A: `Amount range — every non-register segment's amount word is two 16-bit limbs plus ten zero lanes` — closes.
- Inside A: `Nonempty commitment — inserted leaves are Poseidon2 outputs on both sides` — closes under the hash assumption. The node's explicit `CommitmentIsEmpty` checks cannot be reached in practice.
- Inside C: `Path bits shared by running fold, parent fold and slot word` — one `BIT` column drives `INO`/`INN` (running), `RPIN` (parent) and `IDXLO`/`IDXHI`. Closes.
- Inside D: `Consumption at most once across op kinds (tx deletes vs matured, output and release inserts)` — closes on both sides.

**Context loaded**:
- security-properties.md in full. TARGET.md.
- failure-modes.md lines 138-165 (output floor / parent-root / placement) and 340-350 (bit decomposition).
- spec-statements: #def-amounts, #def-state-tree, #def-depth-path, #leaf-nonempty-commitment, #def-ops-mem-nonmem, #placement-intro, P1-P7, #rule-validtx-preamble/-1-2/-3/-5, #rule-indep, #reasons-reserved-coinbase, #blockproof-amount-sums-no-wrap, #blockproof-path-index-slot, #genconsts-values-tx-fee/-structure.
- Code:
  - Node: `node/consensus/ledger.hpp` (validate_inner/validate/validate_bridge_lock/validate_bridge_register/validate_block/validate_placement), `node/consensus/indexed_engine_inc.hpp:263-337`, `node/consensus/indexed_ledger.hpp:500-575`, `node/consensus/indexed_tree.hpp` (LEDGER_DEPTH), `node/consensus/exec_root.hpp`, `node/src/ledger/ledger_abi.cpp:54-140`, `node/src/chainstate/block_commit.cpp:40-260`, `node/src/chainstate/block_transition.cpp`, `node/src/chainstate/coin_state_commit_sink_graft.cpp:257-345`, `node/src/node/node_context.cpp:3270-3315`.
  - Circuit: `prover/validity/src/air/block_tx24.rs` (column map; preprocessed 3237-3277; eval 3294-3560, 3587-3710, 3775-3820, 4053-4090; builder 1934-2115, 2276-2350; check_placement / s_witness_streams / reconstruct_live_sibs 1357-1523; floor_outputs 1751-1770), `block_tx24/compact.rs` (not used in the fold), `prover/validity/src/tx_wire.rs` bounds, `prover/validity/src/indexed_tree_w24.rs` (DEPTH/CAPACITY), `prover/fold/specie-fold/src/{fold_core.rs,prove.rs,bundle.rs}` (BlockAir construction: depth 30, economics true, single trace per block, r_old from prev aggregate).
- Prior run `state-coinbase-ring-execroot-parents.md` (parent composition) and `header-roots-native-only-occupancy-children.md` (executionRoot weld `canonicity.rs:914`), read as research.

## Argument summary

### A — Output floor and amount-range agreement

Claim (strongest reading): for every output-like value in a block (tx outputs of v1/v2/v3, coinbase outputs, matured inserts, release coins), the node and the composed block proof apply the same FLOOR obligation, the same `0 <= a <= A_MAX` range (rejecting rather than truncating), and the same `C != EMPTY` rule. Adversary: a block producer choosing amounts, output counts and versions, and a prover choosing witness cells.

1. **Node FLOOR set.** `validate_inner` floors all outputs when `outputs.size() >= 2 || !floor_exempt_single_output`.
   - v1 uses the default `true`, so only multi-output v1 txs are floored.
   - v2 passes `false` (`validate_bridge_lock`), so the single change output is floored.
   - v3 uses the default, so its single output is exempt.
   - Coinbase is never floored (`validate_block` checks only salt and non-zero commitment), matching #reasons-reserved-coinbase.
   - Release net is floored in `CheckRelease` / `release_net`.
   - This matches #rule-validtx-3-outputs-floor exactly.
2. **Circuit FLOOR set.** `g_floor = SFLRW + OCM0·SLKTX + sc0·SRELW`.
   - `OCM0 = sc0·OUT` and `OUT = INS·(1-SCB-SCB2-SRELW)`, so OUT is exactly tx outputs. Matured coins have `MAT=1, INS=0`; coinbase is excluded.
   - `SFLRW = OCM0·(PREVOUT ∨ HASNEXT)`. `PREVOUT` is the previous segment's OUT and `HASNEXT` the next segment's OUT. Both are constant per segment, PREVOUT starts at 0 on the first row, and HASNEXT is 0 on the last segment.
   - Adjacency is equivalent to multi-output. A tx's ops are `del+, out+, [lock|reg]`. `STXS = DEL·(1-PREVDEL)` opens a tx only at a delete, and the node rejects zero-input txs (`MalformedNoInputs`), so outputs of different txs are always separated by a delete. Op order and tx_index are bound by the executionRoot weld.
   - v2 change: `SLKTX` is boolean and constant across a tx's deletes and outputs (`smlast·intra_tx·(next.SLKTX-SLKTX)`). It is forced to 1 iff the tx end is followed by a lock segment (`STXEW·SLKTX·(1-next.SLOCKW)` and `STXEW·next.SLOCKW·(1-SLKTX)`). `SLKTX·SRGTX = 0`, so a register tx's output is exempt. The lock op is forced by executionRoot op_type 3.
   - The borrow gadget `INO - FLOOR_lo - d_lo + cb1·2^16 = 0`, `INO+1 - FLOOR_hi - cb1 - d_hi + cb2·2^16 = 0`, `g_floor·cb2 = 0`, with boolean 16-bit `recon` (`block_tx24.rs:3587-3594`), proves amount >= FLOOR exactly.
3. **Range.** `g_amt = sc0·(1-SREGW)` reconstructs both amount limbs from boolean 16-bit `ARLO`/`ARHI`, and lanes 2..12 of the row-0 amount word are zero (`sc0·(1-sreg)·INO[kk] = 0`). So every coinbase, input, output, matured, release and lock amount lies in [0, 2^32-1] = [0, A_MAX]. Natively, `ReadTxFrom`/`DeserializeBlockBody` and Rust `tx_wire` reject `amount > A_MAX` at decode (no truncation), and `validate_block` re-checks. The amount used in the commitment (PO perm input) is the cell used in AIN/AOUT/OSUM, so no second copy floats.
4. **Nonempty commitment.**
   - Node: `create_at_placed`/`create_at` reject `c == 0` for matured, outputs and releases; `validate_inner` and `validate_block` reject it for outputs and coinbase.
   - Circuit: there is no explicit constraint, but every inserted leaf is `H(H(amount_word, owner), salt)` (the release leaf is the commitment of net, dest and salt).
   - A zero output would need a Poseidon2 preimage of 0, which the adversary cannot find. Both sides therefore agree, and the native check cannot be reached.
5. **Completeness.**
   - The builder sets the floor borrow witness for every active output and release. `prev_out_c` is assigned to the current segment's OutputInsert flag at `block_tx24.rs:1993` before it is read at 2006.
   - A node-valid v2 change >= FLOOR therefore proves, and a sub-floor single v1 output (gate off) is unconstrained.
   - The test `consensus_parity_floor.rs:a_lock_below_minimum_rejected` proves a lock tx with change 50 000.

Failure-mode cross-check: "FLOOR applied to a different output set" (adjacency vs count, v2 change, v3) does not occur. "Coinbase or released outputs floor-checked on one side only" does not occur. "Amount range rejected on one side and truncated on the other" does not occur. "Nonempty rule for some insert kinds only" does not occur under the hash assumption.

### B — Parent-root independence agreement

Claim: every tx's membership and fee checks use R_prev (the parent `stateRoot`) and the header base fee b. A spend of a slot whose coin was created earlier in the same block (output, matured insert, release) is rejected by both sides. Spends of distinct parent slots holding equal commitments are accepted by both.

1. **Node.**
   - `CoinStateCommitSink::OnConnect` halts unless the live coin-state root equals `pprev->stateRoot` (lines 272-295).
   - `BlockCommit::Connect` runs the value gate with `LedgerIsLive` over that parent state, so membership is by value in S_prev (`ledger_abi.cpp:ValidateAssembled` seeds the scratch set only from parent-live commitments). It uses one `FeeCtx{index.baseFee, height}` for all txs.
   - It then runs `ApplyPlaced` → `apply_block_placed`.
     - `spend_at_placed` rejects `consumed(i)`, rejects `created(i)` and requires `i ∈ set_load(c)` in S_run. Given the two set checks, S_run[i] = S_prev[i], so this equals S_prev[i] = C.
     - `create_at_placed` rejects `consumed(i)` and a present key, so S_prev[i] = S_run[i] = EMPTY.
   - Releases are appended as a trailing pseudo-tx of creates (`BuildPlacedBlock`); matured coins are applied first.
   - The value gate also rejects `ChainedSpendNotAllowed`/`DoubleSpendInBatch`/`InputReusedInBlock`, all keyed by slot.
2. **Circuit.**
   - One block-AIR trace per block (`fold_core.rs:816-836`, `prove.rs:1134`). PI `r_old` is the entering root from `prev_agg`, equated by step linkage and the header weld to the parent's `stateRoot`.
   - Every DEL/INS/MAT segment must fold `rprev_leaf` (C for deletes, EMPTY otherwise) along `RPSIB` with the segment's `BIT`s to `r_old` (`smlast·(sdel+sins+smat)·(rpo-r_old)`).
   - Fee and conservation columns read only witness amounts and the single `PI_FEE` base fee, which is welded to header `baseFee` (prior run).
3. **Chained spend.**
   - A coin inserted at slot j in this block needs S_prev[j] = EMPTY. Spending it at j needs S_prev[j] = C ≠ EMPTY, which is a contradiction.
   - Natively this case hits `created(j)`.
   - A twin at a different parent slot k with S_prev[k] = C is accepted by both (P6).
4. The running-path requirement in-circuit (`o == CR`, S_run[i] = C) is no stricter than the node. S_run[i] ≠ S_prev[i] only if slot i was touched earlier in the block, which the node rejects for a spend anyway.

Failure-mode cross-check: "coin created earlier in the block spendable on one side" does not occur. "Spend by value on one side and by slot on the other": the node's value gate is by value, but its placement gate is by slot, and both run at connect, so the conjunction equals the circuit's by-slot parent membership.

### C — Slot range agreement (P1) and path bits = recorded slot (P7)

1. **Range.**
   - Native: `ReadTxFrom` (inputs and outputs), the matured-slot section and `ReadBridgeInSections` reject `index >= LEDGER_CAPACITY = 2^30`. `spend_at_placed`/`create_at_placed` re-check.
   - Rust `tx_wire` uses `indexed_tree_w24::CAPACITY = 2^30`.
   - The AIR has `depth = STATE_DEPTH = 30` in the production `BlockAir`, with h = 32 rows per segment (rows 2..31 are Merkle levels).
2. **Recomposition.**
   - `BIT` is boolean on `SM` rows.
   - `IDXLO`/`IDXHI` are 0 at `SC0` and held through `SC1`. They accumulate `BIT·PLO`/`BIT·PHI` on `FMID` rows (2..30), and the final `IDXFLO`/`IDXFHI` adds row 31.
   - `PLO`/`PHI` are preprocessed powers 2^l (l < 16) and 2^(l-16) (l >= 16), so slot = Σ bit_l·2^l < 2^30, with lo < 2^16 and hi < 2^14. Every sum is far below p, so there is no field alias.
3. **Binding.**
   - On `SOPW = ISACT·(1-SCB-SCB2-SLOCKW-SREGW)` segments (delete, output, matured, release), `IDXLO_W/IDXHI_W` must equal the recomposed index and stay constant through the segment.
   - Lock, register and coinbase segments and inactive rows have slot word 0 and an EMPTY→EMPTY update, which is neutral.
   - The exec leaf folds `[op_type, TXIDX, IDXLO_W, IDXHI_W, ...]` at `SC1` rows. The native `op_word` writes `idx & 0xFFFF`, `idx >> 16` (and 0 for lock and register).
   - DACC is welded to header `executionRoot` (`canonicity.rs:914`), which the node recomputes from body slots (`DeriveV9Transition` → `ComputeExecutionRoot`).
   - The same `BIT` drives the running fold, the parent fold and the index, so the slot that is deleted or inserted is the recorded slot.

Failure-mode cross-check: "CAPACITY vs 2^30 by path bits vs unbounded witness index" does not occur (all 2^30). "Index aliasing above key width" does not occur (30 bits < 31). "Bit decomposition at field width" does not apply (30 bits, limbs < 2^16).

### D — Input-slot agreement (P2)

1. **S_prev[i] = C_in.**
   - Circuit: `RPNODE` at row 2 equals `sdcm1·ia·o`, the commitment the segment computes from its amount, owner and salt, folded to `r_old`.
   - Node: `spend_at_placed` membership plus the `created` check; `placed_detail::spend_at` uses `tree.get(i) == c`.
2. **At most once, by slot.**
   - Circuit: a second delete of slot i needs S_run[i] = C, but after the first delete S_run[i] = EMPTY. Refilling i needs an insert with S_prev[i] = EMPTY, which contradicts S_prev[i] = C.
   - This covers deletes across different txs in one trace, and matured or release inserts at a consumed slot. Lock and register segments do not touch S.
   - Node: `consumed(i)` → `InputSlotConsumed`; `create` at a consumed slot → `OutputSlotOccupied`; the value gate's `InputReusedInBlock` is by slot.
3. **Distinct slots, equal C.** Both sides accept: the circuit's paths are independent, the node's sets are slot-keyed, and its value-set `contains` is idempotent.
4. **Prover pre-check.** `check_placement` (`block_tx24.rs:1368-1390`, used at `prove.rs:599,961`) rejects only a slot touched twice, an occupied insert slot or an input mismatch. A node-valid block never does any of these, so the pre-check is not stricter than the node.

Dependencies (siblings, not re-argued): executionRoot weld and native recompute (Header roots bound); `r_old` = parent root (Step-linkage bindings); `PI_FEE` = header `baseFee` (Single base fee per block); witness-bundle paths (Witness-bundle construction completeness).

**Issues filed**: none.

**Unanchored findings**: none.

**Out-of-scope observations / out-of-batch findings**:
- Builder fragility (Info-grade, not filed). In `build_from_witnesses` (`block_tx24.rs:1993-2008`), `prev_out_c` is overwritten with the current segment's "is OutputInsert" before it is read, so `floor_this` is true for every active output.
  - The completeness of the v2 lock-change floor (gate `OCM0·SLKTX` on a sole output) rests on this misnamed variable.
  - "Fixing" it to mean the previous segment would leave CDLO/CDHI/CB1/CB2 at zero on lock-change rows. Every v2 lock with change ≠ 21 000 would then be unprovable.
  - The test `consensus_parity_floor.rs::a_lock_below_minimum_rejected` (`at_min`, change 50 000, must prove) would catch the regression, so this is left as a note for `/audit-extract-from-logs`.
  - `floor_outputs()` (`block_tx24.rs:1751`) is computed into `floor_out` at 1942 and never read.
- `g_lock` constraint (`block_tx24.rs:3720-3721`): the `g_lock` factor multiplies only the `(INO - lmlo)` term, so on non-lock rows `ld_lo = lb1·2^16` and `ld_hi = lb1 + lb2·2^16`. Since the recon is 16 bits, this forces `ld_lo = 0`, `lb1 = 0`, `ld_hi = 0` and `lb2 = 0`, so it is sound and complete as long as the builder leaves those cells zero, which it does. It belongs to the lock-amount item (out of batch) and is worth a glance there.
- The known pending rebake (fold VKs / verifier profile vs the 23/59/62 recursion profile) was not encountered in this batch.

**Items to add to enumeration lists** (proposals):
- **To `security-properties.md`** (under Output floor): `Floor-set adjacency equivalence — the circuit's PREVOUT/HASNEXT adjacency test selects exactly the outputs of transactions with >= 2 outputs, given contiguous per-tx outputs and delete-led transactions.`
- **To `failure-modes.md`**: `Gate enabled by a constraint selector while the honest witness builder fills the gadget's helper cells only under a different (narrower) predicate, so node-valid records hitting the gate are unprovable (completeness gap from selector/builder predicate drift).`
- **To `code-locations.md`**: `prover/validity/src/air/block_tx24.rs build_from_witnesses() lines 1993-2024 — floor_this predicate (prev_out_c aliases the current segment) and borrow witness; floor_outputs() 1751-1770 unused by the builder` and `prover/validity/tests/consensus_parity_floor.rs — FLOOR / lock-minimum provability tests guarding v2 change completeness`.
- **To `spec-statements.md`**: none (all rules used were already extracted).

**Missing from targets**: none for this batch. Running `consensus_parity_floor` and `pq_w24_placement_accumulator` would turn the static completeness argument into evidence, but no toolchain is available here (already recorded in missing.md).

**Ambiguities / uncertainties**:
- The nonempty-commitment agreement depends on Poseidon2 preimage resistance. The circuit has no explicit `C ≠ EMPTY` constraint. This is within the adversary model, but it means the node's `CommitmentIsEmpty` path has no in-circuit counterpart.
- Confirming tests (not run, no toolchain):
  - (a) Prove a v1 single-output block with amount 0 and a v2 lock with change FLOOR+1; both must prove.
  - (b) Forge a trace with a second delete of an already deleted slot (via `forge_unchecked_placement`); it must fail the constraints.
  - (c) Set `IDXLO_W` ≠ the path bits on an output segment (`forge_leaf_slots`); it must fail.

## Coordinator note

Readback labels A–D matched the dispatch; ticked security-properties.md lines 71, 72, 74, 75 (only those items). Per operator instruction for this run, the proposed list additions above (floor-set adjacency sub-property; witness-builder-narrower-than-gate failure mode; `build_from_witnesses()` floor witness / `floor_outputs()` / `consensus_parity_floor.rs` code locations) were NOT applied to the lists; they are recorded here only. No new missing.md entries.
