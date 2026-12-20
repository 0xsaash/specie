# Sub-property Audit Run: Bridge operation agreement, children A-D (position/count, sequential execution, registration, lock)

**Batch**: `security-properties.md` "Bridge operation agreement" children, lines 331-334.

**Items audited** (coordinator ticks these):
- A (Bridge transaction position and count agreement): the argument closes.
  - Native: `PrescreenBody` → `BridgeOpsWithinCeiling` (n_v2+n_v3+n_rel ≤ 32) and `NoTxAfterBridgeOp`; parse-time 1..32 releases, 1..4 batches, b_cnt ≥ 1, Σ b_cnt = n_rel.
  - Circuit: block AIR `stxs*ANYBRG*(1-SLKTX-SRGTX)` and `stxs*ANYREL = 0`; bridge AIR with exactly 32 op slots and 4 batch slots, bound through the `bridgeOpDigest` weld.
  - Exact fill (32 ops, 4 batches) is provable: AIR and wrap tests exist.
- B (Sequential bridge execution agreement): the argument closes.
  - Both sides use the same canonical order: locks and registrations in tx order, then releases in release-section order.
  - Both read running roots: native `BridgeState::ApplyBlock` on `m_registry`/`m_nullifier`; bridge AIR threads `REG_IN→REG_OUT`, `NULL_IN→NULL_OUT` per op, with op order forced by the `bridgeOpDigest` leaf fold.
  - Native ledger gate (parent registry ∪ earlier same-block registrations) is equivalent for locks.
- C (Registration agreement): the argument closes.
  - `chain_id` is the same 5-Word fold on both sides (cfg packing identical).
  - Envelope `== 1` on both sides (the circuit also zeroes limbs 2..11, which are zero natively by construction).
  - The fee is exact conservation with `REGISTRATION_FEE = 210000` on both sides.
  - Duplicates are rejected against running state on both sides.
  - The fresh leaf (balance 0, mono 0, anchor = `anchor_genesis`, successor inherited) is identical.
- D (Lock agreement): argument closes for effects; gap on one cross-binding, filed as Info `block-air-lock-digest-chain-word-not-equated-to-credited-chain`. These agree:
  - membership on running roots;
  - MIN_LOCK..A_MAX;
  - `mint_commitment`;
  - NOUT = 1 with FLOOR;
  - credited amount = signed `a_lock`;
  - registry update.

  The gap: the signed digest `W_chain` is never equated in-circuit to the mint key or the credited key (spec B3(2)).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `In-circuit position rule fires only at tx starts, which require a delete`. `STXS = DEL*(1-PREVDEL)`, so the AIR position check needs every tx to have ≥ 1 input. Natively `validate_inner` rejects `MalformedNoInputs` for all versions. The argument closes; it is load-bearing on the shape rule.
- Inside A: `Bridge-op count bound is enforced in-circuit only through the 32-slot bridge AIR and the bridgeOpDigest weld`. The block AIR has no explicit count. A block with more than 32 bridge leaves cannot match any bridge aggregate's `bd_out` (collision resistance). The argument closes.
- Inside B: `Release-phase aggregate vs sequential reserve check`. Native `apply_releases` pre-checks per-chain sums, then debits sequentially. The circuit debits sequentially. The release phase contains only debits, so the two are equivalent. The argument closes.
- Inside B: `Same-block register→lock, register→lock→release, lock→register orderings`. Each was traced on both sides (see argument B). The verdicts agree.
- Inside D: `Lock digest chain word bound to credited chain (B3(2))`. Gap, filed as Info.
- Inside D: `Lock chain binding via mint commitment`. The signed `W_mint` is in the lock leaf, and the bridge AIR recomputes the mint from `CHAIN_ID`. So the credited key equals the chain inside the signed mint commitment. The argument closes (this is why the B3(2) gap has no value impact).

**Context loaded**:
- Docs: AUDIT-GUIDE, SECURITY-ISSUE-TEMPLATE, TARGET.md.
- `security-properties.md`: full.
- `failure-modes.md`: lines 100-110 and 178-304 (bridge position/count, sequential, registration, lock, completeness limits).
- `code-locations.md`: node chainstate/bridge/prescreen/ledger entries (lines 15-260). Several line ranges for `block_commit.cpp` are stale.
- `spec-statements.md`: lines 740-745 (B3), 279-309 (lock), 267 (register leaf).
- Prior run logs consulted: `bridge-capclass-aggpi-history-parents.md`, and `txauth-digest-sig-effect-realizedfee-children.md`. The latter explicitly left open "whether those [lock] words also drive the registry/reserve update" for this batch.
- Spec tex read directly: `def:registry`, `def:register`, `def:envelope`, `rule:bridgeregister`, `def:bridgelock`, `def:mintcommit`, `rule:bridgeposition`, `rule:transition`, `def:blockproof` (head), §sec:bridgebind.
- Code read, node:
  - `consensus/bridge_op_ceiling.hpp`, `chainstate/block_prescreen.hpp`
  - `chainstate/block_commit.cpp:66-200`, `chainstate/bridge_state.cpp:540-760`
  - `consensus/bridge_register_gate.hpp`, `tx/transaction.cpp` (`RegParamsChainId`, `LockWord`, `derived_mint_commitment`, digest suffix, `ReadBridgeInSections`)
  - `node/consensus/ledger.hpp:300-616`, `registry_tree.hpp`, `bridge_release.hpp:apply_releases`, `poseidon2_w24.hpp:mint_commitment_12`
  - `chainstate/block_transition.cpp` (`AppendBodyOps`/`BuildBridgeOps`)
  - `node/node_context.cpp:ExtractBridgeOps`, `consensus/fold/witness_emitter.cpp:BuildBridgeWitness(Sequence)`, `witness_bundle.cpp/.hpp` bridge bounds
- Code read, circuit:
  - `air/bridge_block24.rs` (header, columns, 1320-1720 op constraints, 1960-2075 balance arithmetic)
  - `air/block_tx24.rs`: 3320-3430 (segment/tx structure, position), 3470-3560 (INO/ONODE), 3590-3700 (conservation, NOUT), 3700-3860 (MIN_LOCK, op leaf, BDACC, lock weld), 4040-4090 (SLKTX/SRGTX)
  - `tx_wire.rs` (`pw`, `param_words`, reg-param decode), `bridge_register.rs:chain_id_12`, `registry_w24.rs` limits
  - fold `fold_core.rs` (`build_real_bridge_aggregate`, `prove_step` bridge prechecks, `precheck_sequential_bridge_witness`), `prove.rs` (lock/register segments, producer bridge simulation), `bundle.rs` size constants
  - `state_machine.rs:bridge_tx_position_reject`

## Argument summary

### A: Bridge transaction position and count agreement
**Claim (strongest reading).** For every body, the node accepts the bridge position and counts iff the composed proof can be satisfied for them. Every node-admissible count (≤ 32 ops, 1..4 batches each with b_cnt ≥ 1) is provable.

1. **Native count.** `CountBridgeOps = |releases| + #v2 + #v3`, required ≤ `MAX_BRIDGE_PROOFS = 32` (`bridge_op_ceiling.hpp`), checked in `PrescreenBody` before any value check (`block_commit.cpp:103-118`, STRUCTURE_FAIL). Parse (`transaction.cpp:ReadBridgeInSections`) adds:
   - 1 ≤ nrel ≤ 32;
   - 1 ≤ nwit ≤ `MAX_RELEASE_BATCHES = 4`;
   - 1 ≤ b_cnt ≤ 32;
   - Σ b_cnt = nrel.

   `ApplyBlock` re-checks the batch bounds (`bridge_state.cpp:608-621`). Constants are 32 and 4 in `consensus_constants.h:87-89` and `registry_w24.rs:28,32`.
2. **Native position.** `NoTxAfterBridgeOp`: no v1 after any v2/v3. Registrations and locks may interleave freely, which matches spec `rule:bridgeposition`. The same rule is duplicated in `ledger.hpp:validate_block` (`BridgeTxNotLast`).
3. **Circuit count.**
   - The bridge AIR has `MAX_OPS = 32` segments (`bridge_block24.rs:37-46`, `TOTAL_ROWS = 2048`).
   - Non-NOP ops are a prefix (`r63*s_nop*(1-n(S_NOP))`).
   - Each op's leaf is folded into `BD`, and the fold weld forces `bd_in = 0`, `bd_out = PI_BRIDGE_OP_DIGEST` of the block AIR (prior parent run).
   - So the bridge AIR's ≤ 32 ops are exactly the block's bridge leaves.
   - Batches: 4 slots with `BSEL` one-hot on release rows, `Σ BSEL = s_rel`, active slot count ≥ 1 (`CNT_INV`), count PI = Σ of that slot's releases, slots non-decreasing.
   - Fold assembly refuses > 4 batches (`fold_core.rs:376`) and > 32 ops (`within_bridge_op_ceiling`, `fold_core.rs:741`), which matches native.
4. **Circuit position.** `block_tx24.rs:3394-3413`:
   - `ANYBRG` accumulates lock/register segments across segment boundaries.
   - At each tx start (`STXS`), `ANYBRG ⇒ SLKTX+SRGTX = 1`.
   - `SLKTX`/`SRGTX` are bound to the tx's version: the W0 version limb is in the signed digest (`block_tx24.rs:4100-4106`), a lock/register segment must follow exactly lock/register txs (4076-4087), and `NOUT = 1` (3689-3690).
   - `STXS*ANYREL = 0` puts releases after all txs.

   This equals native, including free lock/register interleaving. The precondition that every tx has a delete holds natively (`MalformedNoInputs`, all versions). The Rust mirror `state_machine::bridge_tx_position_reject` is identical.
5. **Completeness.**
   - 32 ops exactly fill the bridge AIR. The last-row constraints include the last op's `bm` and `P_TMP2` hold, and `bridge_block_air.rs:412-462` and `bridge_block_wrap.rs:307-337` build 32-op witnesses.
   - Node bundle bounds equal Rust's per-op path bytes (`1+1612+4488` vs `STREAM2_OP_MAX_BYTES`), and the K=32 bundle fits `MAX_BUNDLE_SIZE` (`bundle.rs:1041-1060`).
   - Lock and register segments are counted in both `L_cap` and the AIR `SEGACC`.
6. **Failure modes** (`failure-modes.md:186-190`):
   - Limits: same.
   - Counted set: same (v2+v3+rel).
   - Interleaving: unconstrained on both sides.
   - Producer reordering: the fold walks body order; neither side requires registrations first.

**Conclusion A.** The argument closes.

Confirm by test:
- mock-prove a 32-op block (e.g. 4 regs + 4 locks + 24 releases in 4 batches) through `FoldCore::prove_step`. Today's `fold_bridge_k32.rs` exercises only 3+1 ops despite its name;
- a 33-op body: native `Prescreen::BridgeOps`, fold `BridgeOpCeilingExceeded`;
- a body `[v2, v1]`: native `BridgeTxNotLast`; mock-prover failure at `block_tx24.rs:3411`.

### B: Sequential bridge execution agreement
**Claim.** Both sides apply locks and registrations in tx order, then releases in release-section order, each against the roots exiting the previous op. So every same-block interaction gets the same verdict and the same final registry and nullifier roots.

1. **Native order.**
   - `ApplyBlock` (`bridge_state.cpp:585-606`) iterates `bb.txs`. A register runs `CheckRegistration(..., IsRegistered(cid))` on the running `m_registry`, then `RegisterChain`. A lock runs `CreditReserve` (running).
   - Releases (`:608-760`) run after all txs. Their reg-words, anchor and registration come from running state (`m_reg_words` and `m_registry` already include this block's registrations).
   - `apply_releases` inserts nullifiers and debits in release order on running trees.
   - Any error reverts to the entry mark, and the block is rejected.
   - The ledger gate (`ledger.hpp:validate_bridge_lock`) checks lock membership against the parent registry ∪ `block_registered` (v3 chain_ids of earlier txs). Registrations only add, so this equals running-registry membership at the lock's position.
2. **Circuit order.**
   - The bridge AIR folds each op's leaf (tag, TXI, slot, gross, right child) into `BD` in op order. The weld forces this sequence to equal the block AIR's `BDACC` sequence (segment order: per tx inputs, outputs, lock/reg; then releases, P5). So the bridge AIR executes ops in block order.
   - Roots chain: `n(REG_IN) = REG_OUT`, `n(NULL_IN) = NULL_OUT` at segment ends; NOP and non-release ops keep `NULL` (and NOP keeps `REG`). First and last rows are pinned to PIs, which the fold welds to the parent and latest roots.
   - Failure of any op makes the trace unsatisfiable, which matches native whole-block revert.
3. **Interactions.**
   - **register X → lock X:** native ledger OK (`block_registered`), credit OK. Circuit: lock membership in the post-register root. Agree.
   - **lock X → register X:** both reject.
   - **register X → lock X → release X** (h > AGG_LAG): native uses running reg-words, anchor and balance. The circuit uses the running registry leaf (anchor through the batch-PI weld); the fold screen takes the anchor from the running bundle witness. Agree.
   - **Two locks on one chain:** cumulative on both sides.
   - **Two registrations:** sequential appends at H, H+1 on both sides (running roots).
   - **Several releases on one chain:** native aggregate pre-check then sequential debits; circuit sequential debits. Equivalent (debit-only phase).
   - Verdict classes: ledger `TxInvalid` → VALUE_FAIL; NotRegistered/Duplicate/Underflow → BRIDGE_MISMATCH. Both are block rejects after the local self-check (`coin_state_commit_sink_graft`). Unsatisfiable on the circuit side.
4. **Producer side** follows the same sequence:
   - node `ExtractBridgeOps` = `BuildBridgeOps` order;
   - `BuildBridgeWitnessSequence` applies each op to a working copy before building the next witness;
   - fold `precheck_sequential_bridge_witness` re-walks the same order against running roots.

   So the prover is complete for every node-valid interleaving.
5. **Failure modes** (`failure-modes.md:191-195`):
   - Parent vs running roots: running on both sides.
   - Aggregate vs sequential reserve: equivalent.
   - Map iteration order: affects only the error code, not the verdict.
   - Rollback: native reverts the whole block; the circuit has no partial state.

**Conclusion B.** The argument closes.

Confirm by test:
- a node-side `bridge_state` test with a [register X, lock X, release X] body (expect Ok and post-root = fold `latest` roots);
- mock-prove the same body through `build_real_bridge_aggregate`; `fold_bridge_k32.rs` block 1 already covers [register, lock, lock].

### C: Registration agreement
**Claim.** A v3 tx is accepted with identical registry effect iff both sides accept.

1. **Parsing.** Native `ReadTxFrom` v3: n_out = 1, four canonical Words, `envelope_version` and `staleness_window` < p. Rust `tx_wire.rs:354-355` is the same (body-parse sibling, ticked).
2. **`chain_id`.**
   - Native `RegParamsChainId` (`transaction.cpp:147-160`): seed `[DOM_CHAIN_ID,0..]`, fold of burn, anchor, recovery, vk_commit, cfg, with `cfg = [env, stale, 0^10]` (bytes LE → limbs 0,1).
   - Rust `param_words`/`chain_id_12`: identical.
   - Bridge AIR pins 0-4: `H(dom, W_PARAM[0])`, then `H(p1, W_PARAM[k])`, output bound to `CHAIN_ID` for register and release ops.
   - The block AIR's register segment owner is the signed chain id. It is welded into the digest suffix (LK2D, `sc0*sreg`), and its leaf right child is `H2(cid,cid)` (`INO = INO+N2` for `sreg*sc0`, `block_tx24.rs:3485`). The bridge AIR leaf is `H2([5,TXI,0..], H2(CHAIN_ID,CHAIN_ID))` (pin 32).
   - So the parameter Words in the bridge AIR fold to the signed chain id. By collision resistance they are the wire parameters, and `anchor_genesis` is the wire value.
3. **Envelope.**
   - Native `PrescreenBody` → `CheckRegistrationEnvelope`: `envelope_version == 1` (BRIDGE_MISMATCH).
   - Circuit: `cmp_en*(cfg[0] - ENVELOPE_VERSION_V1)` and `cmp_en*cfg[2..12] = 0` (`bridge_block24.rs:1467-1473`).
   - Native cfg limbs 2..11 are zero by construction. `staleness_window` is free on both sides.
4. **Fee.**
   - Native: `validate_bridge_register` requires exact `Σin − Σout − REGISTRATION_FEE = realized + sec`. `CheckRegistration` additionally requires `BurnedFeeAt ≥ REGISTRATION_FEE`, which is redundant given exact conservation.
   - Circuit: `rgf = SRGTX * REGISTRATION_FEE` in the conservation limbs (`block_tx24.rs:3603-3609`). `REGISTRATION_FEE = 210000` on both sides.
   - The single output is floor-exempt on both sides (`floor_exempt_single_output` default; `g_floor` has no SRGTX term).
5. **Duplicate.**
   - Native `IsRegistered(cid)` on the running registry; `register_chain` also refuses zero and duplicates.
   - Circuit: IMT non-membership through the low leaf (`LOW_KEY < cid < next`) on running `REG_IN`.
   - Same-block duplicates are rejected on both sides.
6. **Fresh leaf.**
   - Native: `{cid, anchor_genesis, mono 0, balance 0, next = low.next}`, low spliced to `(j, cid)`.
   - Circuit pins 11-13: `mutable = H2(anchor_genesis, [DOM_REGISTRY,0..])`, `vslot = H2(cid, mutable)`, successor = low's old `(REG_NEXT_VAL, REG_NEXT_IDX)`.
   - Identical leaf hash. Slot allocation belongs to the tree-insertion sibling.
7. **Precedence** (envelope → duplicate → fee) changes only diagnostics; all are block rejects.

**Conclusion C.** The argument closes.

Confirm by test:
- a mock-prove register with `envelope_version = 2` (expect failure at `bridge_block24.rs:1469`; native `Prescreen::RegisterEnvelope`);
- duplicate registration in one block (native Duplicate; AIR non-membership failure);
- conformance `registry_kats.json` for `chain_id`.

### D: Lock agreement
**Claim.** A v2 tx is accepted iff both sides accept, crediting the same chain by the signed `a_lock`, with the bindings of spec §sec:bridgebind B1-B3.

1. **Membership.**
   - Native: the ledger gate (parent ∪ earlier same-block registrations), then `CreditReserve` on the running registry. `index_of` excludes the sentinel.
   - Circuit: the bridge AIR opens a leaf keyed `CHAIN_ID` (pin 6, non-register) against running `REG_IN`, with `CHAIN_ID ≠ 0` (`chain_dot == s_active`), so it is not the sentinel. Agree.
2. **Amount bounds.**
   - Native: `MIN_LOCK_AMOUNT (21084) ≤ a_lock ≤ A_MAX (2^32−1)` (ledger gate; parse caps A_MAX).
   - Circuit: lock segment `INO` limbs range-checked to 16 bits (`g_amt` covers `sc0*slock`), MIN_LOCK borrow check (`block_tx24.rs:3712-3722`), so ≤ 2^32−1. Constants are equal.
3. **`mint_commitment`.**
   - Native `mint_commitment_12(cid, sel, dest, nonce) = H2(H2(H2([DOM_BRIDGE_MINT, sel,0..], cid), dest), nonce)`.
   - Bridge AIR pins 24-26 compute the same from `CHAIN_ID, MINT_SEL, DEST, AUX`.
   - `mint_selector < p`: native parse and ABI reject; in-circuit it is a field element.
4. **Single change output and floor.**
   - Native: n_out = 1 (parse and `validate_bridge_lock`), `floor_exempt_single_output = false`.
   - Circuit: `stxe*SLKTX*(NOUT−1) = 0`, `g_floor ∋ ocm0*SLKTX`.
5. **Credited amount.**
   - The block AIR lock leaf is `H2([3,txi,0..], H2(LW, M))`, with `LW` = the signed lock word = the conservation `LKA` (prior run C.3).
   - The bridge AIR leaf is `H2([3,TXI,0..], H2([AMT_LO,AMT_HI,0..], mint))` (pins 27, 33). So `AMT` = the signed limbs.
   - The balance update `BAL_NEW = BAL_OLD + AMT` uses 4×16 limbs with final carry 0. Overflow is unsatisfiable. Natively it is `SPECIE_ENSURE` (abort), but this is unreachable because total supply < 2^45.
6. **Registry update.** The same leaf with only the balance changed (anchor and mono from the same columns, pins 5/14). Exactly one registry root transition per lock, chained (B).
7. **Full v2 digest and cross-bindings.**
   - B3(1) holds: leaf `(LW, M)` = digest `(W_lock, W_mint)` through the LKD/LK2D weld.
   - Mint key = credited key (both `CHAIN_ID`).
   - **Gap.** The digest `W_chain` is the lock segment's salt. Its only constraint is the LK2D weld into the digest (`block_tx24.rs:3841`). It is not equated to `CHAIN_ID` anywhere, and no wire key is in-circuit. Natively all four are one field. The circuit therefore accepts a lock signed over `(W_mint = mint(C'), W_chain = C)` with C ≠ C', crediting C'. The node can never accept this because it derives both words from one wire field. Value effects equal the consistently signed variant, and only the key owner can create it.
   - Filed Info: `block-air-lock-digest-chain-word-not-equated-to-credited-chain` (B3(2) unimplemented).
8. **Conservation** with `extra_out = a_lock` natively and `alk = STXLOCK*LKA` in-circuit (ticked conservation sibling).

**Conclusion D.** The effects argument closes. The B3(2) cross-binding has a gap, filed at Info.

## Issues filed
- `/workspace/audits/native-circuit/issues/plausible/block-air-lock-digest-chain-word-not-equated-to-credited-chain.md` (Info)

## Unanchored findings
- None.

## Out-of-batch findings (not filed)
- Native `RegistryTree::credit` aborts (`SPECIE_ENSURE`) on balance overflow, where the spec says invalid and the circuit is unsatisfiable. This is a verdict-kind mismatch, but unreachable (supply ≤ 50M·210000·2 < 2^45). It belongs to "Verdict-kind agreement".
- Native `register_chain` returns `UINT64_MAX` for a zero `chain_id` or a full tree (2^30). `ApplyBlock` maps that to `Internal` → `RELEASE_VERIFY_UNAVAILABLE` (halt, not reject). The circuit is unsatisfiable. Unreachable: a zero chain_id needs a Poseidon2 preimage, and 2^30 registrations are impossible. Verdict-kind note.
- The ledger gate in `BlockCommit::Connect` runs with `registry = nullptr` when no `BridgeState` is attached, so locks fail as `BridgeLockUnregisteredChain` (VALUE_FAIL) before the "no bridge → unavailable" check. Production always attaches the bridge (`node_context.cpp:475`). This is a configuration-independence note.
- `fold_bridge_k32.rs` is named for K=32 but folds 3+1 bridge ops. The exact-fill 32-op case is tested only at the bridge-AIR and wrap level, not end-to-end through `prove_step` with a node-emitted bundle.

## Items to add to enumeration lists
- **To `security-properties.md`** (children of the Lock agreement item):
  - `Lock signed chain word binding — the digest W_chain, the mint-commitment key and the credited registry key are equated in-circuit (spec B3(2)), not only through the signed mint commitment.`
  - `Bridge position rule precondition — the in-circuit suffix check (tx starts at a delete) relies on every tx having ≥1 input, which native validation enforces for all versions.`
- **To `failure-modes.md`**:
  - `A signed digest word that natively is derived from the same wire field as an effect-bearing value (lock chain word vs mint key) is folded into the in-circuit digest but never equated to the effect, so the circuit accepts signatures over digests with no native encoding.`
- **To `code-locations.md`**:
  - Refresh `block_commit.cpp` line ranges. `Connect` is at lines 66-200, and prescreen, ledger gate, bridge apply and digest compare are at ~103-195, not the 226-345 cited.
  - `prover/validity/src/air/bridge_block24.rs` sub-items: column block `S_LOCK..P_TMP1` constant per segment; `chain_dot` nonzero; envelope check 1467-1473; pins 0-37 (chain_id fold, registry/nullifier leaves, mint, op leaf); balance limbs 2005-2060.
  - `prover/validity/src/air/block_tx24.rs:3394-3413` (ANYBRG/ANYREL position) and `3837-3851` (lock/register LK2D weld; the lock salt is used only here).
  - `prover/fold/specie-fold/src/fold_core.rs:precheck_sequential_bridge_witness` and `build_real_bridge_aggregate`.
  - `node/src/node/node_context.cpp:ExtractBridgeOps`.
  - `node/src/consensus/fold/witness_emitter.cpp:BuildBridgeWitnessSequence`.
- **To `spec-statements.md`**:
  - `rule:transition` item 3 ("Apply all bridge operations sequentially in canonical block order ... Each operation reads the registry and nullifier roots exiting the preceding operation"), if not already extracted.
  - `def:blockproof` "It MUST enforce Rule bridgeposition's count and position limits".

## Missing from targets
- None needed beyond the known absent toolchain (cargo) to run the mock-prover confirmations above.

## Ambiguities / uncertainties
- Is the B3(2) gap a property violation? The circuit accepts a transaction with no node-valid encoding, but the resulting post-state equals that of a node-valid block, and only the input key owner can create it. Under the strict reading of the property ("a circuit-accepted block the node rejects") it is a disagreement. Under the effects reading it is benign. Filed Info for the validator to triage.
- The claim that the lock salt has no other constraint comes from reading every `slock`/`SLOCKW`/`LWIN` constraint in `block_tx24.rs`. It was not confirmed against an extracted-constraint dump; the compact layout (`block_tx24/compact.rs`) was not read, as it is described as experimental.
