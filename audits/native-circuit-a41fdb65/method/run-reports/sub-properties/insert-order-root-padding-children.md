# Sub-property Audit Run: insert slot, operation order, root computation, padding (children of State-tree update agreement)

**Batch**: security-properties.md — State-tree update agreement (placement P1–P9) / {P3, P5, root computation, segment and padding neutrality}

Items audited:
- A (Insert-slot agreement (P3)): argument closes. Natively, `create_at_placed` / `placed_detail::create_at` require "not consumed in block" and "leaf absent". In-circuit, every INS/MAT segment checks an empty running leaf (`ONODE=0`, old root = `CR`) and an empty parent leaf (`RPNODE=0` folded to `r_old`) along the same `BIT` path. Delete-then-insert at the same slot is rejected on both sides.
- B (Operation-order agreement (P5)): gap, issue `block-air-matured-insert-position-unconstrained-exec-root-off-p5`. The native order is P5. In-circuit, transaction, lock/register and release ordering are constrained, but matured inserts can be placed after the transactions or releases, which changes the proved `executionRoot`. The second clause ("reordering never changes a P2/P3 verdict") holds on both sides.
- C (State-root computation agreement): argument closes, modulo hash-primitive equality (`emit_perm` ≡ C++ `permute24`, a different item). Depth is 30 on both sides. The leaf is the commitment, unhashed. EMPTY is `0^12`. The child is left iff bit k of the slot is 0. The zero ladder is native only; the circuit uses witnessed siblings, and the genesis z_30 is pinned and checked at coin-state open.
- D (Segment and padding neutrality): argument closes. `ISACT` is boolean, constant per segment, never goes 0→1 and is 0 after `SFIN`. Inactive segments have every kind flag zero, so they have no leaf change, no amount, digest, exec-root, fee, count or signature contribution. `CR` chains every segment, from `r_old` to `r_new`. Production uses one block proof per block (no multi-proof split), linked to the previous aggregate's `R_latest`. Production classes are never exact-fill.

Items deferred: none.

Items skipped: none.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Parent-empty and running-empty checks are on the same slot`: the rprev fold and the running fold share `BIT`. Holds.
- Inside A: `Native P3 equivalence`: "running leaf empty ∧ slot not consumed in block" is equivalent to "S_prev[i]=EMPTY ∧ S_run[i]=EMPTY", because a delete of a same-block insert is rejected (`created` ⇒ InputSlotMismatch). Holds in IncImpl, MemImpl and the Rust mirror `indexed_tree_w24::create_at_placed`.
- Inside B: `Matured-insert position is constrained in-circuit`: **gap** (issue filed).
- Inside B: `Release position`: `stxs·anyrel = 0` stops any transaction from following a release, and `OUT` must follow `DEL`/`OUT`. Releases trail all transactions. `TXIDX` at a release equals n_tx. Holds.
- Inside B: `Lock/register immediately follow their transaction`: lines 4079-4087 (`STXEW·SLKTX ⇒ next SLOCKW`, `SLOCKW ⇒ prev STXEW`, the same for register). Holds.
- Inside B: `Order-independence of P2/P3 verdicts`: each slot is touched at most once on both sides. A second touch fails as follows: insert-insert on the running-empty check, delete-delete on the running-membership check or `consumed`, delete-insert on the parent-empty check or `consumed`, insert-delete on the parent-membership check or `created`. So the verdicts and the final state root depend only on S_prev and the op multiset. Holds.
- Inside D: `Padding/tail rows carry accumulators unchanged to the last-row checks`. Holds. Production class has 8·NTX−1 segments × 32 rows, padded to 8·NTX·32, so there is always a 32-row zero-preprocessed tail.
- Inside D: `WOTS batch padding groups`: `IS_REAL` is not a prefix in `multi_wots_batch24`, but only real groups enter the MSD/RSD folds, which are welded to the block's per-delete digests. So padding groups have no signature effect. Not argued in depth; signature agreement is a different item.

**Context loaded**:
- Spec: #def-state-tree, #def-depth-path, #leaf-nonempty-commitment, #def-ops-mem-nonmem, #def-stateroot-empty, #placement-intro, P1–P9, #def-execroot-leaf/fold, #blockproof-padding-prefix, #blockproof-eq6-segment-boundaries, #blockproof-eq7-effect-op, #blockproof-path-index-slot.
- Failure modes: "State-tree placement disagreement" subtree (lines 151-163), trace-height / terminal-row items (line 320).
- Code: `block_tx24.rs` (preprocessed trace 3237-3274, eval_layout 3295-3560, 3633-3650, 3775-3830, 4050-4090; `seg_state`, `check_placement`); `compact.rs` (no ordering constraints); `block_wots24`/`multi_wots_batch24` code-location summaries; `canonicity.rs` 800-820, 914; `node/consensus/indexed_engine_inc.hpp` 263-337; `indexed_ledger.hpp` 505-575; `state_tree.hpp` (RadixTree); `state_engine.hpp` PersistTree ladder; `indexed_engine.hpp` `idx_w8`; `poseidon2_w24.hpp` `hash_two_n12`; `poseidon2_w24.rs` `perm_block`/`emit_perm`; `block_commit.cpp` 198-252; `block_transition.cpp` 89-260; `node_context.cpp` 3267-3316, 3840-3940; `coin_state.cpp` 455-475; `genesis_roots.h`; tests `pq_w24_bridge_lock_l2.rs`, `pq_w24_exec_digest_vs_circuit.rs`, `mutation_batch_soundness.rs`, `oracle.rs`.

**Argument summary**:

A (P3). Claim: the node accepts an insert (output, matured coin, released coin) at slot i iff S_prev[i]=EMPTY and S_run[i]=EMPTY, and the circuit is satisfiable only under the same condition, against a producer/prover who picks any slot.
1. Native. All S inserts go through `create_at_placed` (durable) or `placed_detail::create_at` (memory). Matured inserts come from `coinbase_matured`. Outputs come from `tx.outputs`. Releases come from the trailing pseudo-tx that `BuildPlacedBlock` appends. Each insert requires `c≠0`, `i<CAPACITY`, `i ∉ consumed` (OutputSlotOccupied) and the leaf absent (`key_present`/`get(i)==0`). A slot the block deleted is in `consumed`, so an insert into a slot freed earlier in the same block is rejected. Deletes reject `i ∈ created`, so the running leaf is non-empty iff the slot was created this block or occupied in the parent and not consumed. Hence the native rule is exactly P3. `Connect` (block_commit.cpp 228-242) runs `ApplyPlaced` on ops from `BuildBlockOps`.
2. Circuit. On sc1, `next.ONODE = DEL·ia·C`, which is 0 for INS/MAT. Old and new paths share `SIB` and `BIT`. At `SMLAST` the old root equals `CR`, the running root, so the slot is empty in the running tree. `next.RPNODE = DEL·ia·C`, which is 0 for inserts, and folds along `RPSIB` with the same `BIT` to `r_old` for every DEL/INS/MAT segment (line 3533). `r_old` (PI[0..12)) is welded in the fold to the previous aggregate's `R_latest`, which is the parent header's `stateRoot`. So the slot is empty in the parent. INS covers outputs and releases (`srel ⇒ sins`); MAT is listed explicitly.
3. Composition. Both sides enforce the conjunction. The delete-then-insert prior is closed on both sides: natively by `consumed`, in-circuit by the parent-empty path.
Test to confirm: a `check_trace` negative with `[CB, DEL@i, OUT@j, ..., OUT@i]` must reject at line 3533. Natively, `placement_kat_tests` / `check_placement_kats` cover OutputSlotOccupied after a delete.

B (P5). Claim: (i) both sides apply and fold ops in P5 order; (ii) reordering never changes a P2/P3 verdict.
1. Native: `BuildBlockOps` puts matured first (tx_index 0). `AppendBodyOps` then adds per transaction (in body order) the deletes, the inserts and the lock/register, followed by the releases (tx_index n_tx). `BuildPlacedBlock` keeps this order. The exec root is folded in this order and compared to the header (`DeriveCheckedEffects` 3864, admission 3925).
2. Circuit: within a transaction, deletes come before outputs (`OUT` needs a previous `DEL`/`OUT`, line 3375). Transactions are delimited by the output, lock or register predecessor rule (line 3409). Lock/register sit immediately after their transaction (4079-4087). Releases trail every transaction (line 3413). The order of matured segments among themselves is fixed by the ring weld (`matured_leaf` first, `mcb1` second). **Gap**: nothing places `MAT` before the first transaction. `[CB, DEL, OUT, MAT]` and `[..., REL, MAT]` satisfy the AIR. The matured leaf is then folded at the end with `tx_index = TXIDX ≥ 1`, and the fold welds that digest to the header `executionRoot`. The existing test `lock_seg_via_matured_separator_after_v1_tx_is_unprovable` builds this prefix with the honest builder. Issue filed (Low).
3. (ii) is shown under the sub-leaf above. The state root is order-independent, so the gap affects only `executionRoot` (and the block id and history derived from it), not the state, ring or bridge roots.

C (root computation). Native: `RadixTree`/`PersistTree` use `zero[0]=0`, `zero[k]=h2(zero[k-1],zero[k-1])`. `extend` at level L uses key bit L−1, with bit 1 giving `h2(zero,h)` (node on the right). The key is `idx_w8(i)` (limb 0 = i, depth 30 ≤ 31, so no aliasing). The leaf is the commitment. `h2` is `permute24` truncated to the first 12 lanes. Circuit: `INO = (1-bit)·(on,sib) + bit·(sib,on)`, the same rule. The leaf is the row-1 commitment `H(H(amount_word,owner),salt)` with no extra domain (`seg_leaves`). Releases use the plain commitment of (net, dest, derived salt), matching `C_rel`. Depth is the preprocessed `h = depth+2 = 32` (`wots_chain_air` depth 30, `bundle::STATE_DEPTH = 30`). The empty root never appears in-circuit except as the genesis R. That value is pinned in `genesis_roots.h`, checked against the computed empty-tree root when a fresh `CoinState` opens (coin_state.cpp 461-465, refuses on mismatch), and checked by the aggregate verifier as R_initial. Remaining dependency: `emit_perm`/`perm_block` ≡ C++ `permute24` (Hash-primitive agreement item; settle with `conformance/tree_corpus.txt` through both sides).

D (padding and segments).
- **Prefix.** `ISACT` is boolean, constant inside a segment, with `smlast·(1-ia)·next.ISACT = 0` and `sfin·next.ISACT = 0`. Segment 0 is the preprocessed `CoinbaseInsert`, which forces `sins = 1 ⇒ ia = 1`.
- **Neutrality.** `DEL+INS+LOCK+REG+MAT = ISACT` and `srel ⇒ INS`, so all kinds are zero on padding. As a result:
  - ONODE = NNODE = 0, so the root is unchanged;
  - the AIN/AOUT/ACB selectors are zero;
  - `g_dacc` and `g_bdacc` are zero;
  - SEGACC, NINACC, RELACC and `stxe` are zero, so there is no fee-digest entry;
  - there is no owner or message digest entry, so no signature is attributed.
- **Amount limbs.** These are not forced to zero on padding, but they are never accumulated. The spec says "padding has zero amount limbs"; the circuit only ensures they contribute nothing (Info-level wording difference, not filed).
- **Chaining.** `CR = r_old` at SGEN, constant within a segment, equal to the previous segment's new root at each boundary, and `no = r_new` at SFIN.
- **No block split.** There is no multi-proof split of a block in production. canonicity.rs links the block's old root to the previous aggregate's `R_latest`, and the fold has no other split path.
- **Exact fill.** Never happens for production classes (8·NTX−1 segments × 32 rows), so the exact-fill backstops (`stxe·SLKTX` at the last row) are not reached in production.
- **No hidden or added real op.** Adding or hiding an op changes the op digest, which is welded to the header `executionRoot`, and the signed transaction digest / ring weld / bridge digest. The prover cannot do either without a node-rejected `executionRoot`. Effect-summary binding is another item's job.

**Issues filed**: `block-air-matured-insert-position-unconstrained-exec-root-off-p5`.

**Unanchored findings**: none.

**Out-of-scope observations**:
- On an `executionRoot` or `ringRoot` mismatch, `DeriveCheckedEffects` returns `PayloadOutcome::Mismatch`, which `OnConnect` maps to `BODY_MISMATCH` (block parked, not condemned). That is state-consistency / liveness classification, not filed.
- Lean instance comment `RefChainTipTwoMaturedCoins.lean:1101-1102` says matured coins are written "after the transaction's own writes", while its exec fold puts them first. This is harmless for the state (order-independent) but is documentation drift.
- `ledger_abi.cpp` uses a 372-deep commitment-keyed scratch `StateTree` for the value gate. Its root is never compared to a header, so there is no effect here.

**Items to add to enumeration lists**:
- To `security-properties.md`: under Operation-order agreement (P5), `Matured-insert prefix — matured inserts precede every transaction, lock, register and release in-circuit with tx_index 0, as natively`.
- To `failure-modes.md`: `Operation kind witnessed rather than preprocessed, with ordering constraints that bound transactions and releases but not matured inserts, so the in-circuit execution fold can place an op off its P5 position while the state root is unchanged`.
- To `code-locations.md`: `node/src/node/node_context.cpp DeriveCheckedEffects() lines 3851-3878 — native executionRoot/ringRoot/baseFee recomputation and comparison against the header (the only native check that pins P5 order)`; `node/consensus/indexed_engine_inc.hpp create_at_placed()/spend_at_placed() lines 263-308` (already summarised under another heading; add line anchors).
- To `spec-statements.md`: none.

**Missing from targets**: none beyond the known toolchain absence (cargo, cmake, Lean) needed to run the PoC sketch.

**Ambiguities / uncertainties**:
- Severity of the P5 issue depends on how much weight aggregate-only consumers (light clients, spend-layer verifiers, exec-root inclusion proofs) put on `executionRoot`. `payloadRoot` is already native-only, so an aggregate alone never guarantees node acceptance. I rated it Low.
- The known pending rebake (fold VKs / verifier profile predate the 23/59/62 recursion raise) was not relevant here and was not examined.
