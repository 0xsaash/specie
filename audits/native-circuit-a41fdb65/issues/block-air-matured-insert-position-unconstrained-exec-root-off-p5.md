# Block AIR does not force matured-coinbase inserts first (P5), so the proved executionRoot can differ from the node's

**Severity**: Low
**Impact**: A prover can produce a valid block proof and aggregate whose `executionRoot` puts the matured-coinbase inserts after the block's transactions (with `tx_index = n_tx`). No node computes that root for any body, so the aggregate attests a header every node rejects.
**Validation Status**: Plausible
**Location**: `prover/validity/src/air/block_tx24.rs` `eval_layout()` (segment ordering constraints lines 3372-3426, matured constraints 3428-3446, execution-root fold 3775-3818); `prover/fold/specie-fold/src/canonicity.rs` lines 809-817 and 914 (op digest welded to header `executionRoot`); native order in `node/src/chainstate/block_transition.cpp` `BuildBlockOps()` lines 89-101 and the check in `node/src/node/node_context.cpp` `DeriveCheckedEffects()` lines 3864-3865
**Found by agent:** sub-property-auditor, batch = State-tree update agreement (placement P1–P9) / Operation-order agreement (P5)
**Violates security property:** `security-properties.md#state-tree-update-agreement/operation-order-agreement-p5` (also bears on `#header-field-rules/header-roots-bound-to-computed-post-state` and `#execution-root-and-bridge-op-digest-agreement/execution-fold-agreement`)
**In scope of audit?** Yes

## Description
Spec P5 (Def. def:placement) fixes the order in which operations are applied and folded into `executionRoot`:
(1) matured coinbase inserts in ring-pop order with `tx_index = 0`; (2) transactions in body order; (3) releases with `tx_index = n_tx`. The node follows this order: `BuildBlockOps` prepends the matured inserts with `tx_index 0`, then `AppendBodyOps` adds each transaction's deletes, inserts and lock/register op, then the releases. `DeriveCheckedEffects` and `VerifyBlockRootsForAdmission` reject a header whose `executionRoot` differs from that fold.

The block AIR does not fix the matured segments' position. Matured-segment kind (`MAT`) is a witnessed column. The class verifying key fixes only segment 0 as `CoinbaseInsert`. These are the constraints that bear on where a `MAT` segment can sit:
- an `OUT` segment must follow a `DEL` or `OUT` segment (line 3375), so `MAT` cannot sit inside a transaction before its outputs;
- a transaction start after an earlier delete needs the previous segment to be an output or a lock or register (`stxs·anydel·(1-PREVOUT-PREVBRG)`, line 3409), so `MAT` cannot sit between two transactions;
- a lock or register must directly follow its transaction's end (lines 4079-4087).

No constraint stops a `MAT` segment from coming after the last transaction (or among or after the releases). Nothing ties `MAT` to "no earlier delete" or to `TXIDX = 0`. The exec-root fold (`g_dacc = (sc1 - scbc1 - scb2c1)·ia`, line 3812) folds the matured leaf at its trace position with `TXIDX` as `tx_index`. The fold welds the result to the header `executionRoot` (canonicity.rs line 914). Every other check is unaffected by the position:
- The matured-leaf / ring weld (`matured_leaf`, `mcb1`, `has2mat`) depends on order among the matured segments, not on their position relative to transactions.
- The state root is unchanged, because P2/P3 make each slot's verdict depend only on the parent state.
- Conservation, signatures, fees, segment counts and the bridge-op digest do not involve `MAT`.

## Attack Scenario and Steps
1. Take a block at a height whose ring pop is non-empty (h > 2^d_ring) with at least one transaction. Its honest P5 op sequence is `[MAT(tx 0), DEL(tx 1), OUT(tx 1)]`.
2. The prover builds the block trace with segments `[CB, DEL, OUT, MAT, padding...]`. `TXIDX` at the `MAT` segment is 1. The trace satisfies every constraint: the existing test `pq_w24_bridge_lock_l2.rs::lock_seg_via_matured_separator_after_v1_tx_is_unprovable` builds exactly this prefix with the honest builder and relies on it being satisfiable up to the forged lock.
3. The proved op digest is `fold(0; leaf(0,1,i_in,C_in), leaf(1,1,i_out,C_out), leaf(2,1,i_mat,C_mat))`. The node's is `fold(0; leaf(2,0,i_mat,C_mat), leaf(0,1,...), leaf(1,1,...))`.
4. The miner puts the proved digest in the header `executionRoot`, mines PoW, and the prover folds it. The aggregate verifies: the fold checks only `header.executionRoot == block PI[42..54)`, and `verify_aggregate_impl` does not recompute `executionRoot`.
5. Every node rejects the header. `DeriveCheckedEffects` returns `Mismatch` and admission returns `LIE`. No body can make the node produce a matured leaf with `tx_index != 0`, or one that is not first.

**Attack Requirements and Assumptions:**
- A miner with real PoW colluding with (or being) the prover. The adversary model allows any prover and any block producer.
- Only consumers that trust the aggregate without native validation are affected: light clients served aggregates, external spend layers or verifiers that check the aggregate and header chain, and anyone using `executionRoot` inclusion proofs.
- The attested state, ring and bridge roots are those of an honest application of the same operations. The attacker gains no value directly.

## Impact on Users
The aggregate is meant to attest `executionRoot` (spec §sec:proofs: "attest recorded-slot state transitions, ... execution and bridge effects"). With this gap it can attest a header whose `executionRoot` and block identifier are ones no full node accepts. The resulting chain still carries valid state roots. However, an aggregate-only verifier (a light client or a spend-layer verifier) accepts it while full nodes reject it, which splits those verifiers from the network. Execution-leaf inclusion proofs against such a header can show a matured insert with a non-zero `tx_index`, which the protocol never produces. The block identifier, and so the history frontier, also differ from any node-valid chain. Severity is Low: no state, value or bridge effect differs, and the spec already leaves `payloadRoot`, ASERT and MTP to native checks. But `executionRoot` is one of the roots the proof is supposed to bind, and the property requires that every proof-attested block be node-acceptable for the proof-enforced fields.

## Technical Details / Code Analysis
Node order (`node/src/chainstate/block_transition.cpp` lines 89-101):
```cpp
bool BuildBlockOps(const std::vector<Word>& matured_cb, const specie::tx::BlockBody& bb, uint64_t height, std::vector<TransitionOp>& out) {
  out.clear();
  if (matured_cb.size() > specie_core::MAXCB || bb.matured_slots.size() != matured_cb.size())
    return false;
  out.reserve(matured_cb.size() + bb.txs.size() * 2);
  for (size_t j = 0; j < matured_cb.size(); ++j)
    out.push_back({specie::consensus::OP_COINBASE_INSERT, matured_cb[j], {}, 0, bb.matured_slots[j]});
  return AppendBodyOps(bb, height, true, out);
}
```
Node check (`node/src/node/node_context.cpp` lines 3864-3865, `DeriveCheckedEffects`):
```cpp
  if (ringRoot != index.ringRoot || execRoot != index.executionRoot)
    return PO::Mismatch;
```
AIR: the only ordering constraints that involve the segment after an output (`prover/validity/src/air/block_tx24.rs`):
```rust
3375: builder.when_transition().assert_zero(smlast.clone() * next[OUT].into() * (one.clone() - sdel.clone() - out.clone()));
3409: builder.assert_zero(stxs.clone() * anydel.clone() * (one.clone() - l(PREVOUT) - prevbrg));
3413: builder.assert_zero(stxs.clone() * anyrel);
```
The matured constraints (lines 3432-3446) track only `PREVMAT`/`MAT2ACC` (how many matured segments there are and which is first or second) and the zero `matured_leaf` when there are none. None of them refers to `ANYDEL`, `TXIDX` or `PREVOUT`. The op-digest leaf (lines 3797-3806) takes `tx_index` from `TXIDX`. `TXIDX` counts transaction starts so far, so it is 1 or more for a `MAT` after a transaction:
```rust
let leaf_in = ... if x == 0 { op_type } else if x == 1 { l(TXIDX) } else if x == 2 { l(IDXLO_W) } ...
let g_dacc = (sc1.clone() - scbc1.clone() - scb2c1.clone()) * ia.clone();
builder.when_last_row().assert_zero(l(DACC + i) - pis[3 * N2 + 6 + i].clone());
```
Fold weld (`prover/fold/specie-fold/src/canonicity.rs` lines 809-817, 914): `op_digest` = the selected class block proof's PI[42..54); `builder.connect(pow_words[PW_OFF_EXECROOT + i], op_digest[i])`.

The honest prover puts matured first (`prove.rs` line 301, and the assertion at line 1737, "the matured insert precedes the txs"). So this is an unenforced honest-prover convention, not a constraint.

## Reproduction
Not run (no Rust toolchain in the audit container). A ready-to-run test sketch and a full-path procedure are in `audits/native-circuit/poc/block-air-matured-insert-position-unconstrained-exec-root-off-p5/README.md`. The test builds `[CB, DEL, OUT, MAT]` with the honest builder. It asserts that `constraint_rejects` is false and that the proved op digest differs from `exec_digest_12_txbound` over the P5 order. It exercises the real AIR via `check_trace`-style evaluation.

## Recommendations
Constrain matured segments to the P5 prefix. For example, add `smat · anydel = 0` and `smat · anyrel = 0` (no matured insert after any delete or release). Also add `smat · TXIDX = 0`, which then follows from the first constraint. Alternatively, mark the matured positions (segments 1..MAXCB after the coinbase) in the preprocessed trace. Add a negative test for `[CB, DEL, OUT, MAT]` and `[CB, MAT?, REL, MAT]`.

## Validation Information
