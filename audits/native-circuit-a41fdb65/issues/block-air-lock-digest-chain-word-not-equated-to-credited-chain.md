# Lock proof never equates the signed digest chain word with the credited chain (spec B3(2))

**Severity**: Info
**Impact**: The composed block proof accepts a bridge lock whose signed v2 digest names one `chain_id` while the reserve of a different chain is credited. No node can accept that transaction, because the node derives both words from one wire field. The result is a circuit-accepted transition with no node-valid encoding (strict soundness disagreement), but the post-state equals what a consistently signed lock would produce.
**Validation Status**: Plausible
**Location**: `prover/validity/src/air/block_tx24.rs:3787-3843` (lock segment leaf via `ONODE`, LWIN/LK2D weld); `prover/validity/src/air/bridge_block24.rs:1545-1620` (lock mint commitment and registry key from `CHAIN_ID`); `prover/fold/specie-fold/src/prove.rs:325-327` (lock segment = `(a_lock, mint_commitment, chain_id)`); native `node/src/tx/transaction.cpp:405-416` (`TxidWithDomain` v2 suffix), `:169-178` (`derived_mint_commitment`)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Bridge operation agreement" children (lines 331-334)
**Violates security property:** `security-properties.md#bridge-operation-agreement/lock-agreement` ("the lock bindings (registry update, full v2 digest, cross-bindings) agree"). The normative binding is spec §sec:bridgebind B3(2) (`spec-statements.md` line 743).
**In scope of audit?** Yes

## Description
Spec §sec:bridgebind B3(2) says the composed block proof MUST enforce that "the wire routing key, digest $W_{\mathrm{chain}}$, key used to derive $\mathit{mint\_commitment}$ and credited registry key are equal."

The node gets this equality by construction. A v2 transaction has one wire `chain_id` field, and the node:
- derives the mint commitment from it,
- folds both into the digest it verifies the signature against,
- credits the registry under it.

The circuit equates only part of the chain:
- **Bridge AIR.** The lock's mint commitment is recomputed from the `CHAIN_ID` column, and the same `CHAIN_ID` is the opened and updated registry key (`bridge_block24.rs`, pins 6, 24-27). So mint key = credited key.
- **Block AIR to bridge AIR.** The lock's execution leaf is `H2([3,txi,0..], H2(lock_word, mint_commitment))`. Through the `bridgeOpDigest` weld this ties the block AIR's signed `W_mint` to the bridge AIR's mint commitment. So `W_mint` = mint(credited key).
- **The digest's `W_chain`.** This is the lock segment's salt (`prove.rs:325-327`: `owner = mint_commitment, salt = chain_id`). In the block AIR it appears in exactly one constraint, `sc1 * slock * (LWIN - INO[N2..])` (`block_tx24.rs:3841`), which feeds it into the LK2D fold that is welded to the signed digest suffix. It is not used in the execution leaf (`RIGHTB = ONODE = H2(INO, INO+N2)` at chunk 0, which excludes the salt), not in any tree update, and not in the bridge AIR.

So the proof enforces digest `W_chain` = whatever was signed, and mint key = credited key. It never enforces digest `W_chain` = mint key. The positive argument that the credited chain equals the signed chain closes only for digests in which the signer made `W_mint` and `W_chain` consistent. That holds for every digest the node can produce, but not for every digest the circuit accepts.

## Attack Scenario and Steps
1. An attacker controls an input key and a prover, both of which the adversary model allows (a transaction author plus any prover).
2. The attacker computes `M' = mint(C', sel, dest, nonce)` for a registered chain C', picks any C ≠ C', and signs `D* = fold(W0; c_in…, c_out_last…, M', C, amount_word(a_lock))`.
3. The prover builds a block trace with the lock segment `(a_lock, M', C)`. The signature verifies against `D*` in-circuit. The bridge AIR credits C' with the leaf `H2(LW, M')`. The block AIR and fold constraints are satisfied.
4. The result is a valid block proof and aggregate for a header whose transition includes this lock.
5. No wire encoding gives the node digest `D*`. With wire `chain_id = C'`, the node's digest has C' in the `W_chain` position; with `C`, its `W_mint` is `mint(C, ...)`. So the node rejects every body committed by the header with SIGNATURE_FAIL.

**Attack Requirements and Assumptions:**
- The attacker must own the input key: only the signer can create the inconsistent digest. A prover cannot redirect an honest user's lock, because `W_mint` is signed and binds the credited chain under Poseidon2 collision resistance.
- The attacker must also mine the header (PoW) for the aggregate to cover it.
- Nodes verify aggregates only against blocks they connected themselves, so nodes are not misled.

## Impact on Users
There is no value impact today.
- The circuit-accepted post-state (state, registry and execution roots) equals the post-state of the node-valid block in which the same author signs the consistent digest `fold(..., M', C', LW)`.
- The divergence is in which signatures are accepted, not in effects.

It is still a step where the circuit holds only because an adjacent binding (`W_mint` through the mint opening) happens to cover the effect. The normative B3(2) equality is not implemented. A future change that uses the digest's `W_chain` (for example routing, a light-client view of signed lock intents, or dropping the mint opening from the leaf) would make the gap reachable. Any consumer that treats an aggregate as attesting "this lock was signed for the chain it credited" would also be wrong.

## Technical Details / Code Analysis
Native digest suffix (`node/src/tx/transaction.cpp:412-416`):
```cpp
    fold_word(acc, tx.derived_mint_commitment());   // mint(chain_id, sel, dest, nonce)
    fold_word(acc, tx.chain_id);                     // the same wire chain_id
    fold_word(acc, lock_w);
```
`derived_mint_commitment()` (`transaction.cpp:169-178`) uses `chain_id` from the same struct. The credit in `BridgeState::ApplyBlock` (`bridge_state.cpp:600-604`) is `CreditReserve(t.chain_id, t.a_lock)`. All three are the same field.

Fold lock segment (`prover/fold/specie-fold/src/prove.rs:325-327`):
```rust
segs.push(Seg { op: Op::BridgeLock, amount: lk.a_lock, owner: lk.mint_commitment(&c), salt: lk.chain_id });
```

Block AIR, lock cells (`block_tx24.rs:3787-3796, 3837-3843`):
```rust
let via_onode = slock.clone() + sreg.clone();
... RIGHTB = srel*relpair + via_onode*ONODE + ...        // leaf right child = ONODE = H2(INO, INO+N2) of chunk 0 = H2(lock_word, mint)
let g_lk2 = slock*(sc0 + sc1 + smlast_n) + sreg*sc0;
builder.assert_zero(sc0*slock*(LWIN - INO[N2+i]));      // W_mint (owner)
builder.assert_zero(sc1*slock*(LWIN - INO[N2+i]));      // W_chain (salt) -- only use of the salt
builder.assert_zero(smlast_n*slock*(LWIN - LWORD));     // W_lock
```
LK2D folds these three words and is welded (`LKD == LK2D`, line 3848) to the digest suffix words, which the signature check consumes. No other constraint reads the lock segment's chunk-1 `INO+N2`. The Merkle rail of a lock segment is the no-op empty-leaf path, and `scin` and `spent_cin` gate on deletes.

Bridge AIR, lock (`bridge_block24.rs`):
- pin 6 uses key `CHAIN_ID` (for non-register ops) for the opened registry leaf;
- pins 24-26 compute `mint = H2(H2(H2([DOM_BRIDGE_MINT, MINT_SEL], CHAIN_ID), DEST), AUX)`;
- pin 27 gives `H2(amt_w, mint)`, which is the leaf right child;
- there is no column or public input carrying a digest chain word.

So mint key = credited key (`CHAIN_ID`), and leaf equality (`bridgeOpDigest` weld) gives block `W_mint` = bridge mint. Digest `W_chain` is free.

Register is not affected: the register segment's owner is the signed chain id and enters the leaf as `H2(cid, cid)`, and the bridge AIR derives `cid` from the parameter Words.

## Reproduction
None (no Rust toolchain in this container). Suggested confirmation:
- **Mock-prover test** in `prover/fold/specie-fold/tests`, modelled on `bridge_lock_roundtrip.rs`:
  1. Build a lock `WireTx` whose `LockFields.chain_id = C'` (registered).
  2. Build the trace, then patch the lock segment's `salt` to C ≠ C'.
  3. Re-sign the inputs over the digest computed with `W_chain = C` (patch `dig` for the test).
  4. Expect the block AIR and bridge AIR constraints to be satisfied. The native `TxidWithDomain` over either wire variant gives a different digest.
- **Static check.** Confirm that `INO+N2` on lock chunk-1 rows has no constraint besides `block_tx24.rs:3841`. In `pq_w24_constraint_extract` output, filter constraints by column `INO+N2+i` and selector `SLOCKW*SC1`.

## Recommendations
In the block AIR, enforce B3(2) directly. Recompute the lock's mint commitment from the segment's signed chain word, or equivalently pass the signed `W_chain` into the lock execution leaf or into the bridge AIR and equate it with `CHAIN_ID`. Either way, digest `W_chain` = mint key = credited key becomes a constraint and no longer rests on the signer's consistency.

If the current design is intended (only `W_mint` matters), amend spec §sec:bridgebind B3(2) to say the digest `W_chain` is not bound in-circuit, and record why that is harmless.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
