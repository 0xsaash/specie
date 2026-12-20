# The fold producer passes the parent's stored aggregate to FOLD as `prev_agg` without checking that it was verified, and a bad copy is never re-sourced

**Severity**: Info
**Impact**: The producer reads `prev_agg` from the aggregate store and sends it to the fold unchecked. The store can hold unverified bytes: the producer's own unverified `CommitAggregate` output, or a corrupted file. If the parent aggregate is bad, every fold of the next height fails. Depending on how the bytes fail, the driver either latches `Stalled` (undecodable) or `Halted` (decodable, wrong PIs, or failing in-circuit recursion). Nothing erases or re-fetches the bad parent, so local production stops at that height. No wrong aggregate is stored. This is a verification gap against FOLD-PRODUCER §1b/§4 with liveness consequences.
**Validation Status**: Plausible
**Location**: `node/src/node/node_producer_env.hpp:109-113` (`Assemble`: `(void)store->Read(parent_hash, prev_agg)`); `node/src/consensus/fold/producer_driver.cpp:47-51, 86-92` (empty-prev retry; BundleDecode → `Reconcile` → `Stalled`; Permanent → `Halted`); `prover/fold/specie-fold/src/abi.rs` `specie_fold_prove_bundle` (undecodable prev → BundleDecode rc; `fold_stateless` failures → positive rc); `node/src/node/node_context.cpp:4637-4663` (`CommitAggregate` stores unverified bytes)
**Found by agent:** sub-property-auditor, batch = security-properties.md#coverage-cursors-and-aggregate-storage (C: fold producer inputs)
**Violates security property:** `security-properties.md#coverage-cursors-and-aggregate-storage/fold-producer-inputs`
**In scope of audit?** Yes, as a verification gap. The branch-binding half of the property holds (see Technical Details). The gap is the "verified" qualifier the spec attaches to a fold input.

## Description
FOLD-PRODUCER-STATE-MACHINE.md:
- §1b: "The node MUST treat only stored, verified aggregates as coverage or as a fold input, and MUST NOT store or fold on an unverified aggregate."
- §4: "`prev_agg` — `agg(H-1)`, taken only from the aggregate store (§1b) ... The node MUST NOT supply un-vetted bytes from any other source."

`NodeProducerEnv::Assemble` reads the parent's entry by hash and does not consult `m_agg_verified_ancestors` or verify the bytes:

```cpp
// node/src/node/node_producer_env.hpp:107-113
    // Gated on H, not on a null parent hash: block 1's parent is genesis, whose hash is nonzero,
    // and the base step must fold onto the daemon's genesis base with an empty prev_agg.
    if (H > 1) {
      specie::chainstate::AggregateStore* store = m_node.AggStore();
      if (store)
        (void)store->Read(parent_hash, prev_agg);
    }
```

The store does hold unverified entries. `CommitAggregate` writes the producer's fold output without verifying it, and also erases the block's verified mark (`node_context.cpp:4641-4659`). `ProduceBundleUpTo` verifies only the highest folded aggregate of a drive (4902-4924), so every intermediate height H-1 that becomes the next fold's parent is, from the node's view, unverified. The existing issue `producer-commit-stores-unverified-aggregate-counted-as-coverage` covers the storage and counting side. This issue covers what happens when those bytes are used as the next fold's input.

The driver then handles a bad `prev_agg` as follows:
- **Undecodable** (truncated or bit-rotted file): `specie_fold_prove_bundle` maps `decode_aggregate` failure to the BundleDecode rc. `DriveToTarget` calls `Reconcile(H)`, which returns true once per distinct active block. The next `Assemble` reads the same bytes, and the second failure makes `Reconcile` return false, so the result is `DriveResult::Stalled` (producer_driver.cpp:86-89).
- **Decodable but not a valid aggregate for the parent** (for example a faulty fold output): `fold_stateless` fails on the PI welds (`agg_latest_roots` → `SRootMismatch`, rc 10) or in recursion (`ProveFailedDeterministic`, rc 15). `ClassifyFold` maps rc > 0 to Permanent, so the result is `DriveResult::Halted` (producer_driver.cpp:91-92).

No path erases the bad parent or re-requests it from peers:
- The gate's scan (`AggproofVerdict`) would re-verify and erase it, but only while gating a block in [k+1, k+6] where k is the parent's height. Once those blocks are connected they are latched and never re-gated.
- A valid aggregate from a peer for the same block is refused as `AGG_ALREADY_HELD`, because `VerifyStoreAggImpl` re-verifies the *held* bytes and returns on failure without replacing them (node_context.cpp:4519-4541).

## Attack Scenario and Steps
This is an environmental or local fault, not a remote attack:
1. A producer node (`-prove`) folds heights k-1 and k in one drive. The fold for k-1 emits bytes that do not verify. Causes include a prover fault or a resource failure that truncates output. The checked-in VK/profile mismatch for the recursion-profile raise is known and was not pursued here. `CommitAggregate` stores the bytes, and `Cov()` counts them because `Has()` is true.
2. Assembling height k reads `prev_agg = agg(k-1)` from the store. The fold rejects it, and the producer latches `Halted` or `Stalled` at k.
3. Each later wake (`DriveProducer` on a new tip) re-reads the same bad parent and fails the same way. Local production stays stopped until an operator deletes the file or the gate happens to erase it.

**Attack Requirements and Assumptions:**
- A local fault that leaves non-verifying bytes in the store under an active-chain block's hash.
- The producer must be enabled. Pure validators do not fold.

## Impact on Users
Liveness only: production stops, and coverage depends on peers. No mixed-branch input reaches the fold. The parent is read by the hash of the anchored block's parent, and the fold's own welds bind `prev.R_latest` to the replica root and `prev.id_latest` to `header.hashPrev`. So no aggregate for the wrong block or branch can be produced or stored. Severity is Info: this is the "verified" half of the input contract, with no state-divergence consequence.

## Technical Details / Code Analysis
The branch-binding part of the argument holds. This was checked so the finding stays narrow:
- `Assemble` captures `anchor = ActiveBlockId(H)` once (line 93). Every later input is read by that hash or by its immutable ancestry: `ParentHashOf`, `GetConfirmedStateRootByHash`, the store `Read(parent_hash)`, `GetConfirmedPlacedEffectsByHash`, `GetConfirmedRingWitnessByHash`, `BlockWireByHash` and `GetConfirmedBridgeWitnessByHash`. The bridge path also root-checks against the parent's `bridgeRoot`.
- `anchor_after == anchor` is re-checked (line 139-141).
- `AssembleWitnessBundle` refuses (`BundleStale`) unless the trailing replica's root equals the parent's committed `stateRoot` (witness_emitter.cpp:372-386).

What is missing is a verified-ness check on the one input that comes from a store that can hold unverified bytes.

## Reproduction
None (no compiler here). To confirm:
- Under `-provemock` on regtest, after the producer has folded to height k-1, overwrite `<datadir>/aggregates/<hash(k-1)>.agg` with truncated bytes, then mine one block. Expect `m_producer_failed_height == k` with `Stalled`, and expect it to persist across further blocks.
- Repeat with a decodable but wrong aggregate, for example the aggregate of a sibling block, and expect `Halted`.

## Recommendations
In `Assemble`, before using `prev_agg`, require that the parent is in `m_agg_verified_ancestors`, or verify the bytes with `VerifyAggregateForAncestor(parent)` (this can be off-lock using `DeriveAggVerifyInputs`). If verification fails with a positive rc, erase the file (`EraseProvablyBadAggregateAt`), which bumps the gap epoch so `Cov()` drops back to H-2 and the producer re-folds the parent. Treat a transient rc as a retry. Alternatively, verify every folded aggregate in `ProduceBundleUpTo` before it can become a parent, which also closes the related issue.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
