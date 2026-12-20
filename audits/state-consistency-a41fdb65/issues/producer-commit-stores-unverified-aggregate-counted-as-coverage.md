# The producer's CommitAggregate stores folded aggregates without verification, and store-presence coverage counters count them

**Severity**: Info
**Impact**: An aggregate the local fold producer emits is written to the aggregate store, overwriting any previously verified aggregate for that block, before it is verified. The producer cursor (`Cov`) and `CoverageHeight` treat its mere presence as coverage. A faulty fold (prover bug, VK/profile mismatch, corrupted output) is therefore counted, relayed, and kept until the consensus gate happens to re-verify and erase it. The gate itself stays sound.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` (`CommitAggregate` 4636-4662, `ProduceBundleUpTo` adoption and relay 4898-4945, `CoverageHeight` 4444-4470); `node/src/node/node_producer_env.hpp` (`Cov` 55-..., `Commit` 157-172)
**Found by agent:** sub-property-auditor, batch = security-properties.md#coverage-cursors-and-aggregate-storage (D)
**Violates security property:** `security-properties.md#coverage-cursors-and-aggregate-storage/only-verified-aggregates-stored-and-adopted`
**In scope of audit?** Yes

## Description
The sub-property says that an aggregate is stored or adopted only after verification against inputs derived from the node's own header view. The peer path (`VerifyStoreAggImpl`) follows this: verify, then write, then adopt. The local producer path does not:

1. `ProducerEnv::Commit` (`node_producer_env.hpp:157-165`) calls `NodeContext::CommitAggregate(id, agg)` with the freshly folded bytes.
2. `CommitAggregate` (`node_context.cpp:4636-4662`) erases `idx` from `m_agg_verified_ancestors`, steps `m_agg_active` back to the nearest verified ancestor if it was `idx`, clears `m_agg_acquiring` if it was `idx`, and then `m_agg_store->Write(id, agg)`. No verification happens. If a verified aggregate for `id` already existed, it is overwritten.
3. After `DriveToTarget`, `ProduceBundleUpTo` verifies only the top folded aggregate (4903-4924) before `NoteAggregateAdopted`. Intermediate folded aggregates are never verified on this path. Even when `top_verified` is false, the loop at 4929-4936 relays every folded aggregate (`RelayAgg`), and the following block runs `ReconsiderCoverage`/`ActivateBestChain`.
4. `Cov()` (producer cursor, `node_producer_env.hpp:55`) and `CoverageHeight()` (`node_context.cpp:4448`) count coverage using `m_agg_store->Has(...)`, which only checks that a file exists.

The consensus gate (`AggproofVerdict`) is not affected. It re-verifies any stored bytes not already in `m_agg_verified_ancestors` and erases provably bad ones (`EraseProvablyBadAggregateAt`). So no block is admitted on the strength of an unverified aggregate. The gap is in the "stored only after verification" half of the claim, and in coverage counters that use unverified presence.

## Attack Scenario and Steps
1. A local fault makes the producer emit an aggregate that fails verification. Examples: the known VK/profile mismatch for the raised recursion profile (23/59/62, recorded once here as known and not investigated), a prover bug, or a resource failure that truncates output.
2. `CommitAggregate` overwrites a previously valid, verified aggregate for the same block, and `m_agg_active` steps back.
3. `Cov()` reports the height as covered, so the producer does not refold it. The node relays the bad aggregate to peers, which reject it, possibly with misbehavior accounting depending on peer policy.
4. Coverage on the active branch regresses until the gate's re-verify erases the file (only when a block at N in [h+1, h+6] is gated) and the producer re-folds. If the new fold is also bad, this loops.

**Attack Requirements and Assumptions:**
- Requires a local producer fault. No remote adversary can inject bytes into this path, because the producer inputs are anchored and re-checked (`Assemble`, `witness_emitter.cpp:385`).
- Effects are bounded to coverage liveness and relay hygiene. Consensus admission remains verified.

## Impact on Users
On a producer node, a bad fold can replace a good stored aggregate and stall coverage and withheld-block admission. Peers receive invalid aggregates from an honest node, which may cost that node peer score. Status RPCs built on `CoverageHeight` overstate coverage.

## Technical Details / Code Analysis
`node/src/node/node_context.cpp:4636-4662`:
```cpp
bool NodeContext::CommitAggregate(const uint256& id, std::span<const uint8_t> agg) {
  ...
    if (const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(id)) {
      m_agg_verified_ancestors.erase(idx);
      if (m_agg_active == idx) { ... step back to a verified ancestor ... }
      if (m_agg_acquiring == idx)
        m_agg_acquiring = nullptr;
    }
  ...
  m_agg_store_epoch.fetch_add(1, std::memory_order_relaxed);
  if (!m_agg_store->Write(id, agg))
    return false;
```
`node/src/node/node_context.cpp:4917-4936`:
```cpp
    const bool top_verified = have_top && VerifyAggregateWithInputs(top_in, top_agg) == 0;
    LOCK(::cs_main);
    if (top_verified) { ... NoteAggregateAdopted(idx); }
    ...
    for (int64_t h = old_cov + 1; h <= new_cov; ++h) {
      ...
      RelayAgg(id);
```
`node/src/node/node_context.cpp:4448-4470`: `CoverageHeight` walks back from the tip using `m_agg_store->Has(...)`.

## Reproduction
None. To confirm: a node-level unit test with a stub fold client that returns a fixed invalid aggregate. Run `ProduceBundleUpTo` and assert that (a) the store holds the invalid bytes for the target id, overwriting a pre-seeded valid aggregate, (b) `Cov()` advanced, (c) `RelayAgg` was invoked for it, and (d) `m_agg_active` regressed.

## Recommendations
Verify each folded aggregate (or at least the one being written) before `CommitAggregate` writes it, and never overwrite an aggregate already in `m_agg_verified_ancestors` with unverified bytes. Relay only aggregates that passed verification. Count coverage in `Cov`/`CoverageHeight` from the verified set, not from file presence.

## Validation Information

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
