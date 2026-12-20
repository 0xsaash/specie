# The producer stores daemon output unverified and uses unverified store bytes as the next fold's predecessor

**Severity**: Info
**Impact**: No node accepts a false aggregate through this path, because the fold verifies its predecessor in-circuit and the node re-verifies before it counts coverage. What breaks is the node rule that an aggregate is stored or used as a fold input only after native verification (`FOLD-PRODUCER-STATE-MACHINE.md` §1b and §4). A bad daemon output, or a stored entry that failed re-verification at restart, becomes `prev_agg` for every later fold. The producer then folds and stores a run of aggregates that can never verify. Because `Cov()` counts store presence, it never re-folds the bad height, so a node relying on its own prover stalls at the gate.
**Validation Status**: Plausible
**Location**: `node/src/consensus/fold/producer_driver.cpp:62-77` (`DriveToTarget`: `Fold` then `env.Commit`, no verify); `node/src/node/node_producer_env.hpp:55-77` (`Cov`, store presence), `:108-113` (`Assemble`: `prev_agg` = raw `store->Read(parent_hash)`), `:158-166` (`Commit` → `CommitAggregate`); `node/src/node/node_context.cpp:4637-4662` (`CommitAggregate` writes with no verification and clears the verified flag), `:4884-4925` (`ProduceBundleUpTo`: verifies only the top height, after commit), `:783-800` (startup restore logs and keeps stored aggregates that fail re-verification); `prover/fold/specie-fold/src/abi.rs:637-646` (`specie_fold_prove_bundle`: `prev_agg` is decoded, not verified natively).
**Found by agent:** sub-property-auditor, batch = security-properties.md#verifier-input-handling-and-node-acceptance/node-acceptance-gating-on-verified-aggregates (with #external-aggregate-verifier-binding and #check-use-identity-across-copies)
**Violates security property:** `security-properties.md#verifier-input-handling-and-node-acceptance/node-acceptance-gating-on-verified-aggregates` ("an aggregate ... used as a fold input only on the basis of an aggregate that passed full verification"), also `.../external-aggregate-verifier-binding/prover-daemon-client-verification` ("verifies daemon-produced aggregates under the full set of checks before storing them")
**In scope of audit?** Yes. The scope covers the prover-daemon client as a verifier of untrusted output, and the property paragraph names "used as the next fold's predecessor" as a use of accepted aggregates. Failure modes `failure-modes.md` lines 406-407 describe exactly this pattern.

## Description

`FOLD-PRODUCER-STATE-MACHINE.md` §1b (spec-statements `#fpsm-verified-only`) says: "An aggregate is verified if it was checked by the fold verifier before being stored, either by the peer-relay path (`VerifyAndStoreAggregate`) or by the producer's own produce-time verify. The node MUST treat only stored, verified aggregates as coverage or as a fold input, and MUST NOT store or fold on an unverified aggregate." §4 (`#fpsm-fold-inputs`) says `prev_agg` is "taken only from the aggregate store (§1b)" and "The node MUST NOT supply un-vetted bytes from any other source."

The code does not follow that order:

1. `DriveToTarget` calls `fold.Fold(...)`. On success it calls `env.Commit(H, block_wire, agg)` straight away. `NodeProducerEnv::Commit` calls `NodeContext::CommitAggregate`, which writes the bytes to the store with no verification. It even clears `m_agg_verified_ancestors` for that block, which confirms that the entry is unverified.
2. Native verification happens only later, in `ProduceBundleUpTo`. It covers only the highest height of the batch (`top_verified`), and only after every height has been committed. A failed `top_verified` does not erase anything.
3. The next fold's predecessor is `NodeProducerEnv::Assemble`'s `store->Read(parent_hash, prev_agg)`. These are raw store bytes, with no verified-flag check and no re-verification. `specie_fold_prove_bundle` only decodes them (`prover.decode_aggregate`).
4. `NodeProducerEnv::Cov()` is the contiguous run of `store->Has(id)` along the active chain. So an unverified or failed entry counts as "covered" for the producer and is never re-folded.
5. At startup, stored aggregates that fail `VerifyAggregateForAncestor` are logged and kept ("trying an older one"), so they also feed steps 3 and 4.

The sibling issue `aggregate-serving-selects-by-store-presence-not-verification` covers serving and relaying these same unverified store entries. This issue covers the remaining consumer, the fold input, and the store-before-verify order that the spec forbids.

## Attack Scenario and Steps

There is no false-acceptance attack, and none is claimed. The steps below lead to a stall:

1. A node runs `-prove` with its owned `specie-proverd`. The daemon returns bytes for height H that do not verify against the node's chain. The cause could be a daemon defect, a cache or circuit mismatch that still passes the VK-digest preflight, or a stale entry from before a VK change (the pending rebake is an example: on restart every stored aggregate fails re-verification and stays in the store).
2. `CommitAggregate` stores them. `Cov()` advances past H.
3. For H+1, `Assemble` reads the bad bytes as `prev_agg`. The fold verifies the predecessor in-circuit, so the H+1 proof cannot verify either. It is still committed, because nothing checks it before commit.
4. `ProduceBundleUpTo`'s `top_verified` is false on every round, so `m_agg_active` never advances from the producer's own output. A miner that depends on its own prover is stuck at the `AGG_LAG` gate until a peer supplies a valid aggregate. Even then, `VerifyStoreAggImpl` takes the already-held path: it re-verifies the held bad bytes, not the peer's, and returns `AGG_ALREADY_HELD`, so the peer's valid aggregate for that ancestor is not stored either.

**Attack Requirements and Assumptions:**
- The local daemon must emit bad bytes, or the store must hold entries that fail re-verification (a VK change is enough). A remote attacker cannot cause this directly.
- Soundness is unaffected. The in-circuit predecessor verification under the pinned cyclic VK and parent-link weld means a bad `prev_agg` can only make proving fail, never yield a verifying false aggregate. The gate (`AggproofVerdict`) re-verifies stored bytes whose verified flag is absent.

## Impact on Users

No false acceptance. The node departs from its own normative rule (store and fold only verified aggregates), and a solo-proving node can stall instead of recovering by re-folding or erasing the bad entry. This is recorded as Info. It is evidence that "fold input is verified" holds only by accident, through the circuit's own predecessor check, and not through the node-side mechanism the spec prescribes.

## Technical Details / Code Analysis

`node/src/consensus/fold/producer_driver.cpp:62-77`, commit with no verify:
```cpp
      const int32_t rc = fold.Fold(prev_agg, block_wire, witness_bundle, agg);
      ...
      switch (ClassifyFold(rc)) {
      case FoldDisposition::Success: {
        bool written = false;
        for (int w = 0; w <= max_reissue; ++w) {
          if (env.Commit(H, block_wire, agg)) {
```

`node/src/node/node_producer_env.hpp:109-113`, `prev_agg` taken from the store with no verified-flag check:
```cpp
    if (H > 1) {
      specie::chainstate::AggregateStore* store = m_node.AggStore();
      if (store)
        (void)store->Read(parent_hash, prev_agg);
    }
```

`node/src/node/node_producer_env.hpp:68-70`, producer coverage is store presence:
```cpp
    while (m_node.ActiveBlockId(h + 1, id) && store->Has(id))
      ++h;
```

`node/src/node/node_context.cpp:4637-4662`, `CommitAggregate`: unverified write, verified flag cleared:
```cpp
    if (const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(id)) {
      m_agg_verified_ancestors.erase(idx);
  ...
  if (!m_agg_store->Write(id, agg))
```

`node/src/node/node_context.cpp:4917-4923`: only the top height is verified, after commit, and failure leaves the store untouched:
```cpp
    const bool top_verified = have_top && VerifyAggregateWithInputs(top_in, top_agg) == 0;
    LOCK(::cs_main);
    if (top_verified) {
      if (const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(top_folded_id)) {
        m_agg_verified_ancestors.insert(idx);
        NoteAggregateAdopted(idx);
```

`prover/fold/specie-fold/src/abi.rs:638-643`: the daemon only decodes the predecessor:
```rust
        let prev_proof = if prev_len == 0 {
            None
        } else {
            let prev_slice = unsafe { core::slice::from_raw_parts(prev_agg, prev_len) };
            Some(prover.decode_aggregate(prev_slice).map_err(|_| decode_rc)?)
        };
```

## Reproduction

Not run (no toolchain in this container). A functional test would confirm it:
1. Regtest `-prove` with an `IStatelessFold` stub whose `Fold` returns, for one height H > AGG_LAG, an aggregate that verifies for a different header (or random bytes of valid framing), and real folds otherwise.
2. Observe that the store holds H, that `Cov()` passes H, and that the next `Fold` receives H's bytes as `prev_agg` (instrument the stub).
3. Observe that `getaggproofinfo` never shows `m_agg_active` past H-1 from the producer, and that a peer's valid aggregate for H is answered with `AGG_ALREADY_HELD` and not stored.
Variant: store a valid aggregate, restart with a different pinned VK (or flip a byte of the stored file), and check that the producer folds on it.

## Recommendations

- Verify each produced aggregate with `DeriveAggVerifyInputs` before `CommitAggregate`, or have `Commit` verify and refuse to write on failure (as the spec's "produce-time verify" implies).
- In `Assemble`, use `prev_agg` only if `m_agg_verified_ancestors` holds the parent, or re-verify it; otherwise treat the height as uncovered.
- Make `Cov()` count only verified entries, and erase or quarantine entries that fail re-verification at startup and on `top_verified == false`.
- In `VerifyStoreAggImpl`'s already-held path, when the held bytes fail re-verification, verify and store the peer's bytes in their place.

## Validation Information

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
