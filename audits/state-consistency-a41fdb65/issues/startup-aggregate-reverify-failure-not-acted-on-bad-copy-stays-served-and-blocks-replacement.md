# Startup aggregate re-verification detects a non-verifying stored aggregate but leaves it in place, so it is served first, counted as coverage, and blocks a valid replacement

**Severity**: Info
**Impact**: If the newest stored aggregate on the active chain fails verification at startup (for example a torn or bit-rotted file after power loss, or an unverified producer commit), the node logs this and moves on but keeps the file. It then relays that aggregate to every peer that sends `GETAGGTIP`, returns it from `getaggregatebytes` and the light `/aggregate` endpoint, counts it in `CoverageHeight`, and turns away a peer's valid aggregate for the same block as "already held". This lasts until a later coverage-gate scan happens to reach and erase the file.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp`: `Startup` aggregate restore (782-800), `ActiveAggregate` (4414-4436), `ActiveAggregateBytes` (4333-4358), `CoverageHeight` (4448-4471), `AggproofVerdict` (4217-4294, the sibling that does erase), `EraseProvablyBadAggregateAt` (4623-4635), `VerifyStoreAggImpl` held-bytes path (4515-4545); `node/src/p2p/net_processing.cpp` GETAGGTIP handler (3335-3357); `node/src/chainstate/aggregate_store.cpp` `Read` (85-99)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#fail-closed-detection-default-config/detection-precedes-reliance` (label A)
**Violates security property:** `security-properties.md#fail-closed-detection-default-config/detection-precedes-reliance` (also `#coverage-cursors-and-aggregate-storage/only-verified-aggregates-stored-and-adopted` and `#light-client-served-state-matches-the-active-chain/serve-only-the-active-aggregate`)
**In scope of audit?** Yes. The property lists "the coverage cursors and stored aggregates" and "caches or indexes served to light clients" as derived state. Detection counts only if it runs before the state is served or relied on. The environment (crash, power loss, IO faults) is in the adversary set.

## Description

At startup the node re-authenticates the reloaded aggregate store. It walks back from the active tip and verifies each stored aggregate against header-derived inputs. It adopts the first one that verifies:

```cpp
// node/src/node/node_context.cpp:782-800
  if (m_agg_store && m_chainstate) {
    std::vector<uint8_t> agg;
    const ::CBlockIndex* idx = m_chainstate->ActiveTip();
    for (int steps = 0; idx && steps < kServeWalkLimit; idx = idx->pprev, ++steps) {
      if (!m_agg_store->Read(idx->GetBlockHash(), agg))
        continue;
      const int32_t rc = VerifyAggregateForAncestor(idx, agg);
      if (rc == 0) {
        m_agg_verified_ancestors.insert(idx);
        m_agg_active = idx;
        LOG_INFO("aggproof: restored agg_active from disk at height {} (verified)", idx->nHeight);
        break;
      }
      LOG_WARN("aggproof: stored aggregate at height {} did NOT verify on restart (rc={}) — trying an "
               "older one",
               idx->nHeight,
               rc);
    }
  }
```

A negative verdict, including a definite one (`rc > 0` and not `VK_UNAVAILABLE`), is only logged. The file stays in the store and nothing records the verdict. In the sibling path that checks the same stored bytes, the consensus coverage gate `AggproofVerdict`, the same verdict erases the file:

```cpp
// node/src/node/node_context.cpp:4262-4279
    const int32_t rc = VerifyAggregateForAncestor(cand, agg);
    if (rc == 0) { ... return v; }
    if (rc < 0 || rc == specie::consensus::fold::VK_UNAVAILABLE) { ... return v; }
    if (erase_bad)
      EraseProvablyBadAggregateAt(cand);
```

Every serving and counting path reads the store by presence alone, walking back from the active tip, and does not consult `m_agg_verified_ancestors`:

```cpp
// node/src/node/node_context.cpp:4426-4431  (ActiveAggregate: P2P GETAGGTIP)
  for (int steps = 0; idx && steps < kServeWalkLimit; idx = idx->pprev, ++steps) {
    if (m_agg_store->Read(idx->GetBlockHash(), out)) {
      ancestor = idx->GetBlockHash();
      return true;
    }
  }
```

```cpp
// node/src/node/node_context.cpp:4460-4465  (CoverageHeight: used by ActiveAggregateBytes, BranchCoverage, status)
  for (int steps = 0; idx && steps < kServeWalkLimit; idx = idx->pprev, ++steps) {
    if (m_agg_store->Has(idx->GetBlockHash())) {
      result = idx->nHeight;
      break;
    }
  }
```

Both walks start from the same tip as the restore loop. So whenever the restore loop logs "did NOT verify", the aggregate that `GETAGGTIP`, `getaggregatebytes` and light `/aggregate` serve is exactly that non-verifying file, and `CoverageHeight` reports its height. `AggregateStore::Read` (`aggregate_store.cpp:85-99`) checks only the size against `MAX_AGG_SIZE`. There is no checksum, so a zero-length, truncated or bit-flipped file reads back successfully.

The bad copy also cannot be replaced from the network. When a peer later relays a valid aggregate for the same ancestor, `VerifyStoreAggImpl` sees `HasAggregate(ancestor)` and re-verifies the held bytes instead of the offered ones. On failure it returns `AGG_ALREADY_HELD` and drops the peer's copy (`node_context.cpp:4518-4545`). The file is removed only when `AggproofVerdict(…, erase_bad=true)` scans that height. That happens only when a block N is being gated with `CoverageForBranch(N) < N − AGG_LAG` and the bad ancestor lies in `[N − AGG_LAG, N − 1]`. While the older verified aggregate restored into `m_agg_active` still satisfies the gate, `AggproofVerdict` returns early at line 4237 and never reaches the bad file.

The detection exists and runs before serving starts: `Startup` returns before `PeerStack::Start` and `StartNodeRpcServer` (`init.cpp:538, 591, 609`). Its outcome, however, reaches only `m_agg_active`. The served answer, the presence-based coverage counter and the replacement path all still rely on the store copy that just failed.

## Attack Scenario and Steps

No attacker is needed; this is an environment fault.
1. A node holds a verified aggregate `A1` at height h1 and later stores `A2` at h2 > h1, through peer relay (verified) or its own producer (`CommitAggregate`, unverified; filed separately).
2. Power is lost while `A2` is being written. The directory entry survives but the contents are torn, which the separate issue `aggregate-store-write-reports-durable-before-directory-entry-is-committed` makes possible. Alternatively, the file bit-rots later.
3. On restart, the restore loop reads `A2`, gets `rc > 0`, logs "did NOT verify on restart", then verifies `A1` and sets `m_agg_active = A1`. `A2` stays on disk.
4. Peers send `GETAGGTIP`. `ActiveAggregate` returns `A2`'s bytes keyed by h2's hash. A light client calling `/light/aggregate` gets `A2` labelled height h2. `getaggproofinfo` and `getaggregatebytes` report coverage h2.
5. A peer relays a valid `A2'` for h2. `VerifyStoreAggImpl` re-verifies the held torn bytes, fails, and returns `AGG_ALREADY_HELD`. `A2'` is discarded.
6. The state persists until the chain advances far enough that a gated block's coverage window excludes h1 and includes h2, and the gate erases `A2`.

**Attack Requirements and Assumptions:**
- Needs only a crash or storage fault, or an unverified producer commit, that leaves a non-verifying aggregate as the newest stored one on the active chain.
- Consensus is not affected. Peers and light clients verify aggregates themselves, and the node's own coverage gate re-verifies anything not in `m_agg_verified_ancestors`.

## Impact on Users

- Light clients and peers asking this node for the active aggregate receive one that does not verify. They must fall back to another source, and a correct light client does. A light-client deployment that relies on one node's `/light/aggregate` cannot progress.
- The node reports coverage h2 (`CoverageHeight`, status RPCs) that it cannot justify, and it refuses a valid copy of the same aggregate. Aggregate propagation through this node stalls for that height.
- No derived consensus state diverges, so this is Info. The finding is about ordering: a reload-authentication verdict exists but is not applied to the consumers that rely on the store, against the item's requirement that "reloaded-store authentication complete before the checked state feeds ... a served answer".

## Technical Details / Code Analysis

Ordering of checks and consumers for the reloaded aggregate store:

| Step | Code | What it relies on |
|---|---|---|
| Reload authentication | `Startup` 782-800 | verifies; on failure logs only |
| Serving starts | `init.cpp:591` (P2P), `:609` (RPC) | after `Startup` |
| P2P `GETAGGTIP` | `net_processing.cpp:3349` → `ActiveAggregate` | newest stored file, unverified |
| RPC / light `/aggregate` | `node_rpc.cpp:420` → `ActiveAggregateBytes` → `CoverageHeight` | newest stored file by presence, re-read from disk |
| Coverage counter | `CoverageHeight`, `BranchCoverage` 4131-4140 | presence |
| Peer replacement | `VerifyStoreAggImpl` 4518-4545 | refuses when held bytes fail |
| Erase | `AggproofVerdict` 4278-4279 only | reached only when the gate scans that height |

Compare siblings (`docs/AUDIT-GUIDE.md` §10): `AggproofVerdict` and the startup restore verify the same stored bytes against the same `VerifyAggregateForAncestor` inputs. Only the gate acts on a definite failure.

## Reproduction

None (no build tools in this container). Suggested test in `node_context_tests` (regtest, `-verifymock` or a stub verifier that rejects one specific byte string):
1. Mine past `AGG_LAG`. Store a verifying aggregate at h1 and a "bad" aggregate (bytes the stub rejects with `rc > 0`) at h2 > h1 on the active chain.
2. Restart the node. Check that the log shows "did NOT verify on restart" for h2 and "restored agg_active ... h1".
3. Assert that `ActiveAggregate(ancestor, bytes)` returns h2's hash and the bad bytes, that `CoverageHeight() == h2`, and that `VerifyAndStoreAggregate(h2, good_bytes)` returns `AGG_ALREADY_HELD` while the file still holds the bad bytes.
4. Expected after a fix: the h2 file is erased at startup, or at least excluded from serving and counting, and the good bytes are accepted.

## Recommendations

In the startup restore loop, handle a definite verification failure (`rc > 0 && rc != VK_UNAVAILABLE`) the same way `AggproofVerdict` does by calling `EraseProvablyBadAggregateAt(idx)`. Then the served aggregate, `CoverageHeight` and the peer-replacement path all agree with the verdict. Separately, consider making `ActiveAggregate`/`ActiveAggregateBytes` serve only ancestors in `m_agg_verified_ancestors`, and making `VerifyStoreAggImpl` replace held bytes that fail verification with a verified peer copy instead of refusing it.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
