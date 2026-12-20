# History receipts are checked against a root taken from the same in-memory archive, so their authenticity rests on an unchecked "archive is one ancestry" invariant

**Severity**: Info
**Impact**: No wrong receipt is reachable in the shipped node today. The check that is described as binding a receipt to an "independently established, header-rebuilt root" compares the archive with itself and can never fail. What actually authenticates a receipt is that every leaf of the in-memory archive is the ancestry of its last leaf, and only the private `Drive` dispatcher keeps that true. A future caller of the public `HistoryService::OnConnect`/`OnReorg` entry points, or any archive drift, would produce receipts that prove a block from another branch is an ancestor of the named tip, and the node's own check would not notice when no aggregate is stored for the tip.
**Validation Status**: Plausible
**Location**: `node/src/node/history_service.hpp` (`ServeProofAtTip` 117-145, `ServeProof` 92-114, public `OnConnect`/`OnReorg` 73-81, `Drive` 50-65, `ExtendsCompletedLocked`/`FindForkLocked` 181-208); `node/src/node/history_accumulator.hpp` (header comment 9-13, `OnConnect` 78-106, `BuildReceipt` 149-153, `AuthenticatedRootAt` 159-166); `node/src/node/history_archive.hpp` (`BuildReceipt` 165-197); `node/src/rpc/node_rpc.cpp` (`gethistoryproof` 3311-3431)
**Found by agent:** sub-property-auditor, batch = security-properties.md#light-client-served-state-matches-the-active-chain (B: history-receipts-against-header-rebuilt-roots)
**Violates security property:** `security-properties.md#light-client-served-state-matches-the-active-chain/history-receipts-against-header-rebuilt-roots`. The claim holds today, but only through construction discipline and not through the check that is named after it. This is a verification gap.
**In scope of audit?** Yes. The property paragraph covers "any caches or indexes served to light clients" and requires agreement to be checked against the authoritative value. The sub-property names exactly this binding.

## Description

The sub-property says receipts are built "against an independently established root derived from the header ancestry". The code and its comments describe two separate objects, archive nodes and a header-rebuilt root, that are compared before a receipt is served:

```
// node/src/node/history_accumulator.hpp:9-13
//   * Receipt roots. BuildReceipt checks the stored archive nodes against the caller-supplied
//     root (the header-rebuilt archive root in ServeProofAtTip). A store-loaded root is never
//     substituted. ...
```

In fact both sides of the comparison come from the same `m_archive` at the same count:

```
// node/src/node/history_service.hpp:132-135 (ServeProofAtTip; ServeProof 101-104 is identical)
    const auto anchor = m_adapter.AuthenticatedRootAt(count);        // m_archive.FrontierAt(count)->root()
    if (!anchor) return std::nullopt;
    const auto rc = m_adapter.BuildReceipt(height, count, *anchor);   // m_archive.BuildReceipt(...)

// node/src/node/history_accumulator.hpp:159-166
  std::optional<W12> AuthenticatedRootAt(uint64_t count) const {
    if (!m_ready) return std::nullopt;
    const auto f = m_archive.FrontierAt(count);
    ...
    return f->root();
  }

// node/src/node/history_archive.hpp:165-175
  std::optional<HistoryReceipt> BuildReceipt(uint64_t h, uint64_t count, const W12& expected_root) const {
    ...
    const auto fo = FrontierAt(count);
    ...
    if (f.root() != expected_root)     // same archive, same count: always equal
      return std::nullopt;
```

`f.root() != expected_root` compares `m_archive.FrontierAt(count).root()` with itself, so it can never fail. The later `verify_leaf_at` self-check (archive.hpp:194) also uses only archive nodes. In AUDIT-GUIDE §8 terms, the set {archive nodes, expected_root} is not tied to any authoritative value by this check.

The only node-side binding to the requested tip is in `ServeProofAtTip` (history_service.hpp:127-131): the leaf at `count-1` must equal `hist_leaf(want_tip_id)`. That checks the **last** leaf only. The leaves below it are trusted to be the tip's ancestors because of an invariant nothing checks:

> (I) every prefix of `m_archive` is the header ancestry of its last leaf.

(I) holds in the shipped node because of how the archive is built:
- `Recover` rebuilds it from the captured ancestry and never loads it from the store (accumulator.hpp:43-75; the store is only compared, via `StoredPrefixMatches`).
- `Drive` picks `OnConnect` only when the leaf at `C-1` equals the target's id at `C-1` (`ExtendsCompletedLocked`). Otherwise it picks `OnReorg` from `FindForkLocked`, the highest `h` whose leaf at `h-1` matches the target. In both cases the retained prefix is the target's ancestry up to that point, and the appended ids come from the target.
- Every failed mutation clears `m_ready` first, so a half-updated archive is never served.

But (I) is not enforced where receipts are served, and the class exposes public entry points that bypass the dispatcher:

```
// node/src/node/history_service.hpp:72-81
  bool OnConnect(const HistoryAncestry& anc, ...) { ... m_adapter.OnConnect(cancel); ... }
  bool OnReorg(const HistoryAncestry& anc, uint64_t fork_count, ...) { ... m_adapter.OnReorg(fork_count, cancel); ... }
```

`HistoryAccumulator::OnConnect` (accumulator.hpp:78-106) appends the ids for `[archive.Count(), anc.Count())` from whatever ancestry it is given. It does not check that the archive's last leaf is an ancestor of that ancestry. Called with a branch that forked below the archive's tip, it produces an archive whose prefix is branch X and whose suffix is branch Y. `ServeProofAtTip(h, count, tip_Y)` then passes the last-leaf check and serves, for a height `h` between the fork and the old count, a path proving that branch X's block is the ancestor of `tip_Y` at `h`. The vacuous root check passes. Today only unit tests call these entry points (`node/test/unit/node/history_service_tests.cpp`); production calls only `Drive` (node_context.cpp:4775).

## Attack Scenario and Steps

No adversary-driven path exists in the shipped node. The gap is that the named check does nothing, so the guarantee depends on:
1. Every production caller using `Drive`, never the public `OnConnect`/`OnReorg` with a caller-chosen ancestry or fork count. This is true today.
2. The in-memory archive never drifting from what (I) says, for example through a defect in a future incremental path or a refactor of `FindForkLocked`. No runtime check would detect drift.

If either fails, the result is:
- `gethistoryproof <h> <tip_id>` with an explicit tip for which this node holds **no aggregate** returns the wrong-branch receipt. It is checked by nothing: the aggregate frontier check at node_rpc.cpp:3403-3418 runs only when `agg_avail && verifier`.
- With the default tip (`LatestAggregateTip`), or with an explicit tip that has a stored aggregate, the RPC's `VerifyHistoryReceiptForTip` check would catch it and return an error. That is the only real binding to a header-derived value, and it is optional by design (`agg_available=false` receipts are served).

**Attack Requirements and Assumptions:**
- No attacker access is needed beyond calling the RPC. The faulty state needs a code change or a defect that breaks (I).
- Realistic only as a regression hazard. The comments state an independence that does not exist, which makes such a regression more likely to pass review.

## Impact on Users

None today. A regression would let the node serve history receipts that place another branch's block in the named tip's ancestry, without the node's own check noticing whenever the aggregate check does not run. A client that verifies the receipt against a verified aggregate (as `def:histproof` requires) would reject it, so the effect is wrong-but-detectable answers, not forged history.

## Technical Details / Code Analysis

Where the real authentication happens:
- Construction: the RAM archive is only ever (a) rebuilt from `CBlockIndexAncestry` ids (`node_context.cpp:4735-4750`, `GetAncestor(h)->GetBlockHash()` on one captured `CBlockIndex*`), or (b) truncated and extended under the `Drive` selection rule. It is never loaded from `HistoryStore`: `HistoryArchive::LoadFromNodes` has no production caller.
- Optional external check: `VerifyHistoryReceiptForTip` (node_context.cpp:5238-5281) re-derives the tip header, height, cum_work and genesis inputs from the block index under `cs_main`. It reads the stored aggregate and calls `specie_verify_history_receipt`. That function verifies the aggregate proof against those inputs (`prover/fold/specie-fold/src/abi.rs:250-285`, `verify_aggregate_impl`) and then the receipt against the proof's public inputs. This check is independent of the archive.

What is named a check but is not one:
- `HistoryArchive::BuildReceipt`'s `expected_root` comparison, whenever the root comes from `AuthenticatedRootAt` of the same archive. Every production path does this: `ServeProof` (unused in production) and `ServeProofAtTip`, used by `gethistoryproof` and `VerifyServedHistoryReceipt`.

Fault injection that would confirm the dependence (unit-level, no adversary): in `history_service_tests`, drive the service to tip `X100` on branch X. Call the public `svc.OnConnect(ancY)` with a branch Y that forked at 90 and has 110 blocks. Then call `ServeProofAtTip(95, 111, idY110)`. Expected: it returns a receipt whose leaf at 95 is X's block. Compare with `Drive(ancY)`, which takes the `OnReorg(91)` path and yields Y's block.

## Reproduction

None. No compiler or test harness is available in this container. The unit-level scenario above would exercise the real `HistoryService`/`HistoryAccumulator` code.

## Recommendations

- Make `ServeProofAtTip` bind the whole path, not just the last leaf. Pass in an `expected_root` computed outside the archive, for example `FrontierRootOfAncestry`'s replay root for the tip, or the root recorded at the last successful `Drive` for the captured ancestry. Alternatively, check that the archive's leaf at `h` equals `hist_leaf` of the tip's ancestor id at `h`, read from the block index under `cs_main`. This costs O(1) per receipt.
- Make `HistoryService::OnConnect`/`OnReorg` private or test-only (`SPECIE_TEST_SEAMS`). Or have `HistoryAccumulator::OnConnect` refuse unless `LeafAt(prev_count-1)` equals `hist_leaf(id_at(prev_count-1))`.
- Correct the comment at `history_accumulator.hpp:9-13`. The root passed in `ServeProofAtTip` is not independent of the archive nodes.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
