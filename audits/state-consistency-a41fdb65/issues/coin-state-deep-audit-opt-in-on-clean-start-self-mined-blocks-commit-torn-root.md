# Deep coin-state audit is opt-in on an in-sync start; a torn tree is relied on, and self-mined blocks commit its root unchecked

**Severity**: Low
**Impact**: A coin-state store whose stored root matches the committed tip but whose internal nodes or commitment map are torn is accepted on a default start. The node then serves from it and mines on it, and a block it mines over the torn subtree passes its own root check and becomes the active tip, while every honest node rejects it.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp:521-548` (startup consistency gate), `node/src/node/init.cpp:181,333` (`-checkstatedb`), `node/consensus/indexed_engine_inc.hpp:470-509` (cheap vs deep check), `node/src/node/node_context.cpp:5515-5576` (template state-root projection on the live engine)
**Found by agent:** sub-property-auditor, batch = security-properties.md#fail-closed-detection-default-config
**Violates security property:** `security-properties.md#fail-closed-detection-default-config/opt-in-checks-are-not-the-only-detection`
**In scope of audit?** Yes

## Description

After `RecoverCoinState`, startup runs `m_state->CheckConsistency(deep)`. `deep` is true only when recovery repaired the store (`REPAIRED_AHEAD` / `REPAIRED_BEHIND`), when `-checkstatedb` is given, or when `SPECIE_CHECKSTATEDB` is set. On the normal in-sync path a default node runs only the cheap check. That check confirms the high-water key exists, free indices are below the high-water and the hole set is canonical. It does not re-derive any node hash, compare the commitment-to-index map with the tree leaves, or check slot occupancy.

The node's own help text says this deep audit is "the only check that catches a lying device's silent internal-node corruption". The property paragraph states that a check which runs only under an opt-in flag does not satisfy the fail-closed clause. The in-sync classification looks only at the stored root metadata against the tip pointer, so it does not rule out torn internals. A store can be in sync by root while internally torn. Examples are power loss on a device that reorders or drops writes, a stale-but-checksum-valid SST block, or any defect that leaves the metadata root right and an internal node wrong. That is listed failure mode "Lying or reordering storage ... in-sync by root comparison but internally torn, and no deep check runs on that path".

On the default path, detection is lazy. It happens only when a received block's transition touches the torn subtree, fails root comparison, and reaches `OurStateProvenSoundBeforeCondemn`. Two paths rely on the torn state before that:

1. **Self-mined blocks.** Template assembly projects the new `stateRoot` by applying the block to the live engine and reverting it (`node_context.cpp:5515-5576`). It reads the same stored sibling nodes the connect path will read. A block mined over the torn subtree therefore carries a header `stateRoot` computed from the wrong siblings. On connect, the same engine reproduces exactly that root, the root comparison passes, and the block is committed as the active tip. No honest node reproduces that root. The node now builds on a block no replay of the chain accepts, and it does not detect this unless a later received block triggers a condemnation path.
2. **Serving and admission.** Membership lookups and mempool admission read the torn commitment map or tree before any block exposes the fault.

## Attack Scenario and Steps

1. Environment fault: a mining node on a write-reordering device loses power. After restart the coin-state metadata root equals the committed tip, so `RecoverCoinState` reports in sync, but an internal node or a `K` map entry holds stale content that passes LevelDB's checksum.
2. Default config: no `-checkstatedb`. Startup runs the cheap check only, which passes. The node starts serving and mining.
3. The miner builds a template whose transactions or coinbase placements touch a leaf under the stale sibling. `NodeContext::ProjectPlacedStateRoot` computes root R' ≠ the true replay root and writes it into the header.
4. The miner finds PoW and submits the block. `OnConnect` computes R', which equals the header, and commits. The block becomes the active tip and is relayed. Peers reject it for state-root mismatch.
5. The node keeps mining on its private branch until a received block happens to trip a condemnation path. While the memo in `coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn` is set, that check is skipped too.

**Attack Requirements and Assumptions:**
- No remote attacker is needed. This is an environmental fault (a lying or reordering storage device, a stale-but-valid block), which is in the adversary set.
- LevelDB `verify_checksums`/`paranoid_checks` are on (`consensus/state_engine.hpp:298-520`), so random corruption raises a fault instead. The residual case is well-formed stale content. That makes it rare, but it is the case the developers name as only detectable by the deep audit.

## Impact on Users

A miner on unreliable storage silently forks itself off. It wastes work and serves a tip, confirmations and membership answers that diverge from the replay of the active chain, with nothing telling the operator that local state is at fault. Validators that do not mine are hit only by the serving and admission effects until a received block exposes the corruption.

## Technical Details / Code Analysis

`node/src/node/node_context.cpp:521-527`:

```cpp
  if (rec != specie::chainstate::RecoveryResult::FRESH) {
    const bool unclean = (rec == specie::chainstate::RecoveryResult::REPAIRED_AHEAD ||
                          rec == specie::chainstate::RecoveryResult::REPAIRED_BEHIND);
    const bool deep = unclean || m_check_statedb || (std::getenv("SPECIE_CHECKSTATEDB") != nullptr);
    const auto cons = m_state->CheckConsistency(deep);
```

`node/src/node/init.cpp:181`: "-checkstatedb ... Run the DEEP O(live) coin-state fsck at startup (deep_audit: re-derives every SMT node hash, the only check that catches a lying device's silent internal-node corruption) ... Default: off."

`node/consensus/indexed_engine_inc.hpp:470-509`. The cheap check:

```cpp
  Consistency check_consistency() const {
    tree.store.guard();
    if (!tree.store.backend.kv_get("H"))
      return Consistency::MissingHighWater;
    for (uint64_t i : alloc.free)
      if (i >= alloc.h)
        return Consistency::FreeIndexOutOfRange;
    if (!alloc.holes_canonical())
      return Consistency::HoleSetNotCanonical;
    return Consistency::Ok;
  }
```

`MapCountMismatch`, `LiveSlotMarkedEmpty`, `MapTreeMismatch`, `TreeLeafMismatch` and `BadNodeHash` are produced only by `check_consistency_full`.

The template projection at `node_context.cpp:5519-5550` applies the candidate block to the live `m_state` (`ApplyPlaced`) and reverts it, checking only that the revert restores `expected_back = m_state->Root()`, the stored root. Nothing compares the projected root with an independent computation, so the connect-time root comparison (`BlockCommit::Connect`) checks the engine against itself for self-mined blocks.

## Reproduction

None (no build toolchain). A test that would confirm it: in a crash-matrix or unit test with `SPECIE_TEST_SEAMS`, stop a regtest node cleanly, rewrite one internal coin-state node value in LevelDB to a well-formed wrong hash (keeping the metadata root), and restart without `-checkstatedb`. Expected on current code: startup succeeds with "[cheap]", and `generatetoaddress` with a spend under that subtree commits a block that a second, clean node rejects for state-root mismatch. With `-checkstatedb` the first node refuses at startup with `BadNodeHash`.

## Recommendations

Make the default path close the gap without the flag. One option is to run the deep audit on every start that follows an unclean shutdown (a shutdown marker written last on clean stop), not only after a repair. Another is to run an incremental deep check in the background before mining or serving is enabled. Independently, for self-mined templates, compare the projected root with a recomputation over freshly read paths, or run the deep path check for touched subtrees, so the connect-time root comparison is not the engine checking itself.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
