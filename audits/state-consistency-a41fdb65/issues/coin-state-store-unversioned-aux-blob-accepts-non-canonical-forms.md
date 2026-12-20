# Coin-state store has no format marker, and its off-root aux blob accepts several encodings per value and is only structurally checked on a clean open

**Severity**: Info
**Impact**: A coin-state database written with a different aux layout or by a buggy writer, where the blob is well formed but semantically wrong, is reopened without refusal on a clean restart. The off-root allocator and commitment-to-index state, which no header commits to, can then differ from a replay with no default-configuration check catching it.
**Validation Status**: Plausible
**Location**: `node/consensus/state_engine.hpp:439-514` (`LdbBackend::bcommit`, `bopen`), `node/consensus/indexed_engine.hpp:100-186` (`deserialize_aux`, `reopen`, `check_consistency`), `node/src/node/node_context.cpp:522-526` (deep check only when unclean or opt-in), `node/src/storage/block_db.hpp:157-160` (the only format version, which covers BlockDB only)
**Found by agent:** sub-property-auditor, batch = security-properties.md#canonical-persisted-encodings
**Violates security property:** `security-properties.md#canonical-persisted-encodings/versioned-formats` (also `#canonical-persisted-encodings/decode-time-canonicity-and-range-checks`)
**In scope of audit?** Yes

## Description
The sub-property requires every persisted format to carry a version or format marker checked at open, and every persisted encoding to have exactly one accepted form per value. Only `BlockDB` has a format gate (`kFormatVersion = 1`, `CheckFormatVersion`). The coin-state LevelDB (`<datadir>/coinstate`) stores `n<id>` node records, `m/meta` and `a/aux`. None of these carries a version.

- `m/meta` (`bopen`): any non-zero first byte means "root present". The 1+id+hash layout is length-checked, but the presence byte has 255 accepted encodings, and with presence 0 the root-id bytes are not required to be zero.
- `a/aux` (`deserialize_aux`):
  - Free-bitmap bits at indices ≥ `h` are silently dropped (`if (idx < alloc.h) alloc.free.insert(idx)`), so the later `f >= h` check can never fire. Any `nbytes` value is accepted, including trailing zero bytes.
  - Map commitments are read as raw 32-bit limbs with no `< P` canonicity check.
  - Duplicate `(commitment, index)` pairs merge silently.
  - Nothing ties the free set or the map to the tree leaves on a clean open: `reopen()` runs only `check_consistency()`, which checks only `free < h`.
- The map-to-leaf and count checks (`check_consistency_full`) run at startup only when recovery repaired the store (`REPAIRED_AHEAD`/`REPAIRED_BEHIND`), under `-checkstatedb`, or under `SPECIE_CHECKSTATEDB` (`node_context.cpp:524-526`).

The coin-state root is authenticated against the committed tip's `stateRoot`. The aux state is off-root (high-water mark, free set, commitment→index map), so a well-formed but wrong aux blob is not detected on a clean restart. LevelDB block checksums (`paranoid_checks`, `verify_checksums`) cover random bit rot. The remaining exposure is a layout change or writer bug in another build, which no version gate refuses. The policy today is "bump BlockDB's version and tell the operator to delete all stores", which holds only by convention.

## Attack Scenario and Steps
No remote attacker. Environment or build scenario:
1. A build changes the aux layout, for example by adding the hole set or pending frees to the blob, or by widening indices, without bumping `BlockDB::kFormatVersion`. Alternatively, a writer bug emits a well-formed blob whose map disagrees with the tree.
2. The operator runs that build, or downgrades, on an existing datadir. BlockDB opens `Ok`. The coin-state reopen succeeds whenever the new blob happens to parse under the old layout, or the bug output is structurally valid.
3. The clean restart skips the deep check. The allocator then assigns slots, or resolves commitment→index lookups, from the misread state. The node rejects or builds blocks differently from a replaying node, for example by placing a create in a slot that is actually occupied. The next block's `stateRoot` mismatch fails the connect, possibly with the wrong blame.

**Attack Requirements and Assumptions:**
- Requires a build or layout change, or a writer bug, not a network adversary.
- A layout change usually alters the blob length, and the exact-length parse (`p != b.size()`) then refuses. So the realistic trigger is narrower than "any layout change".

## Impact on Users
Fragility only. The off-root state that drives placement is reloaded without a version marker or semantic check in the default configuration, so a future layout change can make a node diverge from replay without the open being refused.

## Technical Details / Code Analysis
`node/consensus/indexed_engine.hpp:126-134,149-160`:
```cpp
    for (uint64_t by = 0; by < nbytes; by++) {
      uint8_t byte = b[p++];
      for (int bit = 0; bit < 8; bit++)
        if (byte & (1u << bit)) {
          uint64_t idx = by * 8 + bit;
          if (idx < alloc.h)
            alloc.free.insert(idx);
        }
    }
    ...
    if (p != b.size())
      return false;
    if (alloc.h > LEDGER_CAPACITY)
      return false;
    for (uint64_t f : alloc.free)
      if (f >= alloc.h)          // unreachable: out-of-range bits were dropped above
        return false;
```
`node/consensus/indexed_engine.hpp:168-186`: `reopen()` runs `deserialize_aux` and then `check_consistency()`, which only re-checks `free < h`.
`node/consensus/state_engine.hpp:505-510`: `bool present = p[0] != 0;`, with no check that `p[0]` is 0 or 1, or that absent-root id bytes are zero.
`node/src/node/node_context.cpp:522-526`:
```cpp
    const bool unclean = (rec == ...REPAIRED_AHEAD || rec == ...REPAIRED_BEHIND);
    const bool deep = unclean || m_check_statedb || (std::getenv("SPECIE_CHECKSTATEDB") != nullptr);
    const auto cons = m_state->CheckConsistency(deep);
```

## Reproduction
None. To confirm: in a unit test, open a durable `CoinState`, apply a few blocks and checkpoint. Then use a raw LevelDB handle to rewrite `a/aux` with the map entry for one live commitment pointing to a different index below `h`, keeping the length unchanged. Reopen with `CheckConsistency(false)` and observe `Ok`. With `CheckConsistency(true)`, observe `MapTreeMismatch`.

## Recommendations
Add a format/version key to the coin-state database (and to the other unversioned stores: aggregates, frontierstate, history), checked at open the same way as BlockDB's. Make `deserialize_aux` reject out-of-range bitmap bits, non-minimal `nbytes`, non-canonical limbs and duplicate pairs. Require `p[0] ∈ {0,1}` in `m/meta`. Consider running the map-to-leaf check (or a cheap digest of the aux state stored with `m/meta`) on every open.

## Validation Information
