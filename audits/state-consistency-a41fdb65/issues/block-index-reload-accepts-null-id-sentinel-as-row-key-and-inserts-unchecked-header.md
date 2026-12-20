# Block-index reload compares the null-id sentinel against the row key and can insert a non-canonical header under the null id without a PoW check

**Severity**: Info
**Impact**: If a block-index row is ever stored under the all-zero key (`'b'` followed by 32 zero bytes), startup inserts a `CBlockIndex` keyed by `uint256()` for a header that never passed `CheckProofOfWork`. Its `nChainWork` comes from an unchecked `nBits`, and it can become the best header or a tip candidate, so best-header and candidate state differ from a replay of the active chain. Today no code path writes such a row, so this is a fragility in the "sentinels never enter state" argument, not a reachable attack.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/chain_persistence_graft.cpp` `RebuildBlockTreeFromSubstrate` 66-76 and 102-105, `ReloadFailedBlocks` 153-165; `node/src/chainstate/block.cpp` `CBlockHeader::GetHash` 33-38; `node/src/chainstate/block_manager.cpp` `AddToBlockIndex` 33-56; `node/src/chainstate/chainstate_manager.cpp` `AcceptBlockHeader` 81-90 (the live-path guard that the reload path lacks), `SeedCandidatesAfterRecovery`/`RecalculateBestHeader` 690-716
**Found by agent:** sub-property-auditor, batch = security-properties.md "State-bearing arithmetic and capacity boundaries" / "Invalid-input sentinels never enter state" (B)
**Violates security property:** `security-properties.md#state-bearing-arithmetic-and-capacity-boundaries/invalid-input-sentinels-never-enter-state` (verification gap; hint-quality)
**In scope of audit?** Yes. The scope lists the block index and its validity flags, best-header selection, and what startup recovery does with durable state. The environment (storage faults) is an in-scope adversary. The precondition is not producible by any writer in the code and needs a coordinated, checksum-surviving corruption, which is why this is Info.

## Description
`CBlockHeader::GetHash()` encodes failure as a value: a header with any root limb `>= p` gets the null id `uint256()`. The comment at the definition sets the rule for callers: "Use the id only to look up, never to insert, count or rate-limit, before CheckBlockHeader passes."

The live path follows this rule. `AcceptBlockHeader` rejects `hash.IsNull()` before any lookup, insert or pre-index-reject caching (chainstate_manager.cpp:81-90), and then runs `CheckProofOfWork`, which recomputes `PowHash` and fails on `nullopt`.

The reload path does not follow it. `RebuildBlockTreeFromSubstrate` checks that each row's header hashes to the row's key with `if (ToArr(h.GetHash()) != kh) continue;` (graft:72). That compares the sentinel as if it were a real id. A non-canonical header stored under the zero key passes the check, because null equals the zero key. The BFS then calls `bm.AddToBlockIndex(header)` (graft:105). `AddToBlockIndex` recomputes `GetHash()` (null again), `try_emplace`s the entry under `uint256()`, and sets `nChainWork = pprev->nChainWork + GetBlockProof(*pindex)` from the header's `nBits`. Nothing on the reload path re-runs `CheckProofOfWork`, the contextual `nBits` check or the canonicity check, because the key binding is meant to stand in for them. That substitution is sound only when the key is a real PoW hash. `ReloadFailedBlocks` has the same pattern (`hdr.GetHash() != hash` at graft:160, where `hash` comes from an `F` key). Next to it, `if (!hdr.hashPrevBlock.IsNull() && ...)` (graft:162) treats a null `hashPrev` as "is genesis" without checking that the header is the genesis header, so the same corruption could add a second parentless index entry.

The positive argument for the sub-property therefore closes only because of an adjacent fact: no writer ever stores a row under the zero key. Every `IndexKey` and `F` key comes from `pindex->GetBlockHash()` of an accepted entry, and accepted entries are never null. LevelDB block checksums also make a random rewrite of a key to all zeros, together with a matching well-formed value, very unlikely.

## Attack Scenario and Steps
There is no attacker-driven path. A peer or miner cannot write block-index rows, and every writer keys rows by accepted (non-null) ids. The only trigger is an environment fault:
1. The block DB contains a row whose key is `'b' || 0^32`, whose value decodes (`DecodeDiskIndex`) to a header whose `hashPrevBlock` names an existing entry, and whose header has a root limb `>= p`. The `nStatus` and `nBits` fields can hold any value.
2. On restart, `RebuildBlockTreeFromSubstrate` accepts the row (null == key) and inserts it under `uint256()` as a child of its parent, with `nChainWork` from the unchecked `nBits`. For example, a tiny target gives very large work.
3. `SeedCandidatesAfterRecovery` adds it as a tip candidate if it is a non-failed leaf, and `RecalculateBestHeader` can select it as the best header.
4. The effects follow from the best header and candidates. The finality-floor raise gate returns `AwaitingSync` while a heavier best header forks below H (node_context.cpp:1357-1362). IBD status and header-sync decisions read the phantom work. If the entry is ever selected for connect, the body path fails closed at the payload-root or root comparison.

**Attack Requirements and Assumptions:**
- Needs a storage fault that both rewrites a key to all zeros and leaves a decodable value under it, and that survives LevelDB block checksums. No adversary in the threat model can do this on purpose.
- Unrealistic today. The point is that the reload path's key binding silently depends on the key never being the sentinel value.

## Impact on Users
None today. If the precondition ever arose, for example through a future writer that persists a row for a not-yet-validated header, or a migration or rebuild tool that writes rows by recomputed id, the node would carry a best header or candidate whose work no replay would produce. That entry would skew floor-raise and sync decisions without any error. The fix is a one-line guard.

## Technical Details / Code Analysis
`node/src/chainstate/block.cpp:33-38`:
```cpp
uint256 CBlockHeader::GetHash() const noexcept {
    // spec: def:hdrid
    // A non-canonical header maps to the null id, so unvalidated headers can share one id for free.
    // Use the id only to look up, never to insert, count or rate-limit, before CheckBlockHeader passes.
    return specie::crypto::PowHash(*this).value_or(uint256());
}
```
`node/src/chainstate/chain_persistence_graft.cpp:66-76` (rebuild scan):
```cpp
  for (auto& [kh, bytes] : raw) {
    ::CDiskBlockIndex d;
    if (!DecodeDiskIndex(bytes, d))
      continue;
    ::CBlockHeader h = HeaderFromDisk(d);
    // An entry must hash to its key; a torn or edited record would otherwise fabricate a chain.
    if (ToArr(h.GetHash()) != kh)
      continue;
    children[ToArr(h.hashPrevBlock)].push_back(kh);
    by_hash.emplace(kh, Node{h, d.nStatus, d.nFile, d.nDataPos, d.nTx});
  }
```
`ReadAllIndexEntries` (block_db.cpp:293-320) seeks from `'b' || 0^32`, so the zero key is the first key it returns. `DecodeDiskIndex` (disk_index_codec.hpp:29-40) checks framing only, not root canonicity.

`node/src/chainstate/chain_persistence_graft.cpp:102-105` then inserts:
```cpp
      auto nit = by_hash.find(ch);
      if (nit == by_hash.end())
        continue;
      ::CBlockIndex* pidx = bm.AddToBlockIndex(nit->second.header);
```
`node/src/chainstate/block_manager.cpp:33-52`:
```cpp
CBlockIndex* BlockManager::AddToBlockIndex(const CBlockHeader& header) {
  const uint256 hash = header.GetHash();
  ...
  auto [iter, _] = m_block_index.try_emplace(hash, header);
  ...
    pindex->nChainWork = pprev->nChainWork + GetBlockProof(*pindex);
```
`ReloadFailedBlocks`, graft:153-165:
```cpp
    ::CBlockHeader hdr = HeaderFromDisk(d);
    if (hdr.GetHash() != hash)
      continue;
    if (!hdr.hashPrevBlock.IsNull() && !bm.LookupBlockIndex(hdr.hashPrevBlock))
      continue;

    ::CBlockIndex* pidx = bm.AddToBlockIndex(hdr);
```
The live path, for comparison (chainstate_manager.cpp:81-90 and 107-111):
```cpp
  uint256 hash = header.GetHash();
  ...
  if (hash.IsNull()) {
    state.Invalid(RC::CONSENSUS, "high-hash", "non-canonical header (null id)");
    return nullptr;
  }
  ...
  if (!CheckProofOfWork(header, specie::crypto::POWVerifyMode::VERIFY)) {
```

## Reproduction
None yet (no compilers in this container). To confirm: add a `chain_persistence_graft_tests` case that persists a connected chain, then writes a row with `WriteIndexSync(zero32, EncodeDiskIndex(x))`, where `x` is a header with `hashPrev` = an existing entry, `stateRoot` limb 0 = `0x7F000001` (non-canonical), and `nBits` giving a large `GetBitsProof`. After `RebuildBlockTreeFromSubstrate` and `SeedCandidatesAfterRecovery`, assert that `LookupBlockIndex(uint256())` is null and that `GetBestHeader()` is unchanged. Today the lookup is non-null and the best header is the phantom entry. A second case would do the same with a `F || 0^32` mark and a header with null `hashPrev` for `ReloadFailedBlocks`.

## Recommendations
On both reload paths, reject a null id before the comparison and insert (`if (h.GetHash().IsNull()) continue;`, or better, refuse startup as for an incomplete scan, since such a row can only come from corruption). In `ReloadFailedBlocks`, accept a null `hashPrev` only when the header hash equals the genesis hash. Optionally have `AddToBlockIndex` refuse a null id, so the "never insert" rule in the `GetHash` comment is enforced where inserts happen.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
