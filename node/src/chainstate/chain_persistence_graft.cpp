// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Rebuilds the in-memory block index from persisted entries on restart.
// RebuildBlockTreeFromSubstrate decodes every durable per-hash index entry, checks each entry hashes
// to its key, and re-adds the blocks reachable from genesis parent-before-child, so off-main forks
// and failed marks survive a restart. It then sets the active tip to the committed tip pointer.
// Failed entries whose parents are missing stay deferred until their parents arrive.

#include <chainstate/chain_persistence_graft.hpp>

#include <chain.h>
#include <chainstate/block_manager.hpp>
#include <chainstate/disk_index_codec.hpp>
#include <uint256.h>

#include <array>
#include <cstring>
#include <map>
#include <utility>
#include <vector>

namespace specie::chainstate {

namespace {
using Hash32 = std::array<uint8_t, 32>;
Hash32 ToArr(const uint256& u) {
  Hash32 a{};
  std::memcpy(a.data(), u.begin(), 32);
  return a;
}
uint256 ToU256(const Hash32& a) {
  uint256 u;
  std::memcpy(u.begin(), a.data(), 32);
  return u;
}
}

// Rebuilds the full block index into an empty manager and sets the committed tip active.
bool RebuildBlockTreeFromSubstrate(specie::storage::BlockDB& db,
                                   BlockManager& bm,
                                   const uint256& expected_genesis_hash) {
  AssertLockHeld(::cs_main);
  specie::storage::TipPointer tip;
  if (!db.ReadTip(tip))
    return false;

  std::vector<std::pair<Hash32, std::vector<uint8_t>>> raw;
  bool complete = true;
  db.ReadAllIndexEntries(raw, &complete);
  // A truncated index scan could silently drop off-main entries the tip check never covers,
  // so an incomplete enumeration refuses startup.
  if (!complete)
    return false;

  std::map<Hash32, StoredBlockIndex> by_hash;
  std::map<Hash32, std::vector<Hash32>> children;
  for (auto& [kh, bytes] : raw) {
    ::CDiskBlockIndex d;
    if (!DecodeDiskIndex(bytes, d))
      continue;
    ::CBlockHeader h = HeaderFromDisk(d);
    // An entry must hash to its key; a torn or edited record would otherwise fabricate a chain.
    if (ToArr(h.GetHash()) != kh)
      continue;
    children[ToArr(h.hashPrevBlock)].push_back(kh);
    by_hash.emplace(kh, StoredBlockIndex{h, d.nStatus, d.nFile, d.nDataPos, d.nUndoPos, d.nTx});
  }

  const Hash32 gen = ToArr(expected_genesis_hash);
  auto git = by_hash.find(gen);
  if (git == by_hash.end())
    return false;
  if (!bm.Initialize(git->second.header))
    return false;
  git->second.Restore(*bm.GetTip());

  std::vector<Hash32> frontier{gen};
  while (!frontier.empty()) {
    const Hash32 parent_h = frontier.back();
    frontier.pop_back();
    ::CBlockIndex* parent = bm.LookupBlockIndex(ToU256(parent_h));
    const bool parent_failed = parent && (parent->nStatus & BLOCK_FAILED_VALID);
    auto cit = children.find(parent_h);
    if (cit == children.end())
      continue;
    for (const Hash32& ch : cit->second) {
      auto nit = by_hash.find(ch);
      if (nit == by_hash.end())
        continue;
      ::CBlockIndex* pidx = bm.AddToBlockIndex(nit->second.header);
      if (!pidx)
        continue;
      nit->second.Restore(*pidx);
      // Only the fork root's failed mark is persisted; descendants must be re-marked to match
      // InvalidateBlock and the index consistency check.
      if (parent_failed)
        pidx->nStatus |= BLOCK_FAILED_VALID;
      frontier.push_back(ch);
    }
  }

  ::CBlockIndex* tip_idx = bm.LookupBlockIndex(ToU256(tip.hash));
  if (!tip_idx)
    return false;
  if (static_cast<uint64_t>(tip_idx->nHeight) != tip.height)
    return false;
  if (std::memcmp(tip_idx->stateRoot.data(), tip.root.data(), 48) != 0)
    return false;
  // Reconsider writes the cleared index status before removing the separate failure marker.
  for (const auto& [hash, entry] : by_hash) {
    if ((entry.status & BLOCK_FAILED_VALID) && hash != Hash32{} && !entry.header.hashPrevBlock.IsNull() &&
        !bm.LookupBlockIndex(ToU256(hash)))
      bm.DeferFailedBlock(entry);
  }
  bm.SetActiveTip(*tip_idx);
  return true;
}

}
