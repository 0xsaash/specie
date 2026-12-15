// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Rebuilds the in-memory block index from persisted entries on restart.
// RebuildBlockTreeFromSubstrate decodes every durable per-hash index entry, checks each entry hashes
// to its key, and re-adds the blocks reachable from genesis parent-before-child, so off-main forks
// and failed marks survive a restart. It then sets the active tip to the committed tip pointer.
// ReloadFailedBlocks is a defense-in-depth pass that reloads failed-marked blocks still missing.

#include <chainstate/chain_persistence_graft.hpp>

#include <chain.h>
#include <chainstate/block_manager.hpp>
#include <chainstate/disk_index_codec.hpp>
#include <util/logging.hpp>
#include <uint256.h>

#include <array>
#include <cstring>
#include <map>
#include <span>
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

  struct Node {
    ::CBlockHeader header;
    uint32_t nStatus;
    int nFile;
    unsigned int nDataPos;
    unsigned int nTx;
  };
  std::vector<std::pair<Hash32, std::vector<uint8_t>>> raw;
  bool complete = true;
  db.ReadAllIndexEntries(raw, &complete);
  // A truncated index scan could silently drop off-main entries the tip check never covers,
  // so an incomplete enumeration refuses startup.
  if (!complete)
    return false;

  std::map<Hash32, Node> by_hash;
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
    by_hash.emplace(kh, Node{h, d.nStatus, d.nFile, d.nDataPos, d.nTx});
  }

  const Hash32 gen = ToArr(expected_genesis_hash);
  auto git = by_hash.find(gen);
  if (git == by_hash.end())
    return false;
  if (!bm.Initialize(git->second.header))
    return false;
  if (::CBlockIndex* g = bm.LookupBlockIndex(expected_genesis_hash)) {
    g->nStatus = git->second.nStatus;
    g->nFile = git->second.nFile;
    g->nDataPos = git->second.nDataPos;
    g->nTx = git->second.nTx;
    g->m_chain_tx_count = g->nTx;
  }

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
      pidx->nStatus = nit->second.nStatus;
      pidx->nFile = nit->second.nFile;
      pidx->nDataPos = nit->second.nDataPos;
      pidx->nTx = nit->second.nTx;
      // Only the fork root's failed mark is persisted; descendants must be re-marked to match
      // InvalidateBlock and the index consistency check.
      if (parent_failed)
        pidx->nStatus |= BLOCK_FAILED_VALID;
      if (pidx->nTx > 0) {
        if (pidx->pprev)
          pidx->m_chain_tx_count = pidx->pprev->m_chain_tx_count > 0 ? pidx->pprev->m_chain_tx_count + pidx->nTx : 0;
        else
          pidx->m_chain_tx_count = pidx->nTx;
      }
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
  bm.SetActiveTip(*tip_idx);
  return true;
}

// Reloads failed-marked blocks missing from the index; returns how many it had to add.
int ReloadFailedBlocks(specie::storage::BlockDB& db, BlockManager& bm) {
  AssertLockHeld(::cs_main);
  std::vector<std::array<uint8_t, 32>> failed;
  bool complete = true;
  db.ReadFailedMarks(failed, &complete);
  if (!complete)
    LOG_WARN("recovery: the durable failed-mark ('F') scan was incomplete (iterator error / skipped key) — "
             "orphan failed-marks may be missing; the block index rebuild already re-failed tree-reachable ones");
  int reloaded = 0;
  for (const auto& h : failed) {
    uint256 hash;
    std::memcpy(hash.begin(), h.data(), 32);
    if (bm.LookupBlockIndex(hash))
      continue;

    std::vector<uint8_t> entry;
    if (!db.ReadIndex(std::span<const uint8_t>(h.data(), 32), entry))
      continue;
    ::CDiskBlockIndex d;
    if (!DecodeDiskIndex(entry, d))
      continue;
    ::CBlockHeader hdr = HeaderFromDisk(d);
    if (hdr.GetHash() != hash)
      continue;
    if (!hdr.hashPrevBlock.IsNull() && !bm.LookupBlockIndex(hdr.hashPrevBlock))
      continue;

    ::CBlockIndex* pidx = bm.AddToBlockIndex(hdr);
    if (!pidx)
      continue;
    pidx->nStatus = d.nStatus;
    pidx->nFile = d.nFile;
    pidx->nDataPos = d.nDataPos;
    pidx->nTx = d.nTx;
    if (pidx->nTx > 0) {
      if (pidx->pprev)
        pidx->m_chain_tx_count = pidx->pprev->m_chain_tx_count > 0 ? pidx->pprev->m_chain_tx_count + pidx->nTx : 0;
      else
        pidx->m_chain_tx_count = pidx->nTx;
    }
    ++reloaded;
  }
  return reloaded;
}

}
