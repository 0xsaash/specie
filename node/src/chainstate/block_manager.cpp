// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of BlockManager: genesis initialization, block-index lookup, and header insertion.
// Insertion computes height, cumulative chain work (rule:forkchoice), maximum time and skip list.

#include "block_manager.hpp"

#include <algorithm>
#include <cassert>

namespace specie::chainstate {

void StoredBlockIndex::Restore(CBlockIndex& index) const {
  index.nStatus = status;
  index.nFile = file;
  index.nDataPos = data_pos;
  index.nUndoPos = undo_pos;
  index.nTx = tx_count;
  if (!index.pprev)
    index.m_chain_tx_count = tx_count;
  else if (tx_count && index.pprev->HaveNumChainTxs())
    index.m_chain_tx_count = index.pprev->m_chain_tx_count + tx_count;
  else
    index.m_chain_tx_count = 0;
}

void BlockManager::DeferFailedBlock(const StoredBlockIndex& entry) {
  assert(entry.status & BLOCK_FAILED_VALID);
  m_deferred_failed.emplace(entry.header.hashPrevBlock, entry);
}

void BlockManager::RestoreFailedChildren(const uint256& parent, std::vector<CBlockIndex*>& restored) {
  const auto [first, last] = m_deferred_failed.equal_range(parent);
  for (auto it = first; it != last; ++it) {
    CBlockIndex* child = AddToBlockIndex(it->second.header);
    assert(child);
    it->second.Restore(*child);
    restored.push_back(child);
  }
  m_deferred_failed.erase(first, last);
}

bool BlockManager::Initialize(const CBlockHeader& genesis) {
  if (!m_block_index.empty())
    return false;
  CBlockIndex* pindex = AddToBlockIndex(genesis);
  if (!pindex)
    return false;
  m_active_chain.SetTip(*pindex);
  m_genesis_hash = genesis.GetHash();
  return true;
}

CBlockIndex* BlockManager::LookupBlockIndex(const uint256& hash) {
  auto it = m_block_index.find(hash);
  return it == m_block_index.end() ? nullptr : &it->second;
}

const CBlockIndex* BlockManager::LookupBlockIndex(const uint256& hash) const {
  auto it = m_block_index.find(hash);
  return it == m_block_index.end() ? nullptr : &it->second;
}

CBlockIndex* BlockManager::AddToBlockIndex(const CBlockHeader& header) {
  const uint256 hash = header.GetHash();
  if (auto it = m_block_index.find(hash); it != m_block_index.end())
    return &it->second;

  CBlockIndex* pprev = LookupBlockIndex(header.hashPrevBlock);
  if (!pprev && !header.hashPrevBlock.IsNull())
    return nullptr;

  auto [iter, _] = m_block_index.try_emplace(hash, header);
  CBlockIndex* pindex = &iter->second;
  pindex->phashBlock = &iter->first;
  pindex->pprev = pprev;
  if (pprev) {
    // spec: rule:forkchoice
    pindex->nHeight = pprev->nHeight + 1;
    pindex->nChainWork = pprev->nChainWork + GetBlockProof(*pindex);
  } else {
    pindex->nHeight = 0;
    pindex->nChainWork = GetBlockProof(*pindex);
  }
  pindex->nTimeMax = pprev ? std::max(pprev->nTimeMax, pindex->nTime) : pindex->nTime;
  pindex->BuildSkip();
  return pindex;
}

}
