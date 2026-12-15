// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of BlockManager: genesis initialization, block-index lookup, and header insertion.
// Insertion computes height, cumulative chain work (rule:forkchoice), maximum time and skip list.

#include "block_manager.hpp"

#include <algorithm>

namespace specie::chainstate {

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
