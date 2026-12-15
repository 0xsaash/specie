// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// BlockManager owns the CBlockIndex objects and the active chain (CChain).
// The index carries the validity ladder and the body file position and data flags.
// Each index's phashBlock points at its key in the block-index map.

#ifndef SPECIE_CHAINSTATE_BLOCK_MANAGER_HPP
#define SPECIE_CHAINSTATE_BLOCK_MANAGER_HPP

#include <chain.h>
#include <chainstate/block.hpp>

#include <map>

namespace specie::chainstate {

// Owns the block index map and the active chain.
class BlockManager {
public:
  // Seeds the index with the genesis header and sets it as the tip; false if already populated.
  bool Initialize(const CBlockHeader& genesis);

  // Returns the index entry for a block hash, or nullptr if unknown.
  CBlockIndex* LookupBlockIndex(const uint256& hash);
  const CBlockIndex* LookupBlockIndex(const uint256& hash) const;

  // Adds a header to the index with height and chain work; nullptr if its parent is unknown.
  CBlockIndex* AddToBlockIndex(const CBlockHeader& header);

  const CChain& ActiveChain() const { return m_active_chain; }
  CBlockIndex* GetTip() { return m_active_chain.Tip(); }
  const CBlockIndex* GetTip() const { return m_active_chain.Tip(); }
  void SetActiveTip(CBlockIndex& block) { m_active_chain.SetTip(block); }

  size_t GetBlockCount() const { return m_block_index.size(); }
  const std::map<uint256, CBlockIndex>& GetBlockIndex() const { return m_block_index; }
  std::map<uint256, CBlockIndex>& GetMutableBlockIndex() { return m_block_index; }

private:
  std::map<uint256, CBlockIndex> m_block_index;
  CChain m_active_chain;
  uint256 m_genesis_hash;
};

}

#endif
