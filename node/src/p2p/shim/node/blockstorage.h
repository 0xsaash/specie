// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Minimal node::BlockManager shim for the vendored net_processing code.
// Bitcoin's BlockManager owns blk*.dat/rev*.dat storage and undo data. Specie keeps block bodies in
// chainstate::BodyStore and the block index in chainstate::ChainstateManager. This class exposes
// only the surface net_processing reads and forwards it to those two live objects.
// There is no pruning and no undo data; the pruning and import-state queries are constant false.

#ifndef SPECIE_P2P_SHIM_NODE_BLOCKSTORAGE_H
#define SPECIE_P2P_SHIM_NODE_BLOCKSTORAGE_H

#include <chain.h>
#include <flatfile.h>
#include <primitives/block.h>
#include <uint256.h>

#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

namespace specie::chainstate {
class ChainstateManager;
class BodyStore;
}

namespace node {

class BlockManager {
public:
  // Points the shim at the live chainstate manager and body store; called once at node startup.
  void BindLive(specie::chainstate::ChainstateManager& live, specie::chainstate::BodyStore& bodies) {
    m_live = &live;
    m_bodies = &bodies;
  }

  // Finds a block index entry by hash through the live ChainstateManager.
  CBlockIndex* LookupBlockIndex(const uint256& hash);
  const CBlockIndex* LookupBlockIndex(const uint256& hash) const;

  // Loads header and opaque body from the body store; vtx stays empty.
  bool ReadBlock(CBlock& block, const CBlockIndex& index) const;
  bool ReadBlock(CBlock& block, const FlatFilePos& pos, const std::optional<uint256>& expected_hash) const;
  // Returns the raw stored block bytes (or a sub-range), or nullopt if unavailable.
  std::optional<std::vector<std::byte>> ReadRawBlock(
      const FlatFilePos& pos,
      std::optional<std::pair<size_t, size_t>> block_part = std::nullopt) const;

  [[nodiscard]] bool IsPruneMode() const { return false; }
  [[nodiscard]] bool LoadingBlocks() const { return false; }
  [[nodiscard]] bool IsBlockPruned(const CBlockIndex&) const { return false; }

private:
  specie::chainstate::ChainstateManager* m_live{nullptr};
  specie::chainstate::BodyStore* m_bodies{nullptr};
};

}

#endif
