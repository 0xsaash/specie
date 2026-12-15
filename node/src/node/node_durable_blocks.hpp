// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// NodeDurableBlocks, the production IDurableBlockSource backed by the live BlockDB.
//
// It gives ProducerTrailing the three hash-keyed block facts it needs to revert a reorg: the active
// block id at a height, the whole revert journal record of a block, and a block's parent hash. These
// are the same durable records BlockCommit::Disconnect and RecoverCoinState read, so a trailing revert
// matches the live engine's disconnect and survives a restart. BlockDB keeps abandoned-branch blocks
// and journals within the reorg-depth window; beyond it reads return false and the trailing stalls.
#ifndef SPECIE_NODE_NODE_DURABLE_BLOCKS_HPP
#define SPECIE_NODE_NODE_DURABLE_BLOCKS_HPP

#include <node/node_context.hpp>
#include <node/producer_trailing.hpp>
#include <storage/block_db.hpp>
#include <chainstate/disk_index_codec.hpp>
#include <ledger/ledger_journal.hpp>

#include <uint256.h>

#include <cstdint>
#include <cstdio>
#include <exception>
#include <span>
#include <vector>

namespace specie::node {

// Durable block source over the node's BlockDB for the trailing replica's reorg revert.
class NodeDurableBlocks : public IDurableBlockSource {
public:
  explicit NodeDurableBlocks(const NodeContext& node) : m_node(node) {}

  bool GetBlockHash(int64_t height, uint256& out) const override { return m_node.ActiveBlockId(height, out); }

  bool PlacedBlockByHash(const uint256& hash, specie::ledger::PlacedBlock& out) const override {
    return m_node.GetConfirmedPlacedBlockByHash(hash, out);
  }
  // Reads the whole stored journal record; a storage fault is reported as absent.
  bool GetRevertJournal(int64_t height, const uint256& hash, std::vector<uint8_t>& out) const override {
    try {
      return m_node.Db().ReadJournal(static_cast<uint64_t>(height), std::span<const uint8_t>(hash.data(), 32), out);
      // A leveldb fault throws rather than returning false. It is converted to absent so the follower
      // latches Stalled instead of serving membership from a half-reverted engine.
    } catch (const std::exception& e) {
      std::fprintf(stderr,
                   "NodeDurableBlocks::GetRevertJournal: durable read FAILED at height %lld (%s) — "
                   "reporting absent so the follower latches Stalled\n",
                   static_cast<long long>(height),
                   e.what());
      return false;
    } catch (...) {
      std::fprintf(stderr,
                   "NodeDurableBlocks::GetRevertJournal: durable read FAILED at height %lld "
                   "(unknown) — reporting absent so the follower latches Stalled\n",
                   static_cast<long long>(height));
      return false;
    }
  }

  bool GetParentHash(const uint256& hash, uint256& out) const override {
    try {
      std::vector<uint8_t> e;
      if (!m_node.Db().ReadIndex(std::span<const uint8_t>(hash.data(), 32), e))
        return false;
      ::CDiskBlockIndex d;
      if (!DecodeDiskIndex(e, d))
        return false;
      out = HeaderFromDisk(d).hashPrevBlock;
      return true;
    } catch (const std::exception& ex) {
      std::fprintf(stderr,
                   "NodeDurableBlocks::GetParentHash: durable index read FAILED (%s) — reporting "
                   "absent so the follower latches Stalled\n",
                   ex.what());
      return false;
    } catch (...) {
      std::fprintf(stderr,
                   "NodeDurableBlocks::GetParentHash: durable index read FAILED (unknown) — "
                   "reporting absent so the follower latches Stalled\n");
      return false;
    }
  }

private:
  const NodeContext& m_node;
};

}

#endif
