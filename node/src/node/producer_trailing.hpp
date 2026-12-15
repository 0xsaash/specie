// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// ProducerTrailing: the producer's own replica of the coin-state tree, trailing a moving target.
// The producer needs the state tree as it stood at the block it is about to prove. This replica
// applies and reverts confirmed blocks so its root always equals the committed state root of the
// block it sits on, and the proof witnesses are built from it.
// It mirrors FrontierState's apply/revert mechanics but follows the producer's folded coverage
// (a moving target) instead of a fixed lag behind the tip, so the two must stay separate replicas.
// A reorg reverts abandoned blocks from the durable per-block revert journals written at connect
// time, so a revert after a restart works and no journal bytes are kept in memory. A needed journal
// outside the retention window, or any root mismatch, latches Stalled (fail closed).
// It is not the ring and not the coverage walk; it is only the state-tree view for witness building.
#ifndef SPECIE_NODE_PRODUCER_TRAILING_HPP
#define SPECIE_NODE_PRODUCER_TRAILING_HPP

#include <node/frontier_state.hpp>

#include <uint256.h>

#include <cstdint>
#include <functional>
#include <utility>
#include <vector>

namespace specie::node {

// Immutable per-block-hash facts (committed state root) that a reorg cannot change.
struct IBlockDataByHash {
  virtual ~IBlockDataByHash() = default;
  virtual bool StateRootByHash(const uint256& hash, specie::ledger::Word& out) const = 0;
};

// Durable state-tree replica that follows a target height and reverts across reorgs.
class ProducerTrailing {
public:
  // Ok while every replayed root matches; Stalled once the replica must not emit witnesses.
  enum class Health {
    Ok,
    Stalled,
  };

  ProducerTrailing(specie::ledger::ICoinState& trailing,
                   const IBlockDataByHash& data,
                   IDurableBlockSource& blocks,
                   int64_t start_height = 0,
                   uint256 start_hash = uint256(),
                   std::function<void(int64_t, const uint256&)> on_checkpoint = nullptr)
      : m_trailing(trailing), m_data(data), m_blocks(blocks), m_height(start_height), m_persisted(start_height),
        m_cur_hash(start_hash), m_on_checkpoint(std::move(on_checkpoint)) {}

  int64_t Height() const { return m_height; }
  Health State() const { return m_health; }
  int64_t BlockedAt() const { return m_blocked_at; }

  // The replica's coin state, valid for witness building only while State() is Ok.
  specie::ledger::ICoinState& Engine() { return m_trailing; }
  const specie::ledger::ICoinState& Engine() const { return m_trailing; }
  specie::ledger::Word Root() const { return m_trailing.Root(); }

  // Moves the replica to target (reverting off-branch blocks first); true iff it is there and Ok.
  bool CatchUpTo(int64_t target) {
    if (m_health != Health::Ok)
      return false;
    if (target < 0)
      target = 0;
    while (m_height > 0 && !OnActiveChainAt(m_height)) {
      if (!RevertOne())
        return false;
    }
    while (m_height > target) {
      if (!RevertOne())
        return false;
    }
    while (m_height < target) {
      // Checkpoint after every applied block: freed indices are reusable only after a checkpoint,
      // so batching would allocate different indices and produce a different root.
      if (!ApplyOne())
        return false;
      if (m_trailing.Checkpoint() != specie::ledger::CoinStateStatus::OK)
        return false;
      m_persisted = m_height;
      if (m_on_checkpoint)
        m_on_checkpoint(m_height, m_cur_hash);
    }
    if (m_height != m_persisted && m_height > 0) {
      if (m_trailing.Checkpoint() != specie::ledger::CoinStateStatus::OK)
        return false;
      m_persisted = m_height;
      if (m_on_checkpoint)
        m_on_checkpoint(m_height, m_cur_hash);
    }
    if (m_height > 0) {
      specie::ledger::Word header_root{};
      if (m_data.StateRootByHash(m_cur_hash, header_root) && m_trailing.Root() != header_root) {
        m_health = Health::Stalled;
        return false;
      }
    }
    return m_height == target;
  }

  // Reverts blocks above the last common block after a reorg; latches Stalled if a journal is gone.
  bool OnReorg(int64_t lca_height) {
    if (m_health != Health::Ok)
      return false;
    if (lca_height >= m_height)
      return true;
    while (m_height > lca_height) {
      if (!RevertOne())
        return false;
    }
    if (m_height != m_persisted && m_height > 0) {
      if (m_trailing.Checkpoint() != specie::ledger::CoinStateStatus::OK)
        return false;
      m_persisted = m_height;
      if (m_on_checkpoint)
        m_on_checkpoint(m_height, m_cur_hash);
    }
    return true;
  }

private:
  bool OnActiveChainAt(int64_t h) const {
    uint256 active;
    return m_blocks.GetBlockHash(h, active) && active == m_cur_hash;
  }

  bool Blocked(int64_t h) {
    if (m_blocked_at != h) {
      m_blocked_at = h;
      m_blocked_rounds = 0;
    }
    ++m_blocked_rounds;
    return false;
  }

  bool ApplyOne() {
    const int64_t h = m_height + 1;
    uint256 block_hash;
    if (!m_blocks.GetBlockHash(h, block_hash))
      return Blocked(h);
    if (m_height > 0) {
      uint256 parent_hash;
      if (!m_blocks.GetParentHash(block_hash, parent_hash))
        return Blocked(h);
      if (parent_hash != m_cur_hash)
        return Blocked(h);
    }
    specie::ledger::Word header_root{};
    specie::ledger::PlacedBlock placed;
    if (!m_data.StateRootByHash(block_hash, header_root) || !m_blocks.PlacedBlockByHash(block_hash, placed))
      return Blocked(h);
    m_blocked_at = -1;
    m_blocked_rounds = 0;
    specie::ledger::Word applied_root{};
    std::vector<uint8_t> rec;
    if (m_trailing.ApplyPlaced(placed, applied_root, rec) != specie::ledger::CoinStateStatus::OK) {
      m_health = Health::Stalled;
      return false;
    }
    if (applied_root != header_root) {
      m_health = Health::Stalled;
      return false;
    }
    m_cur_hash = block_hash;
    m_height = h;
    return true;
  }

  bool RevertOne() {
    std::vector<uint8_t> record;
    if (!m_blocks.GetRevertJournal(m_height, m_cur_hash, record)) {
      m_health = Health::Stalled;
      return false;
    }
    specie::ledger::Word reverted_root{};
    if (m_trailing.RevertPlaced(record, reverted_root) != specie::ledger::CoinStateStatus::OK) {
      m_health = Health::Stalled;
      return false;
    }
    uint256 parent;
    if (m_height > 1 && !m_blocks.GetParentHash(m_cur_hash, parent)) {
      m_health = Health::Stalled;
      return false;
    }
    m_cur_hash = parent;
    --m_height;
    return true;
  }

  specie::ledger::ICoinState& m_trailing;
  const IBlockDataByHash& m_data;
  IDurableBlockSource& m_blocks;
  int64_t m_height{0};
  int64_t m_persisted{0};
  uint256 m_cur_hash;
  std::function<void(int64_t, const uint256&)> m_on_checkpoint;
  Health m_health{Health::Ok};
  int64_t m_blocked_at{-1};
  uint64_t m_blocked_rounds{0};
};

}

#endif
