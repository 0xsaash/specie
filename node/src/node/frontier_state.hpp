// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// FrontierState: a follower that trails the active tip by a fixed lag (AGG_LAG).
//
// It replays confirmed blocks at height f = max(0, tip - AGG_LAG) and checks its coin-state root
// against that block's header. It does not inspect or select aggregates itself: a light client
// MUST verify the chain aggregate for the returned blockhash (or authenticate that header via a
// verified history receipt) and fold membership proofs against the aggregate's attested state-root
// public input, never against an unauthenticated header stateRoot or a node-reported root.
//
// This is the functional core: it depends only on ICoinState and the IConfirmedChain and
// IDurableBlockSource seams, so it can be driven in isolation. FrontierFollower supplies the
// production implementations and forwards tip and reorg events.
#ifndef SPECIE_NODE_FRONTIER_STATE_HPP
#define SPECIE_NODE_FRONTIER_STATE_HPP

#include <ledger/i_coin_state.hpp>

#include <uint256.h>

#include <algorithm>
#include <cstdint>
#include <functional>
#include <utility>
#include <vector>

namespace specie::node {

using specie::ledger::CoinStateStatus;
using specie::ledger::ICoinState;
using specie::ledger::MembershipProof;
using specie::ledger::Word;

// Read-only view of the confirmed chain: tip height and the header state root per height.
struct IConfirmedChain {
  virtual ~IConfirmedChain() = default;
  virtual int64_t TipHeight() const = 0;
  virtual bool GetStateRoot(int64_t height, Word& out) const = 0;
};

// Durable block facts: hashes, parents, placed blocks and revert journals.
struct IDurableBlockSource {
  virtual ~IDurableBlockSource() = default;
  virtual bool GetBlockHash(int64_t height, uint256& out) const = 0;
  virtual bool PlacedBlockByHash(const uint256& hash, specie::ledger::PlacedBlock& out) const = 0;
  virtual bool GetRevertJournal(int64_t height, const uint256& hash, std::vector<uint8_t>& out) const = 0;
  virtual bool GetParentHash(const uint256& hash, uint256& out) const = 0;
};

class FrontierState {
public:
  // Whether the follower may serve: Ok, or Stalled after a divergence or failed revert.
  enum class Health {
    Ok,
    Stalled,
  };

  // Builds a follower over the trailing state, resuming at start_height and start_hash.
  FrontierState(ICoinState& trailing,
                const IConfirmedChain& chain,
                IDurableBlockSource& blocks,
                int64_t lag,
                int64_t start_height = 0,
                uint256 start_hash = uint256(),
                std::function<void(int64_t, const uint256&)> on_checkpoint = nullptr)
      : m_trailing(trailing), m_chain(chain), m_blocks(blocks), m_lag(lag), m_height(start_height),
        m_cur_hash(start_hash), m_on_checkpoint(std::move(on_checkpoint)) {}

  int64_t Height() const { return m_height; }
  Health State() const { return m_health; }
  // True when healthy and not blocked on a deferred startup reconciliation.
  bool CanServe() const { return m_health == Health::Ok && !m_reconcile_deferred; }
  // True when the persisted cursor cannot be reconciled and the replica must be rebuilt.
  bool NeedsRebuild() const { return m_needs_rebuild; }
  // Height the follower cannot advance past for want of input, or -1.
  int64_t BlockedAt() const { return m_blocked_at; }
  uint64_t BlockedRounds() const { return m_blocked_rounds; }

  // Returns a membership proof from the trailing state; false when stalled or deferred.
  bool Prove(const uint8_t* commitment48, MembershipProof& out) const {
    if (!CanServe())
      return false;
    return m_trailing.Prove(commitment48, out);
  }

  // Moves the trailing state to tip - lag, applying or reverting blocks and checking the root.
  bool OnTipAdvanced() {
    if (m_health != Health::Ok)
      return false;
    if (!EnsureReconciled())
      return false;
    bool needs_final_ckpt = false;
    // Revert off-branch positions by hash even if a tip change arrived without a matching OnReorg.
    while (m_height > 0) {
      uint256 active_hash{};
      if (m_blocks.GetBlockHash(m_height, active_hash) && active_hash == m_cur_hash)
        break;
      if (!RevertOne())
        return false;
      needs_final_ckpt = true;
    }
    const int64_t target = std::max<int64_t>(0, m_chain.TipHeight() - m_lag);
    while (m_height > target) {
      if (!RevertOne())
        return false;
      needs_final_ckpt = true;
    }
    while (m_height < target) {
      if (!ApplyOne())
        return false;
      if (m_trailing.Checkpoint() != specie::ledger::CoinStateStatus::OK) {
        m_health = Health::Stalled;
        return false;
      }
      if (m_on_checkpoint)
        m_on_checkpoint(m_height, m_cur_hash);
    }
    if (needs_final_ckpt) {
      if (m_trailing.Checkpoint() != specie::ledger::CoinStateStatus::OK) {
        m_health = Health::Stalled;
        return false;
      }
      if (m_on_checkpoint)
        m_on_checkpoint(m_height, m_cur_hash);
    }
    if (m_height > 0) {
      Word header_root{};
      if (m_chain.GetStateRoot(m_height, header_root) && m_trailing.Root() != header_root) {
        m_health = Health::Stalled;
        return false;
      }
    }
    return true;
  }

  // Reverts the trailing state to the common ancestor height after a reorg.
  bool OnReorg(int64_t lca_height) {
    if (m_health != Health::Ok)
      return false;
    if (!EnsureReconciled())
      return false;
    if (lca_height >= m_height)
      return true;
    while (m_height > lca_height) {
      if (!RevertOne())
        return false;
    }
    if (m_trailing.Checkpoint() != specie::ledger::CoinStateStatus::OK) {
      m_health = Health::Stalled;
      return false;
    }
    if (m_on_checkpoint)
      m_on_checkpoint(m_height, m_cur_hash);
    return true;
  }

private:
  enum class Reconciled { Done, Defer, NeedRebuild };

  Reconciled Reconcile() {
    if (m_height > m_chain.TipHeight())
      return Reconciled::NeedRebuild;
    const Word engine_root = m_trailing.Root();
    Word hr{};
    if (!m_chain.GetStateRoot(m_height, hr))
      return Reconciled::Defer;
    if (hr == engine_root) {
      if (m_height > 0) {
        uint256 bh{};
        if (!m_blocks.GetBlockHash(m_height, bh))
          return Reconciled::Defer;
        if (!m_cur_hash.IsNull() && m_cur_hash != bh)
          return Reconciled::NeedRebuild;
        if (m_cur_hash.IsNull()) {
          m_cur_hash = bh;
          if (m_on_checkpoint)
            m_on_checkpoint(m_height, m_cur_hash);
        }
      }
      return Reconciled::Done;
    }
    constexpr int64_t kProbe = 16;
    for (int64_t H = m_height + 1; H <= m_height + kProbe; ++H) {
      Word r{};
      uint256 bh{};
      if (m_chain.GetStateRoot(H, r) && r == engine_root && m_blocks.GetBlockHash(H, bh)) {
        m_height = H;
        m_cur_hash = bh;
        if (m_trailing.Checkpoint() != CoinStateStatus::OK) {
          m_health = Health::Stalled;
          return Reconciled::Defer;
        }
        if (m_on_checkpoint)
          m_on_checkpoint(m_height, m_cur_hash);
        return Reconciled::Done;
      }
    }
    return Reconciled::NeedRebuild;
  }

  bool EnsureReconciled() {
    if (m_reconciled)
      return true;
    switch (Reconcile()) {
    case Reconciled::Done:
      m_reconciled = true;
      m_reconcile_deferred = false;
      return true;
    case Reconciled::Defer:
      m_reconcile_deferred = true;
      return false;
    case Reconciled::NeedRebuild:
      m_needs_rebuild = true;
      m_reconcile_deferred = false;
      m_health = Health::Stalled;
      return false;
    }
    return false;
  }

  bool ApplyOne() {
    const int64_t h = m_height + 1;
    Word header_root{};
    uint256 block_hash;
    specie::ledger::PlacedBlock placed;
    if (!m_chain.GetStateRoot(h, header_root) || !m_blocks.GetBlockHash(h, block_hash) ||
        !m_blocks.PlacedBlockByHash(block_hash, placed)) {
      if (m_blocked_at != h) {
        m_blocked_at = h;
        m_blocked_rounds = 0;
      }
      ++m_blocked_rounds;
      return false;
    }
    m_blocked_at = -1;
    m_blocked_rounds = 0;
    Word applied_root{};
    std::vector<uint8_t> rec;
    if (m_trailing.ApplyPlaced(placed, applied_root, rec) != CoinStateStatus::OK) {
      m_health = Health::Stalled;
      return false;
    }
    // A replayed block must reproduce the header state root exactly; any mismatch latches Stalled
    // rather than serving proofs against a divergent state.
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
    Word reverted_root{};
    if (m_trailing.RevertPlaced(record, reverted_root) != CoinStateStatus::OK) {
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

  ICoinState& m_trailing;
  const IConfirmedChain& m_chain;
  IDurableBlockSource& m_blocks;
  const int64_t m_lag;
  int64_t m_height{0};
  uint256 m_cur_hash;
  std::function<void(int64_t, const uint256&)> m_on_checkpoint;
  Health m_health{Health::Ok};
  bool m_reconciled{false};
  bool m_reconcile_deferred{false};
  bool m_needs_rebuild{false};
  int64_t m_blocked_at{-1};
  uint64_t m_blocked_rounds{0};
};

}

#endif
