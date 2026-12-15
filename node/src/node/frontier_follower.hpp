// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// FrontierFollower: the node-level bundle that makes FrontierState runnable.
//
// It combines a durable trailing CoinState, an IConfirmedChain adapter (chain reads injected as
// callbacks) and the FrontierState reconcile logic behind a thread-safe drive/serve API. The node
// constructs one when membership serving is enabled, drives it at connect and reorg, and serves
// membership proofs against the aggregate-proven frontier (tip - AGG_LAG).
//
// Concurrency: the node drives the follower under cs_main, while proofs are served from an RPC thread
// that does not hold cs_main. An internal mutex guards every entry point; lock order is cs_main
// (outer, drive only) then m_mtx (inner), so there is no inversion.
#ifndef SPECIE_NODE_FRONTIER_FOLLOWER_HPP
#define SPECIE_NODE_FRONTIER_FOLLOWER_HPP

#include <node/frontier_state.hpp>

#include <cstdint>
#include <filesystem>
#include <functional>
#include <memory>
#include <mutex>
#include <vector>

namespace specie::ledger {
class CoinState;
}
namespace leveldb {
class Env;
}

namespace specie::node {

class FrontierFollower {
public:
  // Chain reads injected by the node: tip, state roots, block hashes, parents, journals, blocks.
  struct ChainReads {
    std::function<int64_t()> tip_height;
    std::function<bool(int64_t, Word&)> get_state_root;
    std::function<bool(int64_t, uint256&)> get_block_hash;
    std::function<bool(const uint256&, uint256&)> get_parent_hash;
    std::function<bool(int64_t, const uint256&, std::vector<uint8_t>&)> get_revert_journal;
    std::function<bool(const uint256&, specie::ledger::PlacedBlock&)> get_placed_block_by_hash;
  };

  // Opens the trailing engine in statedir, trailing the tip by lag blocks; testing_env is test-only.
  FrontierFollower(std::filesystem::path statedir, int64_t lag, ChainReads reads, leveldb::Env* testing_env = nullptr);
  ~FrontierFollower();
  FrontierFollower(const FrontierFollower&) = delete;
  FrontierFollower& operator=(const FrontierFollower&) = delete;

  // Advances the follower to the new frontier after a plain connect; call under cs_main.
  void OnConnect();
  // Reverts the abandoned branch down to fork_height, then reconciles to the new frontier.
  void OnReorg(int64_t fork_height);

  // Serves a membership proof from the frontier state; false if stalled or the coin is not live.
  bool Prove(const uint8_t* commitment48, MembershipProof& out) const;

  // Result of ServeMembership: served, follower unhealthy, or local corruption detected.
  enum class ProofOutcome { Ok, Stalled, Corrupt };
  // Decides health, proof and height under one lock so absence is never confused with a stall.
  ProofOutcome ServeMembership(const uint8_t* commitment48, MembershipProof& out, int64_t& height_out) const;

  // Health, height, blocked-state and optional root read as one locked snapshot.
  struct StatusSnapshot {
    bool healthy{false};
    int64_t height{0};
    int64_t blocked_at{-1};
    uint64_t blocked_rounds{0};
    bool has_root{false};
    Word root{};
  };
  // Returns a consistent status; a faulting root read reports healthy:false, never a throw.
  StatusSnapshot GetStatus() const;

  // Returns the confirmed-frontier height the follower sits at.
  int64_t Height() const;
  // False when stalled or unavailable; a follower in that state must not be served.
  bool Healthy() const;
  // Height the follower cannot advance past for want of input, or -1.
  int64_t BlockedAt() const;
  // Number of drives that have hit the blocked height.
  uint64_t BlockedRounds() const;
  // Returns the trailing engine's current root.
  Word Root() const;

private:
  struct Adapter final : IConfirmedChain, IDurableBlockSource {
    ChainReads r;
    int64_t TipHeight() const override { return r.tip_height(); }
    bool GetStateRoot(int64_t h, Word& o) const override { return r.get_state_root(h, o); }
    bool GetBlockHash(int64_t h, uint256& o) const override { return r.get_block_hash(h, o); }
    bool GetParentHash(const uint256& hash, uint256& o) const override { return r.get_parent_hash(hash, o); }
    bool GetRevertJournal(int64_t h, const uint256& hash, std::vector<uint8_t>& o) const override {
      return r.get_revert_journal(h, hash, o);
    }
    bool PlacedBlockByHash(const uint256& hash, specie::ledger::PlacedBlock& o) const override {
      return r.get_placed_block_by_hash(hash, o);
    }
  };

  void Rebuild();

  void DriveGuarded(const std::function<void()>& step);

  std::unique_ptr<specie::ledger::CoinState> OpenTrailing();

  mutable std::mutex m_mtx;
  Adapter m_adapter;
  std::filesystem::path m_statedir;
  int64_t m_lag{0};
  leveldb::Env* m_testing_env{nullptr};
  std::unique_ptr<specie::ledger::CoinState> m_trailing;
  std::unique_ptr<FrontierState> m_state;
  // Terminal latch: the durable engine failed to open or a storage fault threw. While set, drives
  // are no-ops and serving reports unhealthy, so no fabricated root or absence is served.
  mutable bool m_unavailable{false};
};

}

#endif
