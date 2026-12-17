// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// CoinStateCommitSink: the state-commit sink that drives the durable commit path.
//
// It translates a ::CBlockIndex into BlockCommit calls over the storage substrate and the coin state,
// so ConnectTip and DisconnectTip commit state without the chain layer depending on the commit code.
// It also stages block payloads, re-derives them from the durable body on a cache miss, and keeps
// per-block bridge snapshots across connect and disconnect.
// ::CBlockIndex::GetBlockHash() returns by value, so hold the hash in a local before taking a span.
// Encoding the index entry (disk_index_codec) takes LOCK(::cs_main).

#ifndef SPECIE_CHAINSTATE_COIN_STATE_COMMIT_SINK_GRAFT_HPP
#define SPECIE_CHAINSTATE_COIN_STATE_COMMIT_SINK_GRAFT_HPP

#include <chainstate/state_commit_sink.hpp>
#include <chainstate/block_commit.hpp>
#include <chainstate/payload_outcome.h>
#include <ledger/i_coin_state.hpp>
#include <chainstate/bridge_state.hpp>
#include <kernel/cs_main.h>

#include <array>
#include <cstdint>
#include <functional>
#include <map>
#include <span>
#include <string>
#include <utility>
#include <vector>

class CBlockIndex;

namespace specie::chainstate {

// Commit sink that connects, disconnects and invalidates blocks over BlockCommit and the coin state.
class CoinStateCommitSink : public IStateCommitSink {
public:
  // Binds the sink to a BlockCommit and its coin state; both must outlive the sink.
  CoinStateCommitSink(specie::chainstate::BlockCommit& commit, specie::ledger::ICoinState& engine)
      : m_commit(commit), m_state(engine) {}

  Result OnConnect(::CBlockIndex& index) override EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  Result OnDisconnect(const ::CBlockIndex& index) override EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  // Persists the failed index entry synced; false means the write failed and a fatal was raised.
  bool OnInvalidBlock(const ::CBlockIndex& index) override;
  // Persists the cleared index entry; false means the write failed and a fatal was raised.
  bool OnReconsiderBlock(const ::CBlockIndex& index) override;
  // Checks the block's roots against its parent without committing; MATCH if no hook is wired.
  AdmissionVerdict VerifyRootsForAdmission(const ::CBlockIndex& index) override;
  int IsLive(const uint8_t* commitment48) const override;
  // True iff a staged pending payload or a durable body exists for the block.
  bool HasConnectableBody(const ::CBlockIndex& index) const override;
  BodyResolution ClassifyBody(const ::CBlockIndex& index) const override;

  // Stages the assembled body and effects for a block, keyed by its hash, before it connects.
  void SetPendingPayload(const std::array<uint8_t, 32>& block_hash,
                         std::vector<uint8_t> body,
                         std::vector<uint8_t> effects);

  // Number of staged payloads not yet consumed.
  std::size_t PendingPayloadCount() const { return m_pending.size(); }

  using PayloadReconstructor = std::function<
      PayloadOutcome(const ::CBlockIndex& index, std::vector<uint8_t>& body, std::vector<uint8_t>& effects)>;
  // Sets the hook that re-derives body and effects from the durable body on a cache miss.
  void SetPayloadReconstructor(PayloadReconstructor fn) { m_reconstruct = std::move(fn); }

  using PendingVerifier = std::function<
      PayloadOutcome(const ::CBlockIndex& index, const std::vector<uint8_t>& body, std::vector<uint8_t>& effects)>;
  // Sets the hook that re-derives effects from a pending body and checks them against the header.
  void SetPendingVerifier(PendingVerifier fn) { m_verify_pending = std::move(fn); }

  // Typed outcome of the most recent payload resolution.
  PayloadOutcome LastPayloadOutcome() const { return m_payload_outcome; }

  using AdmissionVerifier = std::function<AdmissionVerdict(const ::CBlockIndex& index)>;
  // Sets the hook that checks a block's roots against its parent without committing.
  void SetAdmissionVerifier(AdmissionVerifier fn) { m_verify_admission = std::move(fn); }

  // Sets the live bridge state used for per-block snapshots and rewinds.
  void SetBridge(BridgeState* bridge) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) { m_bridge = bridge; }

  using FatalHandler = std::function<void(const std::string&)>;
  // Sets the clean-halt handler for failures inside callbacks that return nothing.
  void SetFatalHandler(FatalHandler fn) { m_fatal = std::move(fn); }

  using BridgeRebuilder = std::function<bool(const ::CBlockIndex& target)>;
  // Sets the hook that rebuilds the bridge to a block from the chain when a snapshot is missing.
  void SetBridgeRebuilder(BridgeRebuilder fn) { m_rebuild_bridge = std::move(fn); }

  using BridgeRootVerifier = std::function<bool(const ::CBlockIndex& target)>;
  // Sets the hook that verifies m_bridge against target's committed bridgeRoot after RestoreTo.
  void SetBridgeRootVerifier(BridgeRootVerifier fn) { m_verify_bridge_root = std::move(fn); }

  // Copies a staged body without consuming it; false if none is staged.
  bool PeekPendingBody(const std::array<uint8_t, 32>& block_hash, std::vector<uint8_t>& out) const {
    auto it = m_pending.find(block_hash);
    if (it == m_pending.end())
      return false;
    out = it->second.first;
    return true;
  }

protected:
  virtual void GetPayload(const ::CBlockIndex& index, std::vector<uint8_t>& body, std::vector<uint8_t>& effects);
  // Persists m_bridge after a durable commit; virtual so tests can inject post-commit throws.
  virtual bool PersistBridge(uint64_t height, std::span<const uint8_t> hash) const;

private:
  void PersistBridgeBestEffort(uint64_t height, std::span<const uint8_t> hash, const char* op) const noexcept;
  void RecoverCoinState();
  void EmitFatalError(const std::string& what);
  bool OurStateProvenSoundBeforeCondemn(const char* trigger);
  bool OurBridgeProvenSoundBeforeCondemn(const ::CBlockIndex& index, const char* trigger);

  specie::chainstate::BlockCommit& m_commit;
  specie::ledger::ICoinState& m_state;
  std::map<std::array<uint8_t, 32>, std::pair<std::vector<uint8_t>, std::vector<uint8_t>>> m_pending;
  bool m_state_self_checked{false};
  bool m_payload_reconstruct_failed{false};
  bool m_pending_verify_failed{false};
  PayloadOutcome m_payload_outcome{PayloadOutcome::Unavailable};
  PayloadReconstructor m_reconstruct;
  PendingVerifier m_verify_pending;
  AdmissionVerifier m_verify_admission;
  BridgeState* m_bridge GUARDED_BY(::cs_main){nullptr};
  FatalHandler m_fatal;
  BridgeRebuilder m_rebuild_bridge;
  BridgeRootVerifier m_verify_bridge_root;
};

}

#endif
