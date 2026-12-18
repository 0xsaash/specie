// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// IStateCommitSink: the hook the chainstate manager's tip-update path (ConnectTip / DisconnectTip)
// calls to drive the durable state commit (BlockCommit steps C1-C6 on connect, D1-D5 on disconnect).
// Fork choice depends only on this interface, not on the concrete commit implementation, which in
// turn depends on the block index. The live node wires the coin-state-backed sink; tests wire a
// trivial sink that always commits.

#ifndef SPECIE_CHAINSTATE_STATE_COMMIT_SINK_HPP
#define SPECIE_CHAINSTATE_STATE_COMMIT_SINK_HPP

#include <cstdint>

#include <chainstate/body_resolution.h>
#include <kernel/cs_main.h>

class CBlockIndex;

namespace specie::chainstate {

// Admission-time verdict on a block's parent-relative roots, computed without committing.
enum class AdmissionVerdict { MATCH, TORN, LIE, DEFER };

// Interface through which fork choice commits and reverts block state durably.
class IStateCommitSink {
public:
  virtual ~IStateCommitSink() = default;

  // Outcome of a commit or revert attempt, which drives ConnectTip and DisconnectTip.
  enum class Result {
    COMMITTED,
    REJECT_INVALID,
    ENGINE_POISONED,
    // The stored body did not reproduce the PoW-valid header, so this is not a verdict on the block:
    // the connect parks it without condemning the block or punishing a peer.
    BODY_MISMATCH,
  };

  // Durably commits the block's body and state transition before the tip advances.
  virtual Result OnConnect(::CBlockIndex& index) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) = 0;

  // Durably reverts the current tip block before the tip moves back.
  virtual Result OnDisconnect(const ::CBlockIndex& index) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) = 0;

  // Durably records a block as invalid; false means the mark is not durable.
  virtual bool OnInvalidBlock(const ::CBlockIndex& index) {
    (void)index;
    return true;
  }

  // Durably clears a block's failed mark; false means the clear is not durable.
  virtual bool OnReconsiderBlock(const ::CBlockIndex& index) {
    (void)index;
    return true;
  }

  // Checks the block's parent-relative roots without committing; default admits.
  virtual AdmissionVerdict VerifyRootsForAdmission(const ::CBlockIndex& index) {
    (void)index;
    return AdmissionVerdict::MATCH;
  }

  // Confirmed-state membership: 1 live, 0 absent, negative on error; caller holds cs_main.
  virtual int IsLive(const uint8_t*) const { return -1; }

  // Whether the sink can obtain a connectable body for the block.
  virtual bool HasConnectableBody(const ::CBlockIndex&) const { return true; }

  // Classifies the block's body state; connectability is derived from this.
  virtual BodyResolution ClassifyBody(const ::CBlockIndex&) const { return BodyResolution::Durable; }
};

}

#endif
