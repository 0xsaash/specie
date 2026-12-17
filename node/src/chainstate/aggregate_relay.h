// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Interface that lets the net layer request, serve, and verify+store aggregate proofs.
//
// IAggregateRelay decouples net_processing from NodeContext: NodeContext implements it and
// PeerManager holds a pointer to it. It lives in the chainstate layer so the node layer (implements)
// and the net layer (uses) can both include it without a dependency cycle.
// Section and rule citations refer to node/specs/PROOF-HANDLING-SPEC.md.

#ifndef SPECIE_CHAINSTATE_AGGREGATE_RELAY_H
#define SPECIE_CHAINSTATE_AGGREGATE_RELAY_H

#include <uint256.h>

#include <cstdint>
#include <span>
#include <vector>

namespace specie::chainstate {

// Negative on purpose: a caller that forgets to special-case them fails safe (no ban/re-announce).
// Local storage write failure while persisting a verified aggregate; never a peer fault.
inline constexpr int32_t AGG_STORAGE_ERROR = -2;
// Success code of VerifyAndStoreAggregate: the aggregate was already held, nothing new stored.
inline constexpr int32_t AGG_ALREADY_HELD = -3;
// Unknown ancestor hash; distinct from VERIFIER_UNAVAILABLE (-1) so local faults never ban peers.
inline constexpr int32_t AGG_UNKNOWN_ANCESTOR = -4;

// Terminal outcome of one GETAGGTIP acquisition round, reported to track proof starvation.
enum class AggRoundOutcome {
  NotSupplied,
  Supplied,
  LocalFault,
};

// Net-layer view of aggregate relay: query coverage, serve, and verify+store aggregates.
struct IAggregateRelay {
  virtual ~IAggregateRelay() = default;

  // True if this node has a real verifier and so takes part in aggregate relay.
  virtual bool AggregateRelayEnabled() const = 0;

  // True if the aggregate keyed by this ancestor block hash is already held.
  virtual bool HasAggregate(const uint256& ancestor) const = 0;

  // Reads the stored aggregate for `ancestor` to serve a GETDATA; false if absent.
  virtual bool ReadAggregate(const uint256& ancestor, std::vector<uint8_t>& out) const = 0;

  // Newest retained aggregate on the active chain, the only answer to GETAGGTIP; false if none.
  virtual bool ActiveAggregate(uint256& ancestor, std::vector<uint8_t>& out) const = 0;

  // Height covered by the active-chain aggregate, or -1 if none is retained.
  virtual int64_t CoverageHeight() const = 0;

  // Coverage of the branch containing `block_hash`, or -1 if nothing is held on it.
  virtual int64_t CoverageForAnnouncement(const uint256& block_hash) const = 0;

  // Decides whether to pull an aggregate; if so returns the target branch and its coverage.
  virtual bool AggPullTarget(uint256& out_target, int64_t& out_coverage) const = 0;

  // A positive rc is not always the sender's fault: VK_UNAVAILABLE (2) is a local gap. Negatives are
  // never punished or relayed.
  // Verifies `agg` against local inputs and stores it; returns 0, a reject code, or a negative.
  virtual int32_t VerifyAndStoreAggregate(const uint256& ancestor, std::span<const uint8_t> agg) = 0;

  // Verify+store a solicited reply and record its round outcome; returns the verify rc.
  virtual int32_t VerifyStoreAndNoteAggRound(const uint256& ancestor,
                                             std::span<const uint8_t> agg,
                                             uint64_t epoch,
                                             const uint256& request_target,
                                             int64_t request_target_cov) = 0;

  // Current acquisition episode number, stamped on each GETAGGTIP when it is issued.
  virtual uint64_t CurrentAggEpoch() const = 0;

  // Records a round's outcome for its episode; outcomes from an ended episode are ignored.
  virtual void NoteAggRoundOutcome(uint64_t epoch, AggRoundOutcome kind) = 0;
};

}

#endif
