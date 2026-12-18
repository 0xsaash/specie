// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// ReleaseRelayScheduler: paced GETDATA, token reservation and late-reply grace
// for MSG_RELEASE_BATCH. Clock-injectable (timestamps in milliseconds) so the
// peer manager and tests drive the same logic. Caps announced batches, advertisers
// per batch, in-flight pulls and P2P verify slots; each GETDATA spends one FRI
// token from a per-peer bucket. A timed-out pull keeps its token spent, enters a
// 60 s late-reply grace, and deprioritizes the silent peer behind responsive ones;
// a matching late RELBATCH is dropped without penalty. An explicit NOTFOUND refunds
// its token so backup advertisers can be tried immediately.
// A solicited delivery keeps the token spent and transfers the P2P slot; the
// caller MUST release that slot via OnPhaseARejected or OnP2pVerifyFinished.

#ifndef SPECIE_P2P_RELEASE_RELAY_SCHEDULER_HPP
#define SPECIE_P2P_RELEASE_RELAY_SCHEDULER_HPP

#include <uint256.h>

#include <cstddef>
#include <cstdint>
#include <functional>
#include <list>
#include <map>
#include <unordered_map>
#include <utility>
#include <vector>

namespace specie::p2p {

inline constexpr std::size_t MAX_ANNOUNCED_RELEASE_BATCHES = 256;
inline constexpr std::size_t MAX_ANNOUNCED_PER_PEER = 32;
inline constexpr std::size_t MAX_ADVERTISERS_PER_BATCH = 4;
inline constexpr std::size_t MAX_INFLIGHT_RELEASE_BATCHES_PER_PEER = 4;
inline constexpr std::size_t MAX_INFLIGHT_RELEASE_BATCHES_GLOBAL = 32;
inline constexpr std::size_t MAX_P2P_VERIFY_QUEUE_SLOTS = 32;
inline constexpr std::size_t MAX_LATE_REPLY_GRACE_ENTRIES = 256;

inline constexpr int64_t SOLICITATION_TIMEOUT_MS = 30'000;
inline constexpr int64_t LATE_REPLY_GRACE_MS = 60'000;

inline constexpr int64_t FRI_TOKEN_UNIT_MILLI = 1'000;
inline constexpr int64_t FRI_BUCKET_REFILL_PER_MS = 5;
inline constexpr int64_t FRI_BUCKET_BURST_MILLI = 10 * FRI_TOKEN_UNIT_MILLI;

enum class DeliveryDisposition {
  Solicited,
  LateGrace,
  Unsolicited,
};

struct GetDataAction {
  int64_t peer_id{-1};
  uint256 batch_id{};
};

class ReleaseRelayScheduler {
public:
  ReleaseRelayScheduler() = default;

  // Records an INV from a relay peer, up to four advertisers and the announced caps.
  void OnInv(int64_t peer_id, const uint256& batch_id, int64_t now_ms);

  // Expires timed-out pulls and returns new GETDATA actions that pass should_skip.
  std::vector<GetDataAction> TickAndSchedule(int64_t now_ms, const std::function<bool(const uint256&)>& should_skip);

  // Releases a solicitation with no grace entry so backup advertisers can be tried.
  bool OnNotFound(int64_t peer_id, const uint256& batch_id, int64_t now_ms);

  // Drops that peer's solicitations, announcements, grace entries and token bucket.
  void OnPeerDisconnected(int64_t peer_id);

  // Classifies a RELBATCH; a solicited one transfers the P2P slot onto the verify queue.
  DeliveryDisposition OnDelivery(int64_t peer_id, const uint256& batch_id, int64_t now_ms);

  // Releases the P2P queue reservation when screening drops a solicited batch.
  void OnPhaseARejected(const uint256& batch_id);

  // Releases the P2P queue reservation when the FRI worker finishes a P2P batch.
  void OnP2pVerifyFinished(const uint256& batch_id);

  std::size_t AnnouncedCount() const { return m_announced_map.size(); }
  std::size_t InFlightCount() const { return m_inflight.size(); }
  std::size_t QueuedP2pCount() const { return m_queued_p2p.size(); }
  std::size_t ReservedP2pSlots() const { return m_inflight.size() + m_queued_p2p.size(); }
  std::size_t LateGraceCount() const { return m_grace_map.size(); }
  int64_t PeerTokensMilli(int64_t peer_id, int64_t now_ms);

private:
  struct TokenBucket {
    int64_t tokens_milli{FRI_BUCKET_BURST_MILLI};
    int64_t last_refill_ms{0};
    bool initialized{false};
  };

  struct AnnouncedEntry {
    uint256 batch_id;
    std::vector<int64_t> peers;
  };

  struct InFlightEntry {
    int64_t peer_id{-1};
    uint256 batch_id{};
    int64_t deadline_ms{0};
  };

  using GraceKey = std::pair<int64_t, uint256>;
  struct GraceEntry {
    GraceKey key;
    int64_t deadline_ms{0};
  };

  TokenBucket& RefillBucket(int64_t peer_id, int64_t now_ms);
  void RefundToken(int64_t peer_id, int64_t now_ms);
  void RemoveAnnouncedBatch(const uint256& batch_id);
  void RemovePeerFromAnnounced(int64_t peer_id, const uint256& batch_id);
  void AddLateGrace(int64_t peer_id, const uint256& batch_id, int64_t deadline_ms);
  void PruneExpiredGrace(int64_t now_ms);

  std::list<AnnouncedEntry> m_announced_order;
  std::map<uint256, std::list<AnnouncedEntry>::iterator> m_announced_map;
  std::unordered_map<int64_t, std::size_t> m_peer_announced_count;
  std::unordered_map<int64_t, uint32_t> m_peer_timeout_count;

  std::map<uint256, InFlightEntry> m_inflight;
  std::unordered_map<int64_t, std::size_t> m_peer_inflight_count;

  std::map<uint256, bool> m_queued_p2p;

  std::list<GraceEntry> m_grace_order;
  std::map<GraceKey, std::list<GraceEntry>::iterator> m_grace_map;

  std::unordered_map<int64_t, TokenBucket> m_buckets;
};

}

#endif
