// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// ReleaseRelayScheduler implementation: announce FIFO, token buckets and grace table.
// OnInv appends advertisers in first-seen order, caps each peer at 32 announced
// slots, and evicts the oldest announced batch at the global cap of 256.
// TickAndSchedule expires 30 s solicitations into 60 s grace, refunds their tokens,
// and issues GETDATA only when per-peer, global, token and in-flight-plus-queued
// caps all have room. NOTFOUND refunds the token with no grace entry so remaining
// advertisers can be retried.

#include <p2p/release_relay_scheduler.hpp>

#include <algorithm>

namespace specie::p2p {

ReleaseRelayScheduler::TokenBucket& ReleaseRelayScheduler::RefillBucket(int64_t peer_id, int64_t now_ms) {
  auto& b = m_buckets[peer_id];
  if (!b.initialized) {
    b.initialized = true;
    b.tokens_milli = FRI_BUCKET_BURST_MILLI;
    b.last_refill_ms = now_ms;
    return b;
  }
  if (now_ms > b.last_refill_ms) {
    const int64_t dt = now_ms - b.last_refill_ms;
    const int64_t add = (dt >= FRI_BUCKET_BURST_MILLI) ? FRI_BUCKET_BURST_MILLI : dt * FRI_BUCKET_REFILL_PER_MS;
    b.tokens_milli = std::min(FRI_BUCKET_BURST_MILLI, b.tokens_milli + add);
    b.last_refill_ms = now_ms;
  }
  return b;
}

void ReleaseRelayScheduler::RefundToken(int64_t peer_id, int64_t now_ms) {
  auto it = m_buckets.find(peer_id);
  if (it == m_buckets.end())
    return;
  auto& b = RefillBucket(peer_id, now_ms);
  b.tokens_milli = std::min(FRI_BUCKET_BURST_MILLI, b.tokens_milli + FRI_TOKEN_UNIT_MILLI);
}

int64_t ReleaseRelayScheduler::PeerTokensMilli(int64_t peer_id, int64_t now_ms) {
  return RefillBucket(peer_id, now_ms).tokens_milli;
}

void ReleaseRelayScheduler::RemoveAnnouncedBatch(const uint256& batch_id) {
  const auto it = m_announced_map.find(batch_id);
  if (it == m_announced_map.end())
    return;
  for (int64_t pid : it->second->peers) {
    auto pit = m_peer_announced_count.find(pid);
    if (pit != m_peer_announced_count.end()) {
      if (pit->second <= 1)
        m_peer_announced_count.erase(pit);
      else
        --pit->second;
    }
  }
  m_announced_order.erase(it->second);
  m_announced_map.erase(it);
}

void ReleaseRelayScheduler::RemovePeerFromAnnounced(int64_t peer_id, const uint256& batch_id) {
  const auto it = m_announced_map.find(batch_id);
  if (it == m_announced_map.end())
    return;
  auto& peers = it->second->peers;
  const auto pit = std::find(peers.begin(), peers.end(), peer_id);
  if (pit == peers.end())
    return;
  peers.erase(pit);
  auto cit = m_peer_announced_count.find(peer_id);
  if (cit != m_peer_announced_count.end()) {
    if (cit->second <= 1)
      m_peer_announced_count.erase(cit);
    else
      --cit->second;
  }
  if (peers.empty()) {
    m_announced_order.erase(it->second);
    m_announced_map.erase(it);
  }
}

void ReleaseRelayScheduler::AddLateGrace(int64_t peer_id, const uint256& batch_id, int64_t deadline_ms) {
  const GraceKey key{peer_id, batch_id};
  if (auto it = m_grace_map.find(key); it != m_grace_map.end()) {
    it->second->deadline_ms = deadline_ms;
    m_grace_order.splice(m_grace_order.end(), m_grace_order, it->second);
    return;
  }
  if (m_grace_order.size() >= MAX_LATE_REPLY_GRACE_ENTRIES) {
    const GraceKey victim = m_grace_order.front().key;
    m_grace_map.erase(victim);
    m_grace_order.pop_front();
  }
  m_grace_order.push_back(GraceEntry{key, deadline_ms});
  auto last = std::prev(m_grace_order.end());
  m_grace_map.emplace(key, last);
}

void ReleaseRelayScheduler::PruneExpiredGrace(int64_t now_ms) {
  while (!m_grace_order.empty() && m_grace_order.front().deadline_ms <= now_ms) {
    m_grace_map.erase(m_grace_order.front().key);
    m_grace_order.pop_front();
  }
}

void ReleaseRelayScheduler::OnInv(int64_t peer_id, const uint256& batch_id, int64_t now_ms) {
  (void)RefillBucket(peer_id, now_ms);
  if (m_queued_p2p.count(batch_id) != 0)
    return;

  if (auto it = m_announced_map.find(batch_id); it != m_announced_map.end()) {
    auto& peers = it->second->peers;
    if (peers.size() >= MAX_ADVERTISERS_PER_BATCH)
      return;
    if (std::find(peers.begin(), peers.end(), peer_id) != peers.end())
      return;
    if (m_peer_announced_count[peer_id] >= MAX_ANNOUNCED_PER_PEER)
      return;
    peers.push_back(peer_id);
    ++m_peer_announced_count[peer_id];
    return;
  }

  if (m_peer_announced_count[peer_id] >= MAX_ANNOUNCED_PER_PEER)
    return;

  if (m_announced_order.size() >= MAX_ANNOUNCED_RELEASE_BATCHES) {
    const uint256 victim = m_announced_order.front().batch_id;
    RemoveAnnouncedBatch(victim);
  }

  AnnouncedEntry entry;
  entry.batch_id = batch_id;
  entry.peers.push_back(peer_id);
  m_announced_order.push_back(std::move(entry));
  auto last = std::prev(m_announced_order.end());
  m_announced_map.emplace(batch_id, last);
  ++m_peer_announced_count[peer_id];
}

std::vector<GetDataAction> ReleaseRelayScheduler::TickAndSchedule(
    int64_t now_ms,
    const std::function<bool(const uint256&)>& should_skip) {
  PruneExpiredGrace(now_ms);

  std::vector<InFlightEntry> expired;
  for (const auto& [bid, inf] : m_inflight) {
    if (now_ms >= inf.deadline_ms) {
      expired.push_back(inf);
    }
  }
  for (const auto& inf : expired) {
    m_inflight.erase(inf.batch_id);
    if (auto pit = m_peer_inflight_count.find(inf.peer_id); pit != m_peer_inflight_count.end()) {
      if (pit->second <= 1)
        m_peer_inflight_count.erase(pit);
      else
        --pit->second;
    }
    ++m_peer_timeout_count[inf.peer_id];
    AddLateGrace(inf.peer_id, inf.batch_id, now_ms + LATE_REPLY_GRACE_MS);
    RemovePeerFromAnnounced(inf.peer_id, inf.batch_id);
  }

  std::vector<GetDataAction> actions;
  std::vector<uint256> to_drop;
  for (int pass = 0; pass < 2; ++pass) {
    const bool allow_timed_out = (pass == 1);
    for (auto it = m_announced_order.begin(); it != m_announced_order.end(); ++it) {
      const uint256& bid = it->batch_id;
      if (m_inflight.count(bid) != 0)
        continue;
      if (pass == 0 && (m_queued_p2p.count(bid) != 0 || (should_skip && should_skip(bid)))) {
        to_drop.push_back(bid);
        continue;
      }
      if (pass == 1 && m_queued_p2p.count(bid) != 0)
        continue;
      if (m_inflight.size() >= MAX_INFLIGHT_RELEASE_BATCHES_GLOBAL ||
          m_inflight.size() + m_queued_p2p.size() >= MAX_P2P_VERIFY_QUEUE_SLOTS) {
        break;
      }

      int64_t chosen = -1;
      for (int64_t pid : it->peers) {
        const bool timed_out = m_peer_timeout_count.count(pid) != 0;
        if (timed_out != allow_timed_out)
          continue;
        const std::size_t peer_inf = m_peer_inflight_count.count(pid) ? m_peer_inflight_count.at(pid) : 0;
        if (peer_inf >= MAX_INFLIGHT_RELEASE_BATCHES_PER_PEER)
          continue;
        auto& bucket = RefillBucket(pid, now_ms);
        if (bucket.tokens_milli < FRI_TOKEN_UNIT_MILLI)
          continue;
        bucket.tokens_milli -= FRI_TOKEN_UNIT_MILLI;
        chosen = pid;
        break;
      }
      if (chosen < 0)
        continue;

      m_inflight.emplace(bid, InFlightEntry{chosen, bid, now_ms + SOLICITATION_TIMEOUT_MS});
      ++m_peer_inflight_count[chosen];
      actions.push_back(GetDataAction{chosen, bid});
    }
    if (pass == 0) {
      for (const auto& bid : to_drop) {
        RemoveAnnouncedBatch(bid);
      }
      to_drop.clear();
    }
  }
  return actions;
}

bool ReleaseRelayScheduler::OnNotFound(int64_t peer_id, const uint256& batch_id, int64_t now_ms) {
  const auto it = m_inflight.find(batch_id);
  if (it == m_inflight.end() || it->second.peer_id != peer_id)
    return false;
  m_inflight.erase(it);
  if (auto pit = m_peer_inflight_count.find(peer_id); pit != m_peer_inflight_count.end()) {
    if (pit->second <= 1)
      m_peer_inflight_count.erase(pit);
    else
      --pit->second;
  }
  RefundToken(peer_id, now_ms);
  RemovePeerFromAnnounced(peer_id, batch_id);
  return true;
}

void ReleaseRelayScheduler::OnPeerDisconnected(int64_t peer_id) {
  std::vector<uint256> affected;
  for (const auto& [bid, inf] : m_inflight) {
    if (inf.peer_id == peer_id)
      affected.push_back(bid);
  }
  for (const auto& bid : affected) {
    m_inflight.erase(bid);
  }
  m_peer_inflight_count.erase(peer_id);

  std::vector<uint256> announced_ids;
  announced_ids.reserve(m_announced_order.size());
  for (const auto& e : m_announced_order)
    announced_ids.push_back(e.batch_id);
  for (const auto& bid : announced_ids) {
    RemovePeerFromAnnounced(peer_id, bid);
  }
  m_peer_announced_count.erase(peer_id);

  for (auto it = m_grace_order.begin(); it != m_grace_order.end();) {
    if (it->key.first == peer_id) {
      m_grace_map.erase(it->key);
      it = m_grace_order.erase(it);
    } else {
      ++it;
    }
  }
  m_buckets.erase(peer_id);
  m_peer_timeout_count.erase(peer_id);
}

DeliveryDisposition ReleaseRelayScheduler::OnDelivery(int64_t peer_id, const uint256& batch_id, int64_t now_ms) {
  PruneExpiredGrace(now_ms);

  if (auto it = m_inflight.find(batch_id); it != m_inflight.end() && it->second.peer_id == peer_id) {
    m_inflight.erase(it);
    if (auto pit = m_peer_inflight_count.find(peer_id); pit != m_peer_inflight_count.end()) {
      if (pit->second <= 1)
        m_peer_inflight_count.erase(pit);
      else
        --pit->second;
    }
    m_peer_timeout_count.erase(peer_id);
    m_queued_p2p.emplace(batch_id, true);
    RemoveAnnouncedBatch(batch_id);
    return DeliveryDisposition::Solicited;
  }

  const GraceKey gkey{peer_id, batch_id};
  if (auto git = m_grace_map.find(gkey); git != m_grace_map.end()) {
    const bool unexpired = (now_ms < git->second->deadline_ms);
    m_grace_order.erase(git->second);
    m_grace_map.erase(git);
    if (unexpired)
      return DeliveryDisposition::LateGrace;
  }

  return DeliveryDisposition::Unsolicited;
}

void ReleaseRelayScheduler::OnPhaseARejected(const uint256& batch_id) {
  m_queued_p2p.erase(batch_id);
}

void ReleaseRelayScheduler::OnP2pVerifyFinished(const uint256& batch_id) {
  m_queued_p2p.erase(batch_id);
}

}
