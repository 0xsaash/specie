// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// node::TxDownloadManager for Specie transaction relay.
// Bitcoin's txdownloadman_impl (txrequest, rolling bloom filters, orphanage, package logic) is not
// vendored. A Specie tx has no tx-to-tx parents (an input references a coin commitment in the sparse
// Merkle tree, not a parent txid), so there are no orphans or packages. A missing input is a
// membership rejection that is retried when a block arrives.
// This file is a small announce, request, dedup tracker over dig(tx) ids. Each peer's announcements
// are capped, requests in flight per peer are capped, and an unanswered request is retried a bounded
// number of times. The validation, package and orphan entry points are inert.

#include <node/txdownloadman.h>
#include <txmempool.h>
#include <primitives/transaction.h>
#include <uint256.h>

#include <chrono>
#include <iterator>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <utility>
#include <vector>

namespace node {

static constexpr std::chrono::microseconds TX_REQUEST_TIMEOUT{60'000'000};
static constexpr int MAX_TX_REQUEST_ATTEMPTS{3};

class TxDownloadManagerImpl {
public:
  explicit TxDownloadManagerImpl(const TxDownloadOptions& options) : m_opts(options) {}
  TxDownloadOptions m_opts;
  std::map<uint256, std::set<NodeId>> m_announced;
  struct InFlight {
    NodeId peer;
    std::chrono::microseconds when;
    int attempts;
  };
  std::map<uint256, InFlight> m_inflight;
  // Per-peer index of announced txids. Request scans iterate only one peer's set; scanning the
  // global map per peer would be quadratic in attacker-controlled INV volume under cs_main.
  std::map<NodeId, std::set<uint256>> m_peer_ann;

  void Release1(NodeId p, const uint256& id) {
    auto i = m_peer_ann.find(p);
    if (i != m_peer_ann.end()) {
      i->second.erase(id);
      if (i->second.empty())
        m_peer_ann.erase(i);
    }
  }
  void ReleaseAll(const std::set<NodeId>& peers, const uint256& id) {
    for (NodeId p : peers)
      Release1(p, id);
  }

  void Forget(const uint256& id) {
    auto ait = m_announced.find(id);
    if (ait != m_announced.end()) {
      ReleaseAll(ait->second, id);
      m_announced.erase(ait);
    }
    m_inflight.erase(id);
  }
};

TxDownloadManager::TxDownloadManager(const TxDownloadOptions& options)
    : m_impl{std::make_unique<TxDownloadManagerImpl>(options)} {}
TxDownloadManager::~TxDownloadManager() = default;

void TxDownloadManager::ActiveTipChange() {}
void TxDownloadManager::BlockConnected(const std::shared_ptr<const CBlock>&) {}
void TxDownloadManager::BlockDisconnected() {}
void TxDownloadManager::ConnectedPeer(NodeId, const TxDownloadConnectionInfo&) {}

// Removes a peer as candidate for its announced txids and abandons requests sent to it.
void TxDownloadManager::DisconnectedPeer(NodeId nodeid) {
  auto pit = m_impl->m_peer_ann.find(nodeid);
  if (pit != m_impl->m_peer_ann.end()) {
    for (const uint256& id : pit->second) {
      auto ait = m_impl->m_announced.find(id);
      if (ait != m_impl->m_announced.end()) {
        ait->second.erase(nodeid);
        if (ait->second.empty()) {
          m_impl->m_announced.erase(ait);
          m_impl->m_inflight.erase(id);
        }
      }
    }
    m_impl->m_peer_ann.erase(pit);
  }
  for (auto it = m_impl->m_inflight.begin(); it != m_impl->m_inflight.end();) {
    it = (it->second.peer == nodeid) ? m_impl->m_inflight.erase(it) : std::next(it);
  }
}

// Records that a peer announced a txid, dropping the INV if the peer is over its cap.
bool TxDownloadManager::AddTxAnnouncement(NodeId peer, const GenTxid& gtxid, std::chrono::microseconds) {
  const uint256 id = gtxid.ToUint256();
  auto ait = m_impl->m_announced.find(id);
  if (ait != m_impl->m_announced.end() && ait->second.count(peer))
    return false;
  if (m_impl->m_peer_ann[peer].size() >= MAX_PEER_TX_ANNOUNCEMENTS)
    return false;
  m_impl->m_announced[id].insert(peer);
  m_impl->m_peer_ann[peer].insert(id);
  return false;
}

// Returns the txids to GETDATA from this peer, skipping pooled, in-flight and over-cap ones.
std::vector<GenTxid> TxDownloadManager::GetRequestsToSend(NodeId nodeid, std::chrono::microseconds current_time) {
  std::vector<GenTxid> out;
  auto pit = m_impl->m_peer_ann.find(nodeid);
  if (pit == m_impl->m_peer_ann.end())
    return out;
  const std::vector<uint256> cands(pit->second.begin(), pit->second.end());
  int inflight_to_peer = 0;
  for (const uint256& id : cands) {
    auto inf = m_impl->m_inflight.find(id);
    if (inf != m_impl->m_inflight.end() && inf->second.peer == nodeid &&
        (current_time - inf->second.when) < TX_REQUEST_TIMEOUT)
      ++inflight_to_peer;
  }
  for (const uint256& id : cands) {
    if (m_impl->m_opts.m_mempool.HaveSpecieTx(id)) {
      m_impl->Forget(id);
      continue;
    }
    auto inf = m_impl->m_inflight.find(id);
    if (inf != m_impl->m_inflight.end() && (current_time - inf->second.when) < TX_REQUEST_TIMEOUT) {
      continue;
    }
    int prior = (inf != m_impl->m_inflight.end()) ? inf->second.attempts : 0;
    if (inf != m_impl->m_inflight.end() && prior >= MAX_TX_REQUEST_ATTEMPTS) {
      const NodeId asked = inf->second.peer;
      auto ait = m_impl->m_announced.find(id);
      if (ait != m_impl->m_announced.end() && ait->second.erase(asked) > 0)
        m_impl->Release1(asked, id);
      m_impl->m_inflight.erase(id);
      prior = 0;
      if (ait == m_impl->m_announced.end() || ait->second.empty()) {
        m_impl->Forget(id);
        continue;
      }
    }
    if (inflight_to_peer >= MAX_PEER_TX_REQUEST_IN_FLIGHT)
      continue;
    auto ait = m_impl->m_announced.find(id);
    if (ait != m_impl->m_announced.end() && ait->second.count(nodeid)) {
      out.push_back(GenTxid{Txid::FromUint256(id)});
      m_impl->m_inflight[id] = {nodeid, current_time, prior + 1};
      ++inflight_to_peer;
    }
  }
  return out;
}

// Drops the peer as a candidate for each txid it reports missing, so another announcer is tried.
void TxDownloadManager::ReceivedNotFound(NodeId nodeid, const std::vector<GenTxid>& gtxids) {
  for (const GenTxid& g : gtxids) {
    const uint256 id = g.ToUint256();
    auto inf = m_impl->m_inflight.find(id);
    if (inf != m_impl->m_inflight.end() && inf->second.peer == nodeid)
      m_impl->m_inflight.erase(inf);
    auto ait = m_impl->m_announced.find(id);
    if (ait != m_impl->m_announced.end() && ait->second.erase(nodeid) > 0) {
      m_impl->Release1(nodeid, id);
      if (ait->second.empty()) {
        m_impl->m_announced.erase(ait);
        m_impl->m_inflight.erase(id);
      }
    }
  }
}
void TxDownloadManager::ForgetTxHash(const uint256& id) {
  m_impl->Forget(id);
}

// Drops only the offending peer: the id excludes the signature, so one peer's bad bytes must
// not erase honest announcers of the same txid.
void TxDownloadManager::CandidateBytesRejected(NodeId nodeid, const uint256& id) {
  auto inf = m_impl->m_inflight.find(id);
  if (inf != m_impl->m_inflight.end() && inf->second.peer == nodeid)
    m_impl->m_inflight.erase(inf);
  auto ait = m_impl->m_announced.find(id);
  if (ait != m_impl->m_announced.end() && ait->second.erase(nodeid) > 0) {
    m_impl->Release1(nodeid, id);
    if (ait->second.empty()) {
      m_impl->m_announced.erase(ait);
      m_impl->m_inflight.erase(id);
    }
  }
}

void TxDownloadManager::MempoolAcceptedTx(const CTransactionRef&) {}

RejectedTxTodo TxDownloadManager::MempoolRejectedTx(const CTransactionRef&, const TxValidationState&, NodeId, bool) {
  return RejectedTxTodo{false, {}, std::nullopt};
}

void TxDownloadManager::MempoolRejectedPackage(const Package&) {}

std::pair<bool, std::optional<PackageToValidate>> TxDownloadManager::ReceivedTx(NodeId, const CTransactionRef&) {
  return {false, std::nullopt};
}

bool TxDownloadManager::HaveMoreWork(NodeId) const {
  return false;
}
CTransactionRef TxDownloadManager::GetTxToReconsider(NodeId) {
  return nullptr;
}
void TxDownloadManager::CheckIsEmpty() const {}
void TxDownloadManager::CheckIsEmpty(NodeId) const {}
std::vector<TxOrphanage::OrphanInfo> TxDownloadManager::GetOrphanTransactions() const {
  return {};
}

}
