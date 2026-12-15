// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Stub implementation of node::TxOrphanage.
// Bitcoin's txorphanage.cpp indexes orphans with boost::multi_index. Orphans are transactions that
// failed with missing inputs, and a Specie tx has no tx-to-tx parents (an input references a coin
// commitment, not a parent txid), so the pool never fills.
// To avoid a boost dependency, this shim implements the node/txorphanage.h interface over a
// std::map so add, have, get and erase stay coherent if ever exercised. The accounting and
// latency-score queries return zero or empty results.

#include <node/txorphanage.h>

#include <map>
#include <memory>
#include <set>
#include <utility>
#include <vector>

namespace node {

namespace {

class TxOrphanageStub final : public TxOrphanage {
public:
  TxOrphanageStub(Count max_global_latency_score, Usage reserved_peer_usage)
      : m_max_global_latency_score(max_global_latency_score), m_reserved_usage_per_peer(reserved_peer_usage) {}

  bool AddTx(const CTransactionRef& tx, NodeId peer) override {
    if (!tx)
      return false;
    const Wtxid wtxid = tx->GetWitnessHash();
    auto it = m_orphans.find(wtxid);
    if (it != m_orphans.end()) {
      it->second.announcers.insert(peer);
      return false;
    }
    Entry e{tx, {}};
    e.announcers.insert(peer);
    m_orphans.emplace(wtxid, std::move(e));
    return true;
  }

  bool AddAnnouncer(const Wtxid& wtxid, NodeId peer) override {
    auto it = m_orphans.find(wtxid);
    if (it == m_orphans.end())
      return false;
    it->second.announcers.insert(peer);
    return true;
  }

  CTransactionRef GetTx(const Wtxid& wtxid) const override {
    auto it = m_orphans.find(wtxid);
    return it == m_orphans.end() ? nullptr : it->second.tx;
  }

  bool HaveTx(const Wtxid& wtxid) const override { return m_orphans.count(wtxid) > 0; }

  bool HaveTxFromPeer(const Wtxid& wtxid, NodeId peer) const override {
    auto it = m_orphans.find(wtxid);
    return it != m_orphans.end() && it->second.announcers.count(peer) > 0;
  }

  CTransactionRef GetTxToReconsider(NodeId) override { return nullptr; }

  bool EraseTx(const Wtxid& wtxid) override { return m_orphans.erase(wtxid) > 0; }

  void EraseForPeer(NodeId peer) override {
    for (auto it = m_orphans.begin(); it != m_orphans.end();) {
      it->second.announcers.erase(peer);
      it = it->second.announcers.empty() ? m_orphans.erase(it) : std::next(it);
    }
  }

  void EraseForBlock(const CBlock&) override {}

  std::vector<std::pair<Wtxid, NodeId>> AddChildrenToWorkSet(const CTransaction&, FastRandomContext&) override {
    return {};
  }

  bool HaveTxToReconsider(NodeId) override { return false; }

  std::vector<CTransactionRef> GetChildrenFromSamePeer(const CTransactionRef&, NodeId) const override { return {}; }

  std::vector<OrphanInfo> GetOrphanTransactions() const override {
    std::vector<OrphanInfo> out;
    out.reserve(m_orphans.size());
    for (const auto& [wtxid, e] : m_orphans) {
      std::set<NodeId> announcers = e.announcers;
      out.emplace_back(e.tx, std::move(announcers));
    }
    return out;
  }

  Usage TotalOrphanUsage() const override { return 0; }
  Usage UsageByPeer(NodeId) const override { return 0; }
  void SanityCheck() const override {}
  Count CountAnnouncements() const override {
    Count n = 0;
    for (const auto& [wtxid, e] : m_orphans)
      n += static_cast<Count>(e.announcers.size());
    return n;
  }
  Count CountUniqueOrphans() const override { return static_cast<Count>(m_orphans.size()); }
  Count AnnouncementsFromPeer(NodeId) const override { return 0; }
  Count LatencyScoreFromPeer(NodeId) const override { return 0; }
  Count MaxGlobalLatencyScore() const override { return m_max_global_latency_score; }
  Count TotalLatencyScore() const override { return 0; }
  Usage ReservedPeerUsage() const override { return m_reserved_usage_per_peer; }
  Count MaxPeerLatencyScore() const override { return m_max_global_latency_score; }
  Usage MaxGlobalUsage() const override { return 0; }

private:
  struct Entry {
    CTransactionRef tx;
    std::set<NodeId> announcers;
  };
  std::map<Wtxid, Entry> m_orphans;
  const Count m_max_global_latency_score;
  const Usage m_reserved_usage_per_peer;
};

}

std::unique_ptr<TxOrphanage> MakeTxOrphanage() noexcept {
  return std::make_unique<TxOrphanageStub>(DEFAULT_MAX_ORPHANAGE_LATENCY_SCORE,
                                           DEFAULT_RESERVED_ORPHAN_WEIGHT_PER_PEER);
}

std::unique_ptr<TxOrphanage> MakeTxOrphanage(TxOrphanage::Count max_global_latency_score,
                                             TxOrphanage::Usage reserved_peer_usage) noexcept {
  return std::make_unique<TxOrphanageStub>(max_global_latency_score, reserved_peer_usage);
}

}
