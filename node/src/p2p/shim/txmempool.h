// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Minimal CTxMemPool stand-in for the vendored net_processing.cpp, which includes <txmempool.h>.
// It replaces Bitcoin's mempool, and the coins view that comes with it, with a class that uses the
// same primitive types net_processing expects (CTransactionRef, Txid, GenTxid, CFeeRate).
// The native read surface (exists, get, info and the like) is an empty stub. Specie transaction
// relay does not use it. It goes through the SpecieBridge callbacks at the bottom, which the peer
// stack binds to the live Specie mempool. Only the surface net_processing uses is provided.

#ifndef SPECIE_P2P_SHIM_TXMEMPOOL_H
#define SPECIE_P2P_SHIM_TXMEMPOOL_H

#include <policy/feerate.h>
#include <primitives/transaction.h>
#include <uint256.h>
#include <sync.h>
#include <consensus/amount.h>

#include <chrono>
#include <cstdint>
#include <functional>
#include <optional>
#include <set>
#include <utility>
#include <vector>

// Mirror of Bitcoin's TxMempoolInfo: a plain struct with no coins dependency.
struct TxMempoolInfo {
  CTransactionRef tx;
  std::chrono::seconds m_time{0};
  CAmount fee{0};
  int32_t vsize{0};
  int64_t nFeeDelta{0};
};

// Mempool-entry handle for compact-block reconstruction; its set is always empty.
struct MempoolEntryStub {
  CTransactionRef GetSharedTx() const { return nullptr; }
};

// CTxMemPool shim: empty native read surface plus the injected SpecieBridge for tx relay.
class CTxMemPool {
public:
  struct Options {
    CFeeRate min_relay_feerate{0};
    CFeeRate incremental_relay_feerate{0};
  };
  Options m_opts{};

  mutable RecursiveMutex cs;

  std::vector<std::pair<Wtxid, const MempoolEntryStub*>> txns_randomized;

  CTxMemPool() = default;
  explicit CTxMemPool(const Options& opts) : m_opts(opts) {}

  size_t size() const { return 0; }
  size_t DynamicMemoryUsage() const { return 0; }

  template <typename T> bool exists(const T&) const { return false; }
  template <typename T> CTransactionRef get(const T&) const { return nullptr; }
  template <typename T> TxMempoolInfo info(const T&) const { return TxMempoolInfo{}; }
  template <typename T> TxMempoolInfo info_for_relay(const T&, uint64_t) const { return TxMempoolInfo{}; }
  std::vector<TxMempoolInfo> infoAll() const { return {}; }

  CFeeRate GetMinFee(size_t) const { return CFeeRate{0}; }
  CFeeRate GetMinFee() const { return CFeeRate{0}; }

  bool CompareMiningScoreWithTopology(const Wtxid&, const Wtxid&) const { return false; }

  uint64_t GetSequence() const { return 0; }
  std::set<Txid> GetUnbroadcastTxs() const { return {}; }
  void RemoveUnbroadcastTx(const Txid&, bool = false) {}

  // Callbacks run under ::cs_main. accept returns a peer-penalty category: 0 accepted, 1 consensus-
  // invalid (punish), 2 policy or transient (drop, no penalty), negative malformed.
  struct SpecieBridge {
    std::function<int(const std::vector<uint8_t>&, uint256&)> accept;
    std::function<bool(const uint256&, std::vector<uint8_t>&)> get_bytes;
    std::function<bool(const uint256&)> have;
    std::function<std::vector<uint256>()> txids;
  };
  SpecieBridge m_specie;
  void BindSpecie(SpecieBridge b) { m_specie = std::move(b); }
  bool SpecieBound() const { return static_cast<bool>(m_specie.accept); }

  int AcceptSpecieTx(const std::vector<uint8_t>& bytes, uint256& out_txid) {
    return m_specie.accept ? m_specie.accept(bytes, out_txid) : -1;
  }
  bool GetSpecieTxBytes(const uint256& txid, std::vector<uint8_t>& out) const {
    return m_specie.get_bytes ? m_specie.get_bytes(txid, out) : false;
  }
  bool HaveSpecieTx(const uint256& txid) const { return m_specie.have ? m_specie.have(txid) : false; }
  std::vector<uint256> SpecieTxids() const { return m_specie.txids ? m_specie.txids() : std::vector<uint256>{}; }
};

#endif
