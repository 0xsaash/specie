// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// HistoryAccumulator: the adapter between the in-memory HistoryArchive and the durable HistoryStore.
//
// It owns the two boundaries the store deliberately does not:
//   * Authentication. The store authenticates nothing at the byte level. The adapter rebuilds the
//     archive from the header ancestry (hashing each block id through history_w24) and reconciles the
//     store to it, so every node handed to the store is consistent by construction.
//   * Receipt roots. BuildReceipt checks the stored archive nodes against the caller-supplied
//     root (the header-rebuilt archive root in ServeProofAtTip). A store-loaded root is never
//     substituted. On the RPC path (gethistoryproof), when a fold receipt verifier is installed
//     and an aggregate is stored for tip_id, the node additionally checks the served receipt
//     against the aggregate's authenticated history frontier via VerifyHistoryReceiptForTip.
// The header ancestry is injected as a ChainReads seam, so recovery and reorg logic is testable.
#ifndef SPECIE_NODE_HISTORY_ACCUMULATOR_HPP
#define SPECIE_NODE_HISTORY_ACCUMULATOR_HPP

#include <node/history_archive.hpp>
#include <storage/history_store.hpp>
#include <ledger/word_codec.h>

#include <array>
#include <atomic>
#include <cstdint>
#include <functional>
#include <optional>
#include <vector>

namespace specie::node {

// Authoritative header ancestry: header count and the 32-byte block id at each height.
struct HistoryChainReads {
  std::function<uint64_t()> header_count;
  std::function<bool(uint64_t index, uint8_t out_id32[32])> id_at;
};

class HistoryAccumulator {
public:
  HistoryAccumulator(storage::HistoryStore& store, HistoryChainReads reads)
      : m_store(store), m_reads(std::move(reads)) {}

  // Rebuilds the archive from headers and reconciles the store to it; true when ready to serve.
  bool Recover(const std::atomic<bool>* cancel = nullptr) {
    m_ready = false;
    HistoryArchive auth;
    if (!RebuildFromHeaders(auth, cancel))
      return false;
    if (Cancelled(cancel))
      return false;

    const storage::HistoryStore::Loaded L = m_store.Load();
    if (Cancelled(cancel))
      return false;
    const bool authentic_prefix = StoredPrefixMatches(L, auth);
    if (Cancelled(cancel))
      return false;

    bool ok;
    if (authentic_prefix) {
      if (L.count == auth.Count())
        ok = true;
      else {
        ok = PersistExtendFrom(auth, L.count, L.root);
        if (!ok && !Cancelled(cancel))
          ok = PersistRewriteFrom(auth);
      }
    } else {
      ok = PersistRewriteFrom(auth);
    }
    if (!ok)
      return false;
    m_archive = std::move(auth);
    m_ready = true;
    return true;
  }

  // Appends new header ids to the archive and persists the extension; false if not ready.
  bool OnConnect(const std::atomic<bool>* cancel = nullptr) {
    if (!m_ready)
      return false;
    const uint64_t target = m_reads.header_count();
    const uint64_t prev_count = m_archive.Count();
    if (target < prev_count)
      return false;
    if (target == prev_count)
      return true;
    const auto prev_root = m_archive.Root();
    if (!prev_root)
      return false;
    std::vector<std::array<uint8_t, 32>> ids;
    if (!ReadRange(prev_count, target, ids, cancel))
      return false;
    m_ready = false;
    for (const auto& id : ids) {
      if (Cancelled(cancel))
        return false;
      if (!m_archive.Append(id.data()))
        return false;
    }
    if (Cancelled(cancel))
      return false;
    if (!PersistExtendFrom(m_archive, prev_count, ToWord(*prev_root)))
      return false;
    m_ready = true;
    return true;
  }

  // Truncates to the shared prefix, re-appends the new branch and updates the store incrementally
  // (falling back to a full generation rewrite only when fork_count == 0 or incremental reorg fails).
  bool OnReorg(uint64_t fork_count, const std::atomic<bool>* cancel = nullptr) {
    if (!m_ready)
      return false;
    const uint64_t prev_count = m_archive.Count();
    if (fork_count > prev_count)
      return false;
    const uint64_t target = m_reads.header_count();
    if (target < fork_count)
      return false;
    const auto prev_root = m_archive.Root();
    std::vector<std::array<uint8_t, 32>> ids;
    if (!ReadRange(fork_count, target, ids, cancel))
      return false;
    m_ready = false;
    // Readiness was dropped before this destructive step; it is restored only after persistence
    // succeeds, so a half-updated archive is never served.
    m_archive.TruncateTo(fork_count);
    for (const auto& id : ids) {
      if (Cancelled(cancel))
        return false;
      if (!m_archive.Append(id.data()))
        return false;
    }
    if (Cancelled(cancel))
      return false;
    bool persisted = false;
    if (fork_count > 0 && prev_root) {
      persisted = PersistReorgFrom(m_archive, prev_count, ToWord(*prev_root), fork_count);
    }
    if (!persisted && !Cancelled(cancel)) {
      persisted = PersistRewriteFrom(m_archive);
    }
    if (!persisted)
      return false;
    m_ready = true;
    return true;
  }

  // Builds a receipt anchored to a caller-supplied independent root; nullopt if not ready.
  std::optional<HistoryReceipt> BuildReceipt(uint64_t height, uint64_t count, const W12& expected_root) const {
    if (!m_ready)
      return std::nullopt;
    return m_archive.BuildReceipt(height, count, expected_root);
  }

  uint64_t Count() const { return m_archive.Count(); }
  bool Ready() const { return m_ready; }

  // Header-authenticated archive root at count; never a store-loaded root.
  std::optional<W12> AuthenticatedRootAt(uint64_t count) const {
    if (!m_ready)
      return std::nullopt;
    const auto f = m_archive.FrontierAt(count);
    if (!f)
      return std::nullopt;
    return f->root();
  }

  const HistoryArchive& Archive() const { return m_archive; }

  // Encodes a W12 as a 48-byte word, per-limb little-endian.
  static storage::HistoryStore::Word ToWord(const W12& w) {
    storage::HistoryStore::Word out{};
    specie::ledger::WordToBytes(w, out.data());
    return out;
  }
  static W12 FromWord(const storage::HistoryStore::Word& x) {
    W12 w{};
    specie::ledger::WordFromBytes(x.data(), w.data());
    return w;
  }

private:
  static bool Cancelled(const std::atomic<bool>* cancel) { return cancel && cancel->load(std::memory_order_relaxed); }

  bool RebuildFromHeaders(HistoryArchive& out, const std::atomic<bool>* cancel = nullptr) const {
    const uint64_t hc = m_reads.header_count();
    if (hc > specie_core::HIST_MAX_HEIGHT + 1)
      return false;
    for (uint64_t h = 0; h < hc; ++h) {
      if (Cancelled(cancel))
        return false;
      uint8_t id[32];
      if (!m_reads.id_at(h, id))
        return false;
      if (!out.Append(id))
        return false;
    }
    return true;
  }

  storage::HistoryStore::Levels ToLevels(const HistoryArchive& a) const {
    storage::HistoryStore::Levels out;
    for (size_t l = 0;; ++l) {
      std::vector<storage::HistoryStore::Word> lvl;
      for (uint64_t idx = 0;; ++idx) {
        const auto n = a.Node(l, idx);
        if (!n)
          break;
        lvl.push_back(ToWord(*n));
      }
      if (lvl.empty())
        break;
      out.push_back(std::move(lvl));
    }
    return out;
  }

  bool ReadRange(uint64_t from,
                 uint64_t to,
                 std::vector<std::array<uint8_t, 32>>& out,
                 const std::atomic<bool>* cancel = nullptr) const {
    out.clear();
    out.reserve(static_cast<size_t>(to - from));
    for (uint64_t h = from; h < to; ++h) {
      if (Cancelled(cancel))
        return false;
      std::array<uint8_t, 32> id{};
      if (!m_reads.id_at(h, id.data()))
        return false;
      out.push_back(id);
    }
    return true;
  }

  bool StoredPrefixMatches(const storage::HistoryStore::Loaded& L, const HistoryArchive& auth) const {
    if (L.status != storage::HistoryStore::LoadStatus::Loaded)
      return false;
    if (L.count > auth.Count())
      return false;
    const auto r = auth.FrontierAt(L.count);
    if (!r || ToWord(r->root()) != L.root)
      return false;
    for (size_t l = 0; l < L.levels.size(); ++l)
      for (size_t idx = 0; idx < L.levels[l].size(); ++idx) {
        const auto n = auth.Node(l, idx);
        if (!n || ToWord(*n) != L.levels[l][idx])
          return false;
      }
    size_t want_levels = 0;
    {
      uint64_t c = L.count;
      while (want_levels < 64 && (c >> want_levels) != 0)
        ++want_levels;
    }
    if (L.levels.size() != want_levels)
      return false;
    for (size_t l = 0; l < want_levels; ++l)
      if (L.levels[l].size() != static_cast<size_t>(L.count >> l))
        return false;
    return true;
  }

  bool BuildAppendArgs(const HistoryArchive& arc,
                       uint64_t expect_count,
                       storage::HistoryStore::Levels& delta,
                       std::vector<storage::HistoryStore::PeakRef>& peaks) const {
    const uint64_t new_count = arc.Count();
    size_t nlev = 0;
    {
      uint64_t c = new_count;
      while (nlev < 64 && (c >> nlev) != 0)
        ++nlev;
    }
    delta.assign(nlev, {});
    for (size_t l = 0; l < nlev; ++l)
      for (uint64_t idx = (expect_count >> l); idx < (new_count >> l); ++idx) {
        const auto n = arc.Node(l, idx);
        if (!n)
          return false;
        delta[l].push_back(ToWord(*n));
      }
    peaks.clear();
    uint64_t start = 0;
    for (int k = 63; k >= 0; --k) {
      if (((expect_count >> k) & 1) == 0)
        continue;
      const uint64_t idx = start >> k;
      const auto n = arc.Node(static_cast<size_t>(k), idx);
      if (!n)
        return false;
      peaks.push_back(storage::HistoryStore::PeakRef{static_cast<uint8_t>(k), idx, ToWord(*n)});
      start += (1ull << k);
    }
    return true;
  }

  bool PersistExtendFrom(const HistoryArchive& arc,
                         uint64_t expect_count,
                         const storage::HistoryStore::Word& expect_root) {
    if (expect_count == 0)
      return PersistRewriteFrom(arc);
    const auto root = arc.Root();
    if (!root)
      return false;
    storage::HistoryStore::Levels delta;
    std::vector<storage::HistoryStore::PeakRef> peaks;
    if (!BuildAppendArgs(arc, expect_count, delta, peaks))
      return false;
    return m_store.PersistAppend(expect_count, expect_root, delta, peaks, arc.Count(), ToWord(*root));
  }

  bool PersistReorgFrom(const HistoryArchive& arc,
                        uint64_t expect_count,
                        const storage::HistoryStore::Word& expect_root,
                        uint64_t fork_count) {
    if (fork_count == 0)
      return false;
    const auto root = arc.Root();
    if (!root)
      return false;
    storage::HistoryStore::Levels delta;
    std::vector<storage::HistoryStore::PeakRef> peaks;
    if (!BuildAppendArgs(arc, fork_count, delta, peaks))
      return false;
    return m_store.PersistReorg(expect_count, expect_root, fork_count, peaks, delta, arc.Count(), ToWord(*root));
  }

  bool PersistRewriteFrom(const HistoryArchive& arc) {
    const auto root = arc.Root();
    if (!root)
      return false;
    return m_store.PersistRewrite(ToLevels(arc), arc.Count(), ToWord(*root));
  }

  storage::HistoryStore& m_store;
  HistoryChainReads m_reads;
  HistoryArchive m_archive;
  bool m_ready = false;
};

}

#endif
