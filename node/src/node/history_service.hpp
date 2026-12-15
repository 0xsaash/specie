// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// HistoryService: owns the history archive and drives it toward a captured chain ancestry.
// It serves history receipts (proofs that a block is at a given height) against the archive's tip.
// Invariants:
// (1) Immutable ancestry: each drive resolves block ids against one captured HistoryAncestry, never
//     separately locked reads of the live chain, which could mix branches mid-rebuild.
// (2) Own mutex: m_mtx serializes drives and receipt reads, because the store's mutex does not
//     protect the adapter's in-memory archive.
// (3) Off-lock and fail-closed: the O(count) hashing runs here, not under a long cs_main hold. Storage
//     exceptions become a degraded state (serving refused) plus a retry request.
// (4) Actual-tip binding: a receipt is bound to the tip the archive really ends at, advanced only on
//     a successful drive, so after a failed reorg the proof names the old tip.
#ifndef SPECIE_NODE_HISTORY_SERVICE_HPP
#define SPECIE_NODE_HISTORY_SERVICE_HPP

#include <node/history_accumulator.hpp>
#include <storage/history_store.hpp>

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <functional>
#include <mutex>
#include <optional>
#include <vector>

namespace specie::node {

// One immutable header ancestry captured once; all block-id reads resolve against it.
struct HistoryAncestry {
  virtual uint64_t Count() const = 0;
  virtual bool IdAt(uint64_t height, uint8_t out_id32[32]) const = 0;
  virtual ~HistoryAncestry() = default;
};

class HistoryService {
public:
  explicit HistoryService(const std::filesystem::path& datadir)
      : m_store(datadir / "history"),
        m_adapter(
            m_store,
            HistoryChainReads{[this] { return m_cur_anc ? m_cur_anc->Count() : 0; },
                              [this](uint64_t i, uint8_t out[32]) { return m_cur_anc && m_cur_anc->IdAt(i, out); }}) {}

  // Reconciles the archive to the target, choosing recover, connect or reorg; true if up to date.
  bool Drive(const HistoryAncestry& target, const std::atomic<bool>* cancel = nullptr) {
    std::lock_guard<std::mutex> lk(m_mtx);
    if (!m_has_tip || m_degraded)
      return RunDriveLocked([&] { return m_adapter.Recover(cancel); }, target);
    const uint64_t C = m_adapter.Count();
    const uint64_t T = target.Count();
    if (ExtendsCompletedLocked(target, C)) {
      if (T == C) {
        m_needs_retry = false;
        return true;
      }
      return RunDriveLocked([&] { return m_adapter.OnConnect(cancel); }, target);
    }
    const uint64_t fork = FindForkLocked(target, C);
    return RunDriveLocked([&] { return m_adapter.OnReorg(fork, cancel); }, target);
  }

  // Rebuilds the archive from scratch against the ancestry.
  bool Recover(const HistoryAncestry& anc, const std::atomic<bool>* cancel = nullptr) {
    std::lock_guard<std::mutex> lk(m_mtx);
    return RunDriveLocked([&] { return m_adapter.Recover(cancel); }, anc);
  }
  // Extends the archive by the blocks the ancestry adds.
  bool OnConnect(const HistoryAncestry& anc, const std::atomic<bool>* cancel = nullptr) {
    std::lock_guard<std::mutex> lk(m_mtx);
    return RunDriveLocked([&] { return m_adapter.OnConnect(cancel); }, anc);
  }
  // Rewinds the archive to fork_count leaves and re-extends it along the ancestry.
  bool OnReorg(const HistoryAncestry& anc, uint64_t fork_count, const std::atomic<bool>* cancel = nullptr) {
    std::lock_guard<std::mutex> lk(m_mtx);
    return RunDriveLocked([&] { return m_adapter.OnReorg(fork_count, cancel); }, anc);
  }

  // A receipt for one height: tip id, frontier size, anchored root and sibling path.
  struct Proof {
    std::array<uint8_t, 32> tip_id{};
    uint64_t count = 0;
    W12 hist_root{};
    uint64_t height = 0;
    std::vector<W12> path;
  };
  // Builds a receipt against the archive's actual tip; nullopt if busy, degraded or out of range.
  std::optional<Proof> ServeProof(uint64_t height) const {
    std::unique_lock<std::mutex> lk(m_mtx, std::try_to_lock);
    if (!lk.owns_lock())
      return std::nullopt;
    if (m_degraded || !m_has_tip)
      return std::nullopt;
    const uint64_t count = m_adapter.Count();
    if (height >= count)
      return std::nullopt;
    const auto anchor = m_adapter.AuthenticatedRootAt(count);
    if (!anchor)
      return std::nullopt;
    const auto rc = m_adapter.BuildReceipt(height, count, *anchor);
    if (!rc)
      return std::nullopt;
    Proof p;
    p.tip_id = m_tip_id;
    p.count = rc->count;
    p.hist_root = rc->root;
    p.height = rc->height;
    p.path = rc->path;
    return p;
  }

  // Builds a receipt against a specific tip; refused unless that tip is on this branch.
  std::optional<Proof> ServeProofAtTip(uint64_t height,
                                       uint64_t count,
                                       const std::array<uint8_t, 32>& want_tip_id) const {
    std::unique_lock<std::mutex> lk(m_mtx, std::try_to_lock);
    if (!lk.owns_lock())
      return std::nullopt;
    if (m_degraded || !m_has_tip)
      return std::nullopt;
    if (count == 0 || count > m_adapter.Count() || height >= count)
      return std::nullopt;
    W12 want_leaf{};
    specie_core::hist_leaf(want_tip_id.data(), want_leaf.data());
    const auto lc = m_adapter.Archive().LeafAt(count - 1);
    if (!lc || *lc != want_leaf)
      return std::nullopt;
    const auto anchor = m_adapter.AuthenticatedRootAt(count);
    if (!anchor)
      return std::nullopt;
    const auto rc = m_adapter.BuildReceipt(height, count, *anchor);
    if (!rc)
      return std::nullopt;
    Proof p;
    p.tip_id = want_tip_id;
    p.count = rc->count;
    p.hist_root = rc->root;
    p.height = rc->height;
    p.path = rc->path;
    return p;
  }

  // Returns the authenticated root for count leaves ending at want_tip_id in O(log count).
  std::optional<W12> RootAtCount(uint64_t count, const std::array<uint8_t, 32>& want_tip_id) const {
    std::unique_lock<std::mutex> lk(m_mtx, std::try_to_lock);
    if (!lk.owns_lock())
      return std::nullopt;
    if (m_degraded || !m_has_tip)
      return std::nullopt;
    if (count == 0 || count > m_adapter.Count())
      return std::nullopt;
    W12 want_leaf{};
    specie_core::hist_leaf(want_tip_id.data(), want_leaf.data());
    const auto lc = m_adapter.Archive().LeafAt(count - 1);
    if (!lc || *lc != want_leaf)
      return std::nullopt;
    return m_adapter.AuthenticatedRootAt(count);
  }

  bool Degraded() const {
    std::lock_guard<std::mutex> lk(m_mtx);
    return m_degraded;
  }
  bool NeedsRetry() const {
    std::lock_guard<std::mutex> lk(m_mtx);
    return m_needs_retry;
  }
  uint64_t Count() const {
    std::lock_guard<std::mutex> lk(m_mtx);
    return m_adapter.Count();
  }

  storage::HistoryStore& StoreForTest() { return m_store; }
  void SetDriveMidHookForTest(std::function<void()> h) { m_drive_mid_hook = std::move(h); }

private:
  bool ExtendsCompletedLocked(const HistoryAncestry& target, uint64_t C) const {
    if (C == 0)
      return true;
    if (target.Count() < C)
      return false;
    uint8_t id[32];
    if (!target.IdAt(C - 1, id))
      return false;
    W12 leaf{};
    specie_core::hist_leaf(id, leaf.data());
    const auto lc = m_adapter.Archive().LeafAt(C - 1);
    return lc && *lc == leaf;
  }
  uint64_t FindForkLocked(const HistoryAncestry& target, uint64_t C) const {
    uint64_t h = std::min<uint64_t>(C, target.Count());
    while (h > 0) {
      uint8_t id[32];
      if (!target.IdAt(h - 1, id))
        return 0;
      W12 leaf{};
      specie_core::hist_leaf(id, leaf.data());
      const auto lc = m_adapter.Archive().LeafAt(h - 1);
      if (lc && *lc == leaf)
        return h;
      --h;
    }
    return 0;
  }

  template <typename Fn> bool RunDriveLocked(Fn&& fn, const HistoryAncestry& anc) {
    const uint64_t tcount = anc.Count();
    std::array<uint8_t, 32> captured_tip{};
    const bool captured_has = (tcount > 0);
    if (captured_has) {
      uint8_t id[32];
      if (!anc.IdAt(tcount - 1, id)) {
        m_needs_retry = true;
        return false;
      }
      std::memcpy(captured_tip.data(), id, 32);
    }
    // The tip identity is captured before any mutation, so a successful drive publishes it
    // and never a post-mutation re-read that could leave the new archive labelled with the old tip.
    m_cur_anc = &anc;
    if (m_drive_mid_hook)
      m_drive_mid_hook();
    bool ok = false;
    try {
      ok = fn();
    } catch (...) {
      m_cur_anc = nullptr;
      m_degraded = true;
      m_needs_retry = true;
      return false;
    }
    m_cur_anc = nullptr;
    if (ok) {
      m_tip_id = captured_tip;
      m_has_tip = captured_has;
      m_degraded = false;
      m_needs_retry = false;
      return true;
    }
    m_needs_retry = true;
    if (!m_adapter.Ready())
      m_degraded = true;
    return false;
  }

  mutable std::mutex m_mtx;
  storage::HistoryStore m_store;
  HistoryAccumulator m_adapter;
  const HistoryAncestry* m_cur_anc = nullptr;
  std::array<uint8_t, 32> m_tip_id{};
  bool m_has_tip = false;
  bool m_degraded = false;
  bool m_needs_retry = false;
  std::function<void()> m_drive_mid_hook;
};

}

#endif
