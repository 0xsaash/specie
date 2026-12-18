// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// HistoryArchive: the in-memory accumulator of block ids (levels of hashes) with receipt building.
//
// This is the algorithmic core and the single source of the append, truncate and receipt rules. It
// delegates every hash to the vendored specie_core primitive. It holds no chain authority and is
// rebuildable from the header ancestry.
//
// Corruption contract: the archive's own nodes cannot anchor themselves, since a leaf checked against
// a frontier built from the same stored nodes is circular. BuildReceipt therefore requires an
// independently established expected_root for the requested count. A loaded archive is validated
// (capacity, level structure, canonical limbs) before it may serve or append.
#ifndef SPECIE_NODE_HISTORY_ARCHIVE_HPP
#define SPECIE_NODE_HISTORY_ARCHIVE_HPP

#include <consensus/history_w24.hpp>
#include <consensus/koalabear.hpp>

#include <cstdint>
#include <optional>
#include <vector>

namespace specie::node {

using specie_core::W12;

// Membership receipt: leaf at height lies in the frontier of count blocks under root via path.
struct HistoryReceipt {
  uint64_t count = 0;
  W12 root{};
  uint64_t height = 0;
  std::vector<W12> path;
};

class HistoryArchive {
public:
  uint64_t Count() const { return m_count; }
  bool Empty() const { return m_count == 0; }
  // True when the archive may serve and append; false after an invalid or incomplete load.
  bool Valid() const { return m_valid; }

  // Leaf hash at chronological position i; nullopt if out of range or absent.
  std::optional<W12> LeafAt(uint64_t i) const {
    if (i >= m_count || m_levels.empty() || i >= m_levels[0].size())
      return std::nullopt;
    return m_levels[0][static_cast<size_t>(i)];
  }
  // Internal node at level and index; nullopt if absent.
  std::optional<W12> Node(size_t level, uint64_t index) const {
    if (level >= m_levels.size() || index >= m_levels[level].size())
      return std::nullopt;
    return m_levels[level][static_cast<size_t>(index)];
  }
  const std::vector<W12>& Leaves() const {
    static const std::vector<W12> kEmpty;
    return m_levels.empty() ? kEmpty : m_levels[0];
  }

  // Appends a block id at the next position; false if invalid or at capacity, leaving it unchanged.
  bool Append(const uint8_t* id32) {
    if (!m_valid)
      return false;
    if (m_count > specie_core::HIST_MAX_HEIGHT)
      return false;
    W12 leaf{};
    specie_core::hist_leaf(id32, leaf.data());
    if (m_levels.empty())
      m_levels.resize(1);
    m_levels[0].push_back(leaf);
    for (size_t lv = 0; lv < m_levels.size(); ++lv) {
      const size_t len = m_levels[lv].size();
      if (len % 2 != 0)
        break;
      W12 parent{};
      specie_core::hist_node(m_levels[lv][len - 2].data(), m_levels[lv][len - 1].data(), parent.data());
      if (lv + 1 == m_levels.size())
        m_levels.emplace_back();
      m_levels[lv + 1].push_back(parent);
    }
    ++m_count;
    return true;
  }

  // Drops leaves and nodes beyond new_count, keeping the shared prefix.
  void TruncateTo(uint64_t new_count) {
    if (!m_valid || new_count >= m_count)
      return;
    for (size_t lv = 0; lv < m_levels.size() && lv < 64; ++lv) {
      const uint64_t keep = new_count >> lv;
      if (keep < m_levels[lv].size())
        m_levels[lv].resize(static_cast<size_t>(keep));
    }
    while (m_levels.size() > 1 && m_levels.back().empty())
      m_levels.pop_back();
    if (!m_levels.empty() && m_levels[0].empty())
      m_levels.clear();
    m_count = new_count;
  }

  // Loads stored levels and validates them; an incomplete load is marked not serve-ready.
  bool LoadFromNodes(std::vector<std::vector<W12>> levels, uint64_t count) {
    m_levels = std::move(levels);
    m_count = count;
    m_valid = CheckInvariants();
    return m_valid;
  }

  // Re-derives all upper levels from the stored leaves and revalidates.
  void Rebuild() {
    if (m_levels.empty() || m_levels[0].empty()) {
      m_levels.clear();
      m_count = 0;
      m_valid = true;
      return;
    }
    std::vector<std::vector<W12>> levels;
    levels.push_back(m_levels[0]);
    for (size_t lv = 0;; ++lv) {
      const size_t len = levels[lv].size();
      if (len < 2)
        break;
      std::vector<W12> up;
      up.reserve(len / 2);
      for (size_t i = 0; i + 1 < len; i += 2) {
        W12 p{};
        specie_core::hist_node(levels[lv][i].data(), levels[lv][i + 1].data(), p.data());
        up.push_back(p);
      }
      levels.push_back(std::move(up));
    }
    m_count = levels[0].size();
    m_levels = std::move(levels);
    m_valid = CheckInvariants();
  }

  // Frontier of the first count leaves; nullopt if beyond the archive or a peak is absent.
  std::optional<specie_core::HistFrontier> FrontierAt(uint64_t count) const {
    if (!m_valid || count > m_count || count > specie_core::HIST_MAX_COUNT)
      return std::nullopt;
    specie_core::HistFrontier f;
    f.count = count;
    uint64_t start = 0;
    for (int k = specie_core::HIST_PEAKS - 1; k >= 0; --k) {
      if (((count >> k) & 1) == 0)
        continue;
      const uint64_t idx = start >> k;
      if (k >= static_cast<int>(m_levels.size()) || idx >= m_levels[k].size())
        return std::nullopt;
      f.peaks[k] = m_levels[k][static_cast<size_t>(idx)];
      start += (1ull << k);
    }
    return f;
  }
  std::optional<specie_core::HistFrontier> Frontier() const { return FrontierAt(m_count); }

  // Frontier root at the live count; nullopt when FrontierAt fails.
  std::optional<W12> Root() const {
    const auto f = Frontier();
    if (!f)
      return std::nullopt;
    return f->root();
  }

  // Builds a receipt for height h at count, only if the stored nodes reproduce expected_root.
  std::optional<HistoryReceipt> BuildReceipt(uint64_t h, uint64_t count, const W12& expected_root) const {
    if (count > m_count || h >= count)
      return std::nullopt;
    const auto fo = FrontierAt(count);
    if (!fo)
      return std::nullopt;
    const specie_core::HistFrontier& f = *fo;
    // Rejects any mismatch between the stored archive frontier and expected_root; gethistoryproof
    // additionally checks served receipts against the aggregate's frontier when a verifier is wired.
    if (f.root() != expected_root)
      return std::nullopt;
    int k = -1;
    uint64_t start = 0;
    if (!f.covering_peak(h, k, start))
      return std::nullopt;
    HistoryReceipt rc;
    rc.count = count;
    rc.root = expected_root;
    rc.height = h;
    rc.path.reserve(static_cast<size_t>(k));
    for (int l = 0; l < k; ++l) {
      const uint64_t sib = (h >> l) ^ 1ull;
      if (l >= static_cast<int>(m_levels.size()) || sib >= m_levels[l].size())
        return std::nullopt;
      rc.path.push_back(m_levels[l][static_cast<size_t>(sib)]);
    }
    const auto leaf = LeafAt(h);
    if (!leaf)
      return std::nullopt;
    if (!f.verify_leaf_at(h, leaf->data(), rc.path))
      return std::nullopt;
    return rc;
  }

private:
  static size_t LevelsForCount(uint64_t count) {
    size_t n = 0;
    while (n < 64 && (count >> n) != 0)
      ++n;
    return n;
  }
  static bool CanonicalWord(const W12& w) {
    for (uint32_t limb : w)
      if (limb >= specie_core::KB::P)
        return false;
    return true;
  }
  bool CheckInvariants() const {
    if (m_count > specie_core::HIST_MAX_COUNT)
      return false;
    if (m_levels.size() != LevelsForCount(m_count))
      return false;
    for (size_t l = 0; l < m_levels.size(); ++l) {
      if (m_levels[l].size() != static_cast<size_t>(m_count >> l))
        return false;
      for (const W12& w : m_levels[l])
        if (!CanonicalWord(w))
          return false;
    }
    return true;
  }

  std::vector<std::vector<W12>> m_levels;
  uint64_t m_count = 0;
  bool m_valid = true;
};

}

#endif
