// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of HistoryStore on top of the vendored LevelDB wrapper.
// Keys are a one-byte tag plus big-endian fields: 'G' the active-generation pointer, 'M'+gen a
// (count, root) marker, and 'n'+gen+level+index a 48-byte tree node. A rewrite writes a whole new
// generation, then flips 'G'; older generations are garbage-collected after the flip.

#include <storage/history_store.hpp>

#include <dbwrapper.h>

#include <cstring>
#include <stdexcept>
#include <string>

namespace specie::storage {

namespace {

using Bytes = std::vector<uint8_t>;
using Word = HistoryStore::Word;
using Levels = HistoryStore::Levels;

void PushU64BE(std::string& k, uint64_t v) {
  for (int i = 7; i >= 0; --i)
    k.push_back(static_cast<char>((v >> (8 * i)) & 0xff));
}

std::string KeyGenPointer() {
  return std::string(1, 'G');
}
std::string KeyMarker(uint64_t gen) {
  std::string k(1, 'M');
  PushU64BE(k, gen);
  return k;
}
std::string KeyNode(uint64_t gen, size_t level, uint64_t index) {
  std::string k(1, 'n');
  PushU64BE(k, gen);
  k.push_back(static_cast<char>(level & 0xff));
  PushU64BE(k, index);
  return k;
}

size_t LevelsForCount(uint64_t count) {
  size_t n = 0;
  while (n < 64 && (count >> n) != 0)
    ++n;
  return n;
}

bool ValidTree(const Levels& levels, uint64_t count) {
  if (count > HistoryStore::kMaxCount)
    return false;
  if (levels.size() != LevelsForCount(count))
    return false;
  for (size_t l = 0; l < levels.size(); ++l)
    if (levels[l].size() != static_cast<size_t>(count >> l))
      return false;
  return true;
}

Bytes EncodeMarker(uint64_t count, const Word& root) {
  Bytes v(8 + 48);
  for (int i = 0; i < 8; ++i)
    v[i] = static_cast<uint8_t>((count >> (8 * i)) & 0xff);
  std::memcpy(v.data() + 8, root.data(), 48);
  return v;
}
bool DecodeMarker(const Bytes& v, uint64_t& count, Word& root) {
  if (v.size() != 8 + 48)
    return false;
  count = 0;
  for (int i = 0; i < 8; ++i)
    count |= static_cast<uint64_t>(v[i]) << (8 * i);
  std::memcpy(root.data(), v.data() + 8, 48);
  return true;
}
Bytes WordBytes(const Word& w) {
  return Bytes(w.begin(), w.end());
}
Bytes GenPointerBytes(uint64_t gen) {
  Bytes v(8);
  for (int i = 0; i < 8; ++i)
    v[i] = static_cast<uint8_t>((gen >> (8 * i)) & 0xff);
  return v;
}

}

struct HistoryStore::Impl {
  CDBWrapper db;
  explicit Impl(const DBParams& p) : db(p) {}
};

HistoryStore::HistoryStore(const std::filesystem::path& dir, bool memory_only, bool wipe) {
  DBParams p{
      .path = dir,
      .cache_bytes = size_t{4} << 20,
      .memory_only = memory_only,
      .wipe_data = wipe,
      .obfuscate = false,
  };
  m_impl = std::make_unique<Impl>(p);

  Bytes gv;
  const bool read_ok = m_impl->db.Read(KeyGenPointer(), gv);
  if (!read_ok) {
    if (m_impl->db.Exists(KeyGenPointer())) {
      m_corrupt = true;
      m_gen = 0;
      return;
    }
    m_gen = 0;
    return;
  }
  if (gv.size() != 8) {
    m_corrupt = true;
    m_gen = 0;
    return;
  }
  uint64_t gen = 0;
  for (int i = 0; i < 8; ++i)
    gen |= static_cast<uint64_t>(gv[i]) << (8 * i);
  m_gen = gen;
  if (gen == 0) {
    m_corrupt = true;
    return;
  }
  Bytes mv;
  uint64_t c = 0;
  Word r{};
  if (!m_impl->db.Read(KeyMarker(gen), mv) || !DecodeMarker(mv, c, r) || c > kMaxCount) {
    m_corrupt = true;
    return;
  }
  m_count = c;
  m_root = r;
}

HistoryStore::~HistoryStore() = default;

uint64_t HistoryStore::Generation() const {
  std::lock_guard<std::mutex> lk(m_mu);
  return m_gen;
}
bool HistoryStore::Corrupt() const {
  std::lock_guard<std::mutex> lk(m_mu);
  return m_corrupt;
}

HistoryStore::Loaded HistoryStore::Load() {
  std::lock_guard<std::mutex> lk(m_mu);
  Loaded out;
  if (m_corrupt) {
    out.status = LoadStatus::Corrupt;
    return out;
  }
  if (m_gen == 0) {
    out.status = LoadStatus::Fresh;
    return out;
  }

  Bytes mv;
  uint64_t count = 0;
  Word root{};
  if (!m_impl->db.Read(KeyMarker(m_gen), mv) || !DecodeMarker(mv, count, root) || count > kMaxCount) {
    m_corrupt = true;
    out.status = LoadStatus::Corrupt;
    return out;
  }
  const size_t n = LevelsForCount(count);
  out.levels.resize(n);
  for (size_t l = 0; l < n; ++l) {
    const uint64_t cnt = count >> l;
    out.levels[l].resize(static_cast<size_t>(cnt));
    for (uint64_t idx = 0; idx < cnt; ++idx) {
      Bytes nv;
      if (!m_impl->db.Read(KeyNode(m_gen, l, idx), nv) || nv.size() != 48) {
        m_corrupt = true;
        out.status = LoadStatus::Corrupt;
        out.levels.clear();
        return out;
      }
      std::memcpy(out.levels[l][static_cast<size_t>(idx)].data(), nv.data(), 48);
    }
  }
  m_count = count;
  m_root = root;
  out.status = LoadStatus::Loaded;
  out.count = count;
  out.root = root;
  return out;
}

bool HistoryStore::PersistAppend(uint64_t expect_count,
                                 const Word& expect_root,
                                 const Levels& delta,
                                 const std::vector<PeakRef>& prefix_peaks,
                                 uint64_t new_count,
                                 const Word& new_root) {
  std::lock_guard<std::mutex> lk(m_mu);
  if (m_test_throw_next_append) {
    m_test_throw_next_append = false;
    throw std::runtime_error("history_store: injected append exception (test)");
  }
  if (m_test_fail_next_append) {
    m_test_fail_next_append = false;
    return false;
  }
  if (m_corrupt)
    return false;
  if (m_gen == 0)
    return false;
  if (m_count != expect_count || m_root != expect_root)
    return false;
  if (new_count <= expect_count || new_count > kMaxCount)
    return false;

  if (delta.size() != LevelsForCount(new_count))
    return false;
  for (size_t l = 0; l < delta.size(); ++l)
    if (delta[l].size() != static_cast<size_t>((new_count >> l) - (expect_count >> l)))
      return false;

  {
    uint64_t start = 0;
    size_t pi = 0;
    for (int k = 63; k >= 0; --k) {
      if (((expect_count >> k) & 1) == 0)
        continue;
      const uint64_t idx = start >> k;
      if (pi >= prefix_peaks.size() || prefix_peaks[pi].level != static_cast<uint8_t>(k) ||
          prefix_peaks[pi].index != idx)
        return false;
      Bytes sv;
      if (!m_impl->db.Read(KeyNode(m_gen, static_cast<size_t>(k), idx), sv) || sv.size() != 48)
        return false;
      if (std::memcmp(prefix_peaks[pi].word.data(), sv.data(), 48) != 0)
        return false;
      start += (1ull << k);
      ++pi;
    }
    if (pi != prefix_peaks.size())
      return false;
  }

  CDBBatch batch(m_impl->db);
  for (size_t l = 0; l < delta.size(); ++l) {
    const uint64_t base = (expect_count >> l);
    for (size_t i = 0; i < delta[l].size(); ++i)
      batch.Write(KeyNode(m_gen, l, base + i), WordBytes(delta[l][i]));
  }
  batch.Write(KeyMarker(m_gen), EncodeMarker(new_count, new_root));
  m_impl->db.WriteBatch(batch, true);
  m_count = new_count;
  m_root = new_root;
  return true;
}

bool HistoryStore::PersistReorg(uint64_t expect_count,
                                const Word& expect_root,
                                uint64_t fork_count,
                                const std::vector<PeakRef>& fork_peaks,
                                const Levels& delta,
                                uint64_t new_count,
                                const Word& new_root) {
  std::lock_guard<std::mutex> lk(m_mu);
  if (m_test_throw_next_append) {
    m_test_throw_next_append = false;
    throw std::runtime_error("history_store: injected reorg exception (test)");
  }
  if (m_test_fail_next_append) {
    m_test_fail_next_append = false;
    return false;
  }
  if (m_corrupt || m_gen == 0)
    return false;
  if (m_count != expect_count || m_root != expect_root)
    return false;
  if (fork_count == 0 || fork_count > expect_count || fork_count > new_count || new_count > kMaxCount)
    return false;

  const size_t new_levels = LevelsForCount(new_count);
  if (delta.size() != new_levels)
    return false;
  for (size_t l = 0; l < new_levels; ++l)
    if (delta[l].size() != static_cast<size_t>((new_count >> l) - (fork_count >> l)))
      return false;

  {
    uint64_t start = 0;
    size_t pi = 0;
    for (int k = 63; k >= 0; --k) {
      if (((fork_count >> k) & 1) == 0)
        continue;
      const uint64_t idx = start >> k;
      if (pi >= fork_peaks.size() || fork_peaks[pi].level != static_cast<uint8_t>(k) || fork_peaks[pi].index != idx)
        return false;
      Bytes sv;
      if (!m_impl->db.Read(KeyNode(m_gen, static_cast<size_t>(k), idx), sv) || sv.size() != 48)
        return false;
      if (std::memcmp(fork_peaks[pi].word.data(), sv.data(), 48) != 0)
        return false;
      start += (1ull << k);
      ++pi;
    }
    if (pi != fork_peaks.size())
      return false;
  }

  CDBBatch batch(m_impl->db);
  const size_t old_levels = LevelsForCount(expect_count);
  for (size_t l = 0; l < old_levels; ++l) {
    const uint64_t old_end = expect_count >> l;
    const uint64_t new_end = (l < new_levels) ? (new_count >> l) : 0;
    const uint64_t erase_from = std::max<uint64_t>(fork_count >> l, new_end);
    for (uint64_t idx = erase_from; idx < old_end; ++idx)
      batch.Erase(KeyNode(m_gen, l, idx));
  }
  for (size_t l = 0; l < new_levels; ++l) {
    const uint64_t base = fork_count >> l;
    for (size_t i = 0; i < delta[l].size(); ++i)
      batch.Write(KeyNode(m_gen, l, base + i), WordBytes(delta[l][i]));
  }
  batch.Write(KeyMarker(m_gen), EncodeMarker(new_count, new_root));
  m_impl->db.WriteBatch(batch, true);
  m_count = new_count;
  m_root = new_root;
  return true;
}

bool HistoryStore::PersistRewrite(const Levels& levels, uint64_t count, const Word& root) {
  std::lock_guard<std::mutex> lk(m_mu);
  return RewriteLocked(levels, count, root);
}

bool HistoryStore::RewriteLocked(const Levels& levels, uint64_t count, const Word& root) {
  if (!ValidTree(levels, count))
    return false;
  const uint64_t gen_new = m_gen + 1;

  {
    CDBBatch batch(m_impl->db);
    size_t pending = 0;
    for (size_t l = 0; l < levels.size(); ++l)
      for (uint64_t idx = 0; idx < (count >> l); ++idx) {
        batch.Write(KeyNode(gen_new, l, idx), WordBytes(levels[l][static_cast<size_t>(idx)]));
        if (++pending >= 4096) {
          m_impl->db.WriteBatch(batch, false);
          batch.Clear();
          pending = 0;
        }
      }
    if (pending)
      m_impl->db.WriteBatch(batch, false);
  }
  m_impl->db.Write(KeyMarker(gen_new), EncodeMarker(count, root), true);
  if (m_test_stop_before_flip)
    return true;
  m_impl->db.Write(KeyGenPointer(), GenPointerBytes(gen_new), true);

  const uint64_t gen_old = m_gen;
  m_gen = gen_new;
  m_count = count;
  m_root = root;
  m_corrupt = false;

  for (uint64_t g = gen_old; g > 1;) {
    --g;
    if (!m_impl->db.Exists(KeyMarker(g)))
      break;
    GcGeneration(g);
  }
  return true;
}

void HistoryStore::GcGeneration(uint64_t gen) {
  if (gen == 0)
    return;
  Bytes mv;
  uint64_t count = 0;
  Word root{};
  if (!m_impl->db.Read(KeyMarker(gen), mv) || !DecodeMarker(mv, count, root))
    return;
  if (count > kMaxCount) {
    m_impl->db.Erase(KeyMarker(gen));
    return;
  }
  CDBBatch batch(m_impl->db);
  size_t pending = 0;
  for (size_t l = 0; l < LevelsForCount(count); ++l)
    for (uint64_t idx = 0; idx < (count >> l); ++idx) {
      batch.Erase(KeyNode(gen, l, idx));
      if (++pending >= 4096) {
        m_impl->db.WriteBatch(batch, false);
        batch.Clear();
        pending = 0;
      }
    }
  batch.Erase(KeyMarker(gen));
  m_impl->db.WriteBatch(batch, false);
}

void HistoryStore::SetStopBeforeFlipForTest(bool stop) {
  std::lock_guard<std::mutex> lk(m_mu);
  m_test_stop_before_flip = stop;
}

std::optional<std::pair<uint64_t, HistoryStore::Word>> HistoryStore::ReadGenerationMarkerForTest(uint64_t gen) const {
  std::lock_guard<std::mutex> lk(m_mu);
  Bytes mv;
  uint64_t count = 0;
  Word root{};
  if (!m_impl->db.Read(KeyMarker(gen), mv) || !DecodeMarker(mv, count, root))
    return std::nullopt;
  return std::make_pair(count, root);
}

void HistoryStore::WriteRawMarkerForTest(uint64_t gen, uint64_t count, const Word& root) {
  std::lock_guard<std::mutex> lk(m_mu);
  m_impl->db.Write(KeyMarker(gen), EncodeMarker(count, root), true);
}

void HistoryStore::WriteRawGenPointerForTest(const std::vector<uint8_t>& raw) {
  std::lock_guard<std::mutex> lk(m_mu);
  m_impl->db.Write(KeyGenPointer(), raw, true);
}

void HistoryStore::WriteUndecodableGenPointerForTest() {
  std::lock_guard<std::mutex> lk(m_mu);
  m_impl->db.Write(KeyGenPointer(), uint8_t{0xFF}, true);
}

void HistoryStore::WriteRawNodeForTest(size_t level, uint64_t index, const Word& w) {
  std::lock_guard<std::mutex> lk(m_mu);
  m_impl->db.Write(KeyNode(m_gen, level, index), WordBytes(w), true);
}

void HistoryStore::EraseNodeForTest(size_t level, uint64_t index) {
  std::lock_guard<std::mutex> lk(m_mu);
  m_impl->db.Erase(KeyNode(m_gen, level, index));
}

void HistoryStore::SetFailNextAppendForTest(bool fail) {
  std::lock_guard<std::mutex> lk(m_mu);
  m_test_fail_next_append = fail;
}

void HistoryStore::SetThrowNextAppendForTest(bool thr) {
  std::lock_guard<std::mutex> lk(m_mu);
  m_test_throw_next_append = thr;
}

}
