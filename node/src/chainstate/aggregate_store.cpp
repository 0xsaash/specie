// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Durable on-disk store of aggregate proofs, one file per ancestor block hash.
//
// Each aggregate is kept as <ancestor-hex>.agg inside the store directory. Writes go to a temporary
// file that is flushed, committed to disk, then atomically renamed, and the directory entry is
// committed too, so a crash loses a whole aggregate rather than leaving a torn file under a
// committed name. Writes and reads refuse anything above the consensus aggregate size cap.

#include "chainstate/aggregate_store.hpp"

#include <consensus/consensus_constants.h>
#include <util/fs_helpers.h>

#include <cstdio>
#include <fstream>
#include <system_error>

#include <fcntl.h>
#include <unistd.h>

namespace specie::chainstate {

namespace fs = std::filesystem;

AggregateStore::AggregateStore(fs::path dir) : m_dir(std::move(dir)) {
  std::error_code ec;
  fs::create_directories(m_dir, ec);
}

fs::path AggregateStore::PathFor(const uint256& ancestor) const {
  return m_dir / (ancestor.GetHex() + ".agg");
}

bool AggregateStore::PublishedLocked(const uint256& ancestor) const {
  if (m_unpublished.contains(ancestor))
    return false;
  // A prior process may have stopped between rename and directory sync.
  if (!m_directory_confirmed)
    m_directory_confirmed = DirectoryCommit(m_dir);
  return m_directory_confirmed;
}

// Durably stores `agg` under `ancestor`; false if over the size cap or on I/O failure.
bool AggregateStore::Write(const uint256& ancestor, std::span<const uint8_t> agg) {
  // Producers store their own bytes unverified; an over-cap aggregate would later fail verification
  // and be erased, desyncing store and cursor.
  if (agg.size() > static_cast<size_t>(specie::consensus::MAX_AGG_SIZE))
    return false;
  const fs::path final = PathFor(ancestor);
  const fs::path tmp = final.string() + ".tmp";
  std::lock_guard lock(m_mutex);
  {
    std::ofstream f(tmp, std::ios::binary | std::ios::trunc);
    if (!f)
      return false;
    if (!agg.empty())
      f.write(reinterpret_cast<const char*>(agg.data()), static_cast<std::streamsize>(agg.size()));
    f.flush();
    if (!f) {
      f.close();
      std::error_code ig;
      fs::remove(tmp, ig);
      return false;
    }
  }
  {
    FILE* fp = std::fopen(tmp.c_str(), "rb");
    if (!fp) {
      std::error_code ig;
      fs::remove(tmp, ig);
      return false;
    }
    if (!FileCommit(fp)) {
      std::fclose(fp);
      std::error_code ig;
      fs::remove(tmp, ig);
      return false;
    }
    std::fclose(fp);
  }
  std::error_code ec;
  const auto [pending, inserted] = m_unpublished.insert(ancestor);
  fs::rename(tmp, final, ec);
  if (ec) {
    if (inserted)
      m_unpublished.erase(pending);
    std::error_code ig;
    fs::remove(tmp, ig);
    return false;
  }
  // The rename is atomic but not durable until the directory entry is committed.
  if (!DirectoryCommit(m_dir))
    return false;
  m_directory_confirmed = true;
  m_unpublished.erase(pending);
  return true;
}

// Reads the aggregate for `ancestor` into `out`; false if absent, over-cap or unreadable.
bool AggregateStore::Read(const uint256& ancestor, std::vector<uint8_t>& out) const {
  std::unique_lock lock(m_mutex);
  if (!PublishedLocked(ancestor))
    return false;
  std::ifstream f(PathFor(ancestor), std::ios::binary | std::ios::ate);
  lock.unlock();
  if (!f)
    return false;
  const std::streamoff n = f.tellg();
  if (n < 0)
    return false;
  if (n > static_cast<std::streamoff>(specie::consensus::MAX_AGG_SIZE))
    return false;
  out.resize(static_cast<size_t>(n));
  f.seekg(0);
  if (n > 0 && !f.read(reinterpret_cast<char*>(out.data()), n))
    return false;
  return true;
}

// True if a file exists for `ancestor`.
bool AggregateStore::Has(const uint256& ancestor) const {
  std::lock_guard lock(m_mutex);
  std::error_code ec;
  return PublishedLocked(ancestor) && fs::exists(PathFor(ancestor), ec) && !ec;
}

// Size in bytes of a servable aggregate, or nullopt if absent or over the cap.
std::optional<uint64_t> AggregateStore::Size(const uint256& ancestor) const {
  std::lock_guard lock(m_mutex);
  if (!PublishedLocked(ancestor))
    return std::nullopt;
  const fs::path p = PathFor(ancestor);
  std::error_code ec;
  const fs::file_status st = fs::status(p, ec);
  if (ec || !fs::is_regular_file(st))
    return std::nullopt;
  const std::uintmax_t n = fs::file_size(p, ec);
  if (ec)
    return std::nullopt;
  if (n > static_cast<std::uintmax_t>(specie::consensus::MAX_AGG_SIZE))
    return std::nullopt;
  return static_cast<uint64_t>(n);
}

// Removes the aggregate for `ancestor`; true iff a file was removed.
bool AggregateStore::Erase(const uint256& ancestor) {
  std::lock_guard lock(m_mutex);
  std::error_code ec;
  const bool removed = fs::remove(PathFor(ancestor), ec);
  if (ec)
    m_unpublished.insert(ancestor);
  else
    m_unpublished.erase(ancestor);
  return removed;
}

}
