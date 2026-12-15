// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Durable restart pointer for the fold producer.
// A small sidecar next to the producer's trailing coin state, recording the (height, hash) that state
// is at, so a restart resumes there instead of replaying from 0. The hash is kept because reverting an
// abandoned branch after a reorg during downtime must walk that branch's hash.
//
// It is written after a successful checkpoint, so a crash can leave the pointer lower or absent but
// never overstate it. A lagging or stale pointer is caught at load by a bounded state-root probe,
// which wipes and rebuilds from 0, so resuming is never worse than a full replay.
//
// Format: 40 bytes = u64 LE height | 32-byte hash. A short, absent or negative-height file reads as
// "no pointer".
#ifndef SPECIE_NODE_PRODUCER_POINTER_HPP
#define SPECIE_NODE_PRODUCER_POINTER_HPP

#include <uint256.h>
#include <util/fs_helpers.h>

#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <string>
#include <system_error>

namespace specie::node {

inline std::filesystem::path ProducerPointerPath(const std::filesystem::path& pdir) {
  return pdir / "pointer";
}

// Reads the pointer; returns false and leaves outputs untouched if absent or malformed.
inline bool ReadProducerPointer(const std::filesystem::path& pdir, int64_t& height_out, uint256& hash_out) {
  std::ifstream f(ProducerPointerPath(pdir), std::ios::binary);
  if (!f)
    return false;
  std::array<char, 40> buf{};
  f.read(buf.data(), 40);
  if (f.gcount() != 40)
    return false;
  int64_t h = 0;
  for (int i = 0; i < 8; ++i)
    h |= static_cast<int64_t>(static_cast<uint8_t>(buf[i])) << (8 * i);
  if (h < 0)
    return false;
  height_out = h;
  std::memcpy(hash_out.begin(), buf.data() + 8, 32);
  return true;
}

// Atomically and durably replaces the pointer; on any failure the old pointer is kept.
inline void WriteProducerPointer(const std::filesystem::path& pdir, int64_t height, const uint256& hash) {
  std::array<char, 40> buf{};
  for (int i = 0; i < 8; ++i)
    buf[i] = static_cast<char>((static_cast<uint64_t>(height) >> (8 * i)) & 0xff);
  std::memcpy(buf.data() + 8, hash.begin(), 32);
  const std::filesystem::path path = ProducerPointerPath(pdir);
  const std::string tmp = path.string() + ".tmp";
  {
    std::ofstream f(tmp, std::ios::binary | std::ios::trunc);
    if (!f)
      return;
    f.write(buf.data(), 40);
    f.flush();
    if (!f) {
      f.close();
      std::error_code ig;
      std::filesystem::remove(tmp, ig);
      return;
    }
  }
  {
    FILE* fp = std::fopen(tmp.c_str(), "rb");
    if (!fp) {
      std::error_code ig;
      std::filesystem::remove(tmp, ig);
      return;
    }
    if (!FileCommit(fp)) {
      std::fclose(fp);
      std::error_code ig;
      std::filesystem::remove(tmp, ig);
      return;
    }
    std::fclose(fp);
  }
  std::error_code ec;
  std::filesystem::rename(tmp, path, ec);
  if (ec) {
    std::error_code ig;
    std::filesystem::remove(tmp, ig);
    return;
  }
  DirectoryCommit(pdir);
}

}

#endif
