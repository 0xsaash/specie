// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Append-only on-disk store for block bodies, built on flat blk files.
// Each record is framed as magic, length, payload and a trailing SHA-256 of the payload; the
// trailing hash lets a scan reject a torn record whose length is satisfied by pre-allocated zeros.
// Writes are fsynced on the handle that owns the buffer before success is reported.
// RepairTail heals an uncommitted torn tail after a crash but refuses (reports failure) whenever
// truncating could destroy committed data or an I/O error makes the file state unknown.

#include "body_store.hpp"

#include <storage/crash_inject.hpp>
#include <crypto/sha256.h>
#include <consensus/consensus_constants.h>

#include <algorithm>
#include <array>
#include <cstdio>
#include <cstring>

#include <fcntl.h>
#include <unistd.h>

namespace specie::chainstate {
namespace {
void WLE32(uint8_t* p, uint32_t v) noexcept {
  for (int i = 0; i < 4; ++i)
    p[i] = static_cast<uint8_t>((v >> (8 * i)) & 0xff);
}
uint32_t RLE32(const uint8_t* p) noexcept {
  uint32_t v = 0;
  for (int i = 0; i < 4; ++i)
    v |= static_cast<uint32_t>(p[i]) << (8 * i);
  return v;
}
std::filesystem::path EnsureDir(std::filesystem::path d) {
  std::filesystem::create_directories(d);
  return d;
}

std::array<uint8_t, BodyStore::HASH_BYTES> Hash(std::span<const uint8_t> d) {
  std::array<uint8_t, BodyStore::HASH_BYTES> out{};
  CSHA256().Write(d.data(), d.size()).Finalize(out.data());
  return out;
}

bool PRead(FILE* f, uint64_t off, void* buf, size_t n) {
  if (std::fseek(f, static_cast<long>(off), SEEK_SET) != 0)
    return false;
  return std::fread(buf, 1, n, f) == n;
}

}

// Opens the store and resumes after the intact records of the highest blk file.
BodyStore::BodyStore(std::filesystem::path dir, size_t max_file_size, size_t chunk_size)
    : m_seq(EnsureDir(std::move(dir)), "blk", chunk_size), m_max_file_size(max_file_size) {
  std::error_code ec;
  int last = 0;
  for (int i = 0;; ++i) {
    if (std::filesystem::exists(m_seq.FileName(FlatFilePos(i, 0)), ec)) {
      last = i;
      continue;
    }
    // A set error code is a stat failure, not absence. Stopping discovery here would resume at a
    // lower file and risk overwriting committed bodies, so construction refuses instead.
    if (ec) {
      m_open_failed = true;
      return;
    }
    break;
  }
  m_cur_file = last;
  m_cur_offset = static_cast<uint32_t>(ScanValidLength(m_seq.FileName(FlatFilePos(m_cur_file, 0))));
}

// Appends a framed body durably; returns a null position on any failure.
FlatFilePos BodyStore::WriteBody(std::span<const uint8_t> body) {
  m_writes.fetch_add(1, std::memory_order_relaxed);
  if (m_test_fail_writes)
    return FlatFilePos();
  const uint32_t framed = static_cast<uint32_t>(FRAME_OVERHEAD + body.size());
  if (m_cur_offset != 0 && static_cast<size_t>(m_cur_offset) + framed > m_max_file_size) {
    // The rotation target must be fresh; a file with valid records is out of sequence and
    // opening it at offset 0 would overwrite committed bodies.
    if (ScanValidLength(m_seq.FileName(FlatFilePos(m_cur_file + 1, 0))) != 0)
      return FlatFilePos();
    if (!m_seq.Flush(FlatFilePos(m_cur_file, m_cur_offset), true))
      return FlatFilePos();
    m_cur_file++;
    m_cur_offset = 0;
  }
  const FlatFilePos pos(m_cur_file, m_cur_offset);

  bool out_of_space = false;
  m_seq.Allocate(pos, framed, out_of_space);
  if (out_of_space)
    return FlatFilePos();

  std::vector<uint8_t> rec(framed);
  WLE32(rec.data(), MAGIC);
  WLE32(rec.data() + 4, static_cast<uint32_t>(body.size()));
  if (!body.empty())
    std::memcpy(rec.data() + HEADER_BYTES, body.data(), body.size());
  const auto h = Hash(body);
  std::memcpy(rec.data() + HEADER_BYTES + body.size(), h.data(), HASH_BYTES);

  FILE* f = m_seq.Open(pos);
  if (!f)
    return FlatFilePos();

#ifdef SPECIE_CRASH_INJECT
  if (specie::storage::CrashArmedFor("c1_mid")) {
    const uint64_t want = std::min<uint64_t>(specie::storage::CrashByteParam(framed / 2), framed);
    if (want)
      std::fwrite(rec.data(), 1, want, f);
    std::fflush(f);
    ::fsync(fileno(f));
    specie::storage::CrashKillNow();
  }
#endif

  const bool ok = std::fwrite(rec.data(), 1, framed, f) == framed;
  const bool synced = ok && !m_test_fail_sync && std::fflush(f) == 0 && ::fsync(fileno(f)) == 0;
  const bool closed = std::fclose(f) == 0;
  if (!ok || !synced || !closed)
    return FlatFilePos();

  if (!m_seq.Flush(pos))
    return FlatFilePos();

  specie::storage::MaybeKill("c1_done");
  m_cur_offset += framed;
  return pos;
}

// Reads and hash-verifies the body at pos; false and empty output on any failure.
bool BodyStore::ReadBody(const FlatFilePos& pos, std::vector<uint8_t>& out) const {
  m_reads.fetch_add(1, std::memory_order_relaxed);
  if (m_test_fail_reads)
    return false;
  FILE* f = m_seq.Open(pos, true);
  if (!f)
    return false;
  uint8_t hdr[HEADER_BYTES];
  bool ok = std::fread(hdr, 1, HEADER_BYTES, f) == HEADER_BYTES && RLE32(hdr) == MAGIC;
  if (ok) {
    const uint32_t size = RLE32(hdr + 4);
    if (size > static_cast<uint32_t>(specie::consensus::MAX_PAYLOAD_BYTES)) {
      std::fclose(f);
      out.clear();
      return false;
    }
    out.resize(size);
    std::array<uint8_t, HASH_BYTES> stored{};
    ok = (size == 0 || std::fread(out.data(), 1, size, f) == size) &&
         std::fread(stored.data(), 1, HASH_BYTES, f) == HASH_BYTES && Hash(out) == stored;
  }
  std::fclose(f);
  if (!ok)
    out.clear();
  return ok;
}

bool BodyStore::TestOverwriteBody(const FlatFilePos& pos, std::span<const uint8_t> body) {
  const uint32_t framed = static_cast<uint32_t>(FRAME_OVERHEAD + body.size());
  std::vector<uint8_t> rec(framed);
  WLE32(rec.data(), MAGIC);
  WLE32(rec.data() + 4, static_cast<uint32_t>(body.size()));
  if (!body.empty())
    std::memcpy(rec.data() + HEADER_BYTES, body.data(), body.size());
  const auto h = Hash(body);
  std::memcpy(rec.data() + HEADER_BYTES + body.size(), h.data(), HASH_BYTES);
  const std::filesystem::path file = m_seq.FileName(FlatFilePos(pos.nFile, 0));
  const int fd = ::open(file.c_str(), O_WRONLY);
  if (fd < 0)
    return false;
  const ssize_t w = ::pwrite(fd, rec.data(), rec.size(), static_cast<off_t>(pos.nPos));
  ::fsync(fd);
  ::close(fd);
  return w == static_cast<ssize_t>(rec.size());
}

// Returns the length of the intact record run; io_error flags a read failure, not a torn tail.
uint64_t BodyStore::ScanValidLength(const std::filesystem::path& file, bool* io_error) {
  if (io_error)
    *io_error = false;
  std::error_code ec;
  if (!std::filesystem::exists(file, ec))
    return 0;
  const uint64_t fsize = std::filesystem::file_size(file, ec);
  if (ec) {
    if (io_error)
      *io_error = true;
    return 0;
  }
  FILE* f = std::fopen(file.c_str(), "rb");
  if (!f) {
    if (io_error)
      *io_error = true;
    return 0;
  }

  uint64_t off = 0;
  std::vector<uint8_t> payload;
  while (off + FRAME_OVERHEAD <= fsize) {
    uint8_t hdr[HEADER_BYTES];
    if (!PRead(f, off, hdr, HEADER_BYTES)) {
      if (io_error)
        *io_error = true;
      break;
    }
    if (RLE32(hdr) != MAGIC)
      break;
    const uint32_t plen = RLE32(hdr + 4);
    if (off + HEADER_BYTES + plen + HASH_BYTES > fsize)
      break;
    payload.resize(plen);
    std::array<uint8_t, HASH_BYTES> stored{};
    if ((plen && !PRead(f, off + HEADER_BYTES, payload.data(), plen)) ||
        !PRead(f, off + HEADER_BYTES + plen, stored.data(), HASH_BYTES)) {
      if (io_error)
        *io_error = true;
      break;
    }
    if (Hash(payload) != stored)
      break;
    off += HEADER_BYTES + plen + HASH_BYTES;
  }
  std::fclose(f);
  return off;
}

// Truncates an uncommitted torn tail; ok=false means halt, with committed data left untouched.
uint64_t BodyStore::RepairTail(const std::vector<uint32_t>& committed_positions, bool* ok) {
  if (ok)
    *ok = true;
  const auto file = m_seq.FileName(FlatFilePos(m_cur_file, 0));
  std::error_code ec;
  bool present = std::filesystem::exists(file, ec);
  if (m_test_fail_exists) {
    present = false;
    ec = std::make_error_code(std::errc::io_error);
  }
  if (!present) {
    if (ec) {
      if (ok)
        *ok = false;
      return 0;
    }
    if (!committed_positions.empty()) {
      if (ok)
        *ok = false;
      return 0;
    }
    m_cur_offset = 0;
    return 0;
  }

  bool io = false;
  const uint64_t valid = ScanValidLength(file, &io);
  const uint64_t size = std::filesystem::file_size(file, ec);
  if (io || ec) {
    if (ok)
      *ok = false;
    return 0;
  }
  m_cur_offset = static_cast<uint32_t>(valid);

  uint64_t committed_end = 0;
  if (!committed_positions.empty()) {
    FILE* f = std::fopen(file.c_str(), "rb");
    if (!f) {
      if (ok)
        *ok = false;
      return 0;
    }
    for (const uint32_t pos : committed_positions) {
      uint8_t hdr[HEADER_BYTES];
      if (!PRead(f, pos, hdr, HEADER_BYTES) || RLE32(hdr) != MAGIC) {
        std::fclose(f);
        if (ok)
          *ok = false;
        return 0;
      }
      const uint32_t plen = RLE32(hdr + 4);
      const uint64_t end = static_cast<uint64_t>(pos) + HEADER_BYTES + plen + HASH_BYTES;
      if (end > size) {
        std::fclose(f);
        if (ok)
          *ok = false;
        return 0;
      }
      committed_end = std::max(committed_end, end);
    }
    std::fclose(f);
  }

  // A committed record is torn or corrupt; truncating would destroy committed data, so refuse.
  if (valid < committed_end) {
    if (ok)
      *ok = false;
    return 0;
  }

  if (valid >= size)
    return 0;

  if (size - valid >= HEADER_BYTES) {
    uint8_t hdr[HEADER_BYTES] = {0};
    {
      FILE* f = std::fopen(file.c_str(), "rb");
      if (!f) {
        if (ok)
          *ok = false;
        return 0;
      }
      if (!PRead(f, valid, hdr, HEADER_BYTES)) {
        std::fclose(f);
        if (ok)
          *ok = false;
        return 0;
      }
      std::fclose(f);
    }
    if (RLE32(hdr) != MAGIC)
      return 0;
  }

  int fd = ::open(file.c_str(), O_WRONLY);
  if (fd < 0) {
    if (ok)
      *ok = false;
    return 0;
  }
  if (::ftruncate(fd, static_cast<off_t>(valid)) != 0) {
    ::close(fd);
    if (ok)
      *ok = false;
    return 0;
  }
  if (::fsync(fd) != 0) {
    ::close(fd);
    if (ok)
      *ok = false;
    return 0;
  }
  ::close(fd);
  int dfd = ::open(file.parent_path().c_str(), O_RDONLY);
  if (dfd < 0) {
    if (ok)
      *ok = false;
    return 0;
  }
  if (::fsync(dfd) != 0) {
    ::close(dfd);
    if (ok)
      *ok = false;
    return 0;
  }
  ::close(dfd);
  return size - valid;
}

}
