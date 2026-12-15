// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// BodyStore: block bodies at rest in rotating blk?????.dat files, addressed by FlatFilePos
// (file number, data offset). It follows Bitcoin's blk*.dat scheme: the FlatFileSeq file
// abstraction, framed records and 128 MiB rotation, in the position-addressable form block serving
// needs.
//
// On the connect path WriteBody stores the body and the returned position goes into the block index
// entry. The body is fsynced before the index commit (body-before-commit durability).
//
// Each record is framed magic | size | payload | sha256(payload). The trailing hash makes torn-tail
// detection sound: files are pre-allocated in zero-filled chunks, so a record killed mid-write has its
// claimed size physically present (real prefix plus zeros). A length check would accept it; the hash
// rejects it. On open the store resumes after the leading run of intact records in the active file.

#ifndef SPECIE_CHAINSTATE_BODY_STORE_HPP
#define SPECIE_CHAINSTATE_BODY_STORE_HPP

#include <flatfile.h>

#include <atomic>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <span>
#include <vector>

namespace specie::chainstate {

class BodyStore {
public:
  static constexpr uint32_t MAGIC = 0x55434244;
  static constexpr size_t HEADER_BYTES = 8;
  static constexpr size_t HASH_BYTES = 32;
  static constexpr size_t FRAME_OVERHEAD = HEADER_BYTES + HASH_BYTES;
  static constexpr size_t DEFAULT_MAX_FILE = 128u * 1024 * 1024;
  static constexpr size_t DEFAULT_CHUNK = 16u * 1024 * 1024;

  // Opens or creates the store at dir, resuming after the intact records of the newest file.
  explicit BodyStore(std::filesystem::path dir,
                     size_t max_file_size = DEFAULT_MAX_FILE,
                     size_t chunk_size = DEFAULT_CHUNK);

  // True if blk file discovery hit an I/O fault, so the store was not proven enumerable.
  bool FailedOpen() const { return m_open_failed; }

  // Appends a framed body, fsyncs it and returns its position; null position on failure.
  FlatFilePos WriteBody(std::span<const uint8_t> body);

  // Reads the body at pos, verifying frame magic, length and payload hash; false on any error.
  bool ReadBody(const FlatFilePos& pos, std::vector<uint8_t>& out) const;

  // committed_positions lists every committed body in the active file (empty only in tests).
  // Truncation is refused (*ok false) on I/O error or when it would cut committed data; treat as a halt.
  // Truncates a torn uncommitted tail of the active file; returns bytes removed.
  uint64_t RepairTail(const std::vector<uint32_t>& committed_positions = {}, bool* ok = nullptr);

  // Returns the byte length of the leading run of intact records in file.
  static uint64_t ScanValidLength(const std::filesystem::path& file, bool* io_error = nullptr);

  // Returns the active file number.
  int CurrentFile() const { return m_cur_file; }
  uint32_t CurrentOffset() const { return m_cur_offset; }
  std::filesystem::path ActiveFilePath() const { return m_seq.FileName(FlatFilePos(m_cur_file, 0)); }

  void TestSetFailWrites(bool f) { m_test_fail_writes = f; }
  void TestSetFailReads(bool f) { m_test_fail_reads = f; }
  void TestSetFailSync(bool f) { m_test_fail_sync = f; }
  void TestSetFailExists(bool f) { m_test_fail_exists = f; }
  bool TestOverwriteBody(const FlatFilePos& pos, std::span<const uint8_t> body);

  // Counts ReadBody attempts, including injected failures.
  uint64_t ReadCount() const { return m_reads.load(std::memory_order_relaxed); }

  // Counts WriteBody attempts.
  uint64_t WriteCount() const { return m_writes.load(std::memory_order_relaxed); }

private:
  FlatFileSeq m_seq;
  size_t m_max_file_size;
  int m_cur_file{0};
  uint32_t m_cur_offset{0};
  bool m_open_failed{false};
  bool m_test_fail_writes{false};
  bool m_test_fail_reads{false};
  bool m_test_fail_sync{false};
  bool m_test_fail_exists{false};
  mutable std::atomic<uint64_t> m_reads{0};
  mutable std::atomic<uint64_t> m_writes{0};
};

}

#endif
