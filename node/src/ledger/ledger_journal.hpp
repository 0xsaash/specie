// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wire codec for the revert journals the node persists with each block checkpoint.
// The index-keyed root depends on the whole index->commitment map, so a revert must restore each
// coin's exact original index; re-allocating the smallest free index would change the root.
// The journal is therefore an ordered log of allocator events in apply order;
// revert reads it backwards.
//
//   journal := entry_count : u32 LE || entry_count x (ev : u8 || index : u64 LE || commitment : 48 B)
//   commitment = a Word: 12 limbs, each a canonical u32 LE; total length = 4 + 57 * entry_count.
//
// Also frames the placed record (placed journal + allocator journal) for exact recovery.
// Decoding is strict: any other length or an out-of-range event tag is rejected.
#ifndef SPECIE_LEDGER_LEDGER_JOURNAL_HPP
#define SPECIE_LEDGER_LEDGER_JOURNAL_HPP

#include <consensus/indexed_ledger.hpp>
#include <ledger/word_codec.h>

#include <cstdint>
#include <optional>
#include <span>
#include <vector>

namespace specie::ledger {

// Size of one allocator journal entry: event tag, index, commitment.
inline constexpr std::size_t LEDGER_JOURNAL_ENTRY_BYTES = 1 + 8 + 48;

// Serializes an allocator journal to its wire blob, preserving apply order.
inline std::vector<uint8_t> EncodeLedgerJournal(const std::vector<specie_core::LedgerJournal>& j) {
  std::vector<uint8_t> o;
  o.reserve(4 + LEDGER_JOURNAL_ENTRY_BYTES * j.size());
  auto put32 = [&](uint32_t v) {
    for (int i = 0; i < 4; ++i)
      o.push_back((v >> (8 * i)) & 0xff);
  };
  auto put64 = [&](uint64_t v) {
    for (int i = 0; i < 8; ++i)
      o.push_back((v >> (8 * i)) & 0xff);
  };
  put32(static_cast<uint32_t>(j.size()));
  for (const auto& e : j) {
    o.push_back(static_cast<uint8_t>(e.ev));
    put64(e.index);
    for (int i = 0; i < 12; ++i)
      put32(e.commitment[i]);
  }
  return o;
}

// Parses an allocator journal blob; nullopt on any wrong length or bad event tag.
inline std::optional<std::vector<specie_core::LedgerJournal>> DecodeLedgerJournal(const std::vector<uint8_t>& b) {
  if (b.size() < 4)
    return std::nullopt;
  auto rd32 = [&](std::size_t p) {
    return (uint32_t)b[p] | ((uint32_t)b[p + 1] << 8) | ((uint32_t)b[p + 2] << 16) | ((uint32_t)b[p + 3] << 24);
  };
  auto rd64 = [&](std::size_t p) {
    uint64_t v = 0;
    for (int i = 0; i < 8; ++i)
      v |= (uint64_t)b[p + i] << (8 * i);
    return v;
  };
  const uint32_t n = rd32(0);
  if (b.size() != 4 + LEDGER_JOURNAL_ENTRY_BYTES * static_cast<std::size_t>(n))
    return std::nullopt;
  std::vector<specie_core::LedgerJournal> j;
  j.reserve(n);
  std::size_t off = 4;
  // The valid-tag bound tracks the last enumerator; reordering the enum must break the build here.
  static_assert(static_cast<int>(specie_core::LedgerJournal::Freed) == 2,
                "LedgerJournal::Ev reordered — revisit the wire ev-bound + journal_kats");
  constexpr uint8_t kMaxEv = static_cast<uint8_t>(specie_core::LedgerJournal::Freed);
  for (uint32_t k = 0; k < n; ++k) {
    const uint8_t ev = b[off];
    if (ev > kMaxEv)
      return std::nullopt;
    specie_core::LedgerJournal e;
    e.ev = static_cast<specie_core::LedgerJournal::Ev>(ev);
    e.index = rd64(off + 1);
    specie::ledger::WordFromBytes(&b[off + 9], e.commitment.data());
    j.push_back(e);
    off += LEDGER_JOURNAL_ENTRY_BYTES;
  }
  return j;
}

// Frames a record as u32 LE effects length, the effects, then the journal (not consensus).
inline std::vector<uint8_t> CombineJournalRecord(std::span<const uint8_t> effects,
                                                 const std::vector<uint8_t>& journal_2a) {
  std::vector<uint8_t> o;
  o.reserve(4 + effects.size() + journal_2a.size());
  const uint32_t n = static_cast<uint32_t>(effects.size());
  for (int i = 0; i < 4; ++i)
    o.push_back((n >> (8 * i)) & 0xff);
  o.insert(o.end(), effects.begin(), effects.end());
  o.insert(o.end(), journal_2a.begin(), journal_2a.end());
  return o;
}

// Size of one placed journal entry: event tag, index, commitment.
inline constexpr std::size_t PLACED_JOURNAL_ENTRY_BYTES = 1 + 8 + 48;

// Serializes a placed journal (Created/Freed events) to its wire blob in apply order.
inline std::vector<uint8_t> EncodePlacedJournal(const std::vector<specie_core::PlacedJournal>& j) {
  std::vector<uint8_t> o;
  o.reserve(4 + PLACED_JOURNAL_ENTRY_BYTES * j.size());
  auto put32 = [&](uint32_t v) {
    for (int i = 0; i < 4; ++i)
      o.push_back((v >> (8 * i)) & 0xff);
  };
  auto put64 = [&](uint64_t v) {
    for (int i = 0; i < 8; ++i)
      o.push_back((v >> (8 * i)) & 0xff);
  };
  put32(static_cast<uint32_t>(j.size()));
  for (const auto& e : j) {
    o.push_back(static_cast<uint8_t>(e.ev));
    put64(e.index);
    for (int i = 0; i < 12; ++i)
      put32(e.commitment[i]);
  }
  return o;
}

// Parses a placed journal blob; nullopt on any wrong length or bad event tag.
inline std::optional<std::vector<specie_core::PlacedJournal>> DecodePlacedJournal(std::span<const uint8_t> b) {
  if (b.size() < 4)
    return std::nullopt;
  auto rd32 = [&](std::size_t p) {
    return (uint32_t)b[p] | ((uint32_t)b[p + 1] << 8) | ((uint32_t)b[p + 2] << 16) | ((uint32_t)b[p + 3] << 24);
  };
  auto rd64 = [&](std::size_t p) {
    uint64_t v = 0;
    for (int i = 0; i < 8; ++i)
      v |= (uint64_t)b[p + i] << (8 * i);
    return v;
  };
  const uint32_t n = rd32(0);
  if (b.size() != 4 + PLACED_JOURNAL_ENTRY_BYTES * static_cast<std::size_t>(n))
    return std::nullopt;
  static_assert(static_cast<int>(specie_core::PlacedJournal::Freed) == 1,
                "PlacedJournal::Ev reordered — revisit the placed wire ev-bound");
  constexpr uint8_t kMaxEv = static_cast<uint8_t>(specie_core::PlacedJournal::Freed);
  std::vector<specie_core::PlacedJournal> j;
  j.reserve(n);
  std::size_t off = 4;
  for (uint32_t k = 0; k < n; ++k) {
    const uint8_t ev = b[off];
    if (ev > kMaxEv)
      return std::nullopt;
    specie_core::PlacedJournal e;
    e.ev = static_cast<specie_core::PlacedJournal::Ev>(ev);
    e.index = rd64(off + 1);
    specie::ledger::WordFromBytes(&b[off + 9], e.commitment.data());
    j.push_back(e);
    off += PLACED_JOURNAL_ENTRY_BYTES;
  }
  return j;
}

// Frames the placed record as two u32 LE length-prefixed sections: placed then allocator journal.
inline std::vector<uint8_t> CombinePlacedRecord(const std::vector<uint8_t>& placed_journal,
                                                const std::vector<uint8_t>& alloc_journal) {
  std::vector<uint8_t> o;
  o.reserve(4 + placed_journal.size() + 4 + alloc_journal.size());
  auto put32 = [&](uint32_t v) {
    for (int i = 0; i < 4; ++i)
      o.push_back((v >> (8 * i)) & 0xff);
  };
  put32(static_cast<uint32_t>(placed_journal.size()));
  o.insert(o.end(), placed_journal.begin(), placed_journal.end());
  put32(static_cast<uint32_t>(alloc_journal.size()));
  o.insert(o.end(), alloc_journal.begin(), alloc_journal.end());
  return o;
}

// Splits a placed record into its two sections; false on short, overrunning or trailing bytes.
inline bool SplitPlacedRecord(std::span<const uint8_t> record,
                              std::vector<uint8_t>& placed_journal,
                              std::vector<uint8_t>& alloc_journal) {
  auto rd32 = [&](std::size_t p) {
    return (uint32_t)record[p] | ((uint32_t)record[p + 1] << 8) | ((uint32_t)record[p + 2] << 16) |
           ((uint32_t)record[p + 3] << 24);
  };
  if (record.size() < 4)
    return false;
  const std::size_t pj = rd32(0);
  if (record.size() < 4 + pj + 4)
    return false;
  const std::size_t aj = rd32(4 + pj);
  // Requires complete consumption: trailing bytes are a framing error, never ignored.
  if (record.size() != 4 + pj + 4 + aj)
    return false;
  placed_journal.assign(record.begin() + 4, record.begin() + 4 + pj);
  alloc_journal.assign(record.begin() + 4 + pj + 4, record.end());
  return true;
}

}

#endif
