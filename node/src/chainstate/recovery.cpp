// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Startup repair of the block body store.
// RepairBodyStore enumerates the durable block-index entries to find every committed body in the
// active blk file, then lets BodyStore::RepairTail drop only an uncommitted torn tail. It refuses
// (returns false) when the index cannot be fully read or decoded, or when a committed body lies in a
// file beyond the append cursor.

#include <chainstate/recovery.hpp>

#include <chainstate/disk_index_codec.hpp>
#include <chain.h>
#include <threadsafety.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <utility>
#include <vector>

namespace specie::chainstate {

bool RepairBodyStore(specie::chainstate::BodyStore& bodies,
                     const specie::storage::BlockDB& db) NO_THREAD_SAFETY_ANALYSIS {
  std::vector<std::pair<std::array<uint8_t, 32>, std::vector<uint8_t>>> entries;
  bool complete = true;
  db.ReadAllIndexEntries(entries, &complete);
  // The committed floor is only sound if complete; an unreadable row could otherwise be
  // truncated as uncommitted, so a partial enumeration halts.
  if (!complete)
    return false;

  std::vector<uint32_t> committed_positions;
  const int active_file = bodies.CurrentFile();
  int max_committed_file = -1;
  for (const auto& [hash, raw] : entries) {
    ::CDiskBlockIndex d;
    if (!DecodeDiskIndex(std::span<const uint8_t>(raw.data(), raw.size()), d))
      return false;
    if (d.nStatus & BLOCK_HAVE_DATA) {
      max_committed_file = std::max(max_committed_file, d.nFile);
      if (d.nFile == active_file)
        committed_positions.push_back(static_cast<uint32_t>(d.nDataPos));
    }
  }

  // A committed body beyond the contiguous append cursor means a middle file is missing;
  // appending could later overwrite committed bodies, so refuse writable operation.
  if (max_committed_file > active_file)
    return false;

  bool ok = true;
  bodies.RepairTail(committed_positions, &ok);
  return ok;
}

}
