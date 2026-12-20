// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// AggregateStore: on-disk home of rule:aggproof aggregates, keyed by the attested ancestor block id.
// An aggregate is a prunable, self-verifying replica of a shared network object, not authoritative
// state. Losing one means refetching or rebuilding (at worst the k-deferred halt), never a fork.
// It is a directory of `<ancestor_id>.agg` files: the filename is the key, prune is unlink, and writes
// are atomic (temp file then rename). No checksum framing is needed, because a corrupt read fails
// specie_verify_aggregate and is re-sourced. Retention rules: node/specs/PROOF-HANDLING-SPEC.md.
#ifndef SPECIE_CHAINSTATE_AGGREGATE_STORE_HPP
#define SPECIE_CHAINSTATE_AGGREGATE_STORE_HPP

#include <uint256.h>

#include <cstdint>
#include <filesystem>
#include <mutex>
#include <optional>
#include <set>
#include <span>
#include <vector>

namespace specie::chainstate {

class AggregateStore {
public:
  // Opens the store rooted at `dir`, creating the directory if needed.
  explicit AggregateStore(std::filesystem::path dir);

  // Atomically stores `agg` for `ancestor`, replacing any entry; false on I/O failure.
  bool Write(const uint256& ancestor, std::span<const uint8_t> agg);

  // Reads the stored aggregate into `out`; the bytes are untrusted until verified.
  bool Read(const uint256& ancestor, std::vector<uint8_t>& out) const;

  // Cheap, weak existence check of the entry's path; does not validate the file.
  bool Has(const uint256& ancestor) const;

  // File size of a regular file within MAX_AGG_SIZE, else nullopt; metadata only, no read.
  std::optional<uint64_t> Size(const uint256& ancestor) const;

  // Prunes the aggregate for `ancestor`; true if a record was removed, idempotent.
  bool Erase(const uint256& ancestor);

  std::filesystem::path Dir() const { return m_dir; }

private:
  std::filesystem::path PathFor(const uint256& ancestor) const;
  bool PublishedLocked(const uint256& ancestor) const;
  std::filesystem::path m_dir;
  mutable std::mutex m_mutex;
  mutable bool m_directory_confirmed{false};
  std::set<uint256> m_unpublished;
};

}

#endif
