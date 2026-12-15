// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// IReleaseBatchRelay: P2P bridge for unplaced bridge-in ReleaseBatch messages.
// Lets net_processing gate, serve and submit batches without depending on NodeContext
// or ReleaseAdmission internals. Nodes without a ReleaseVerifier skip INV, answer
// GETDATA with NOTFOUND, and never send RELBATCH. See BRIDGE-IN-RELAYER.md.

#ifndef SPECIE_CHAINSTATE_RELEASE_BATCH_RELAY_H
#define SPECIE_CHAINSTATE_RELEASE_BATCH_RELAY_H

#include <uint256.h>

#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

namespace specie::chainstate {

struct IReleaseBatchRelay {
  virtual ~IReleaseBatchRelay() = default;

  // True iff a ReleaseVerifier is installed; otherwise skip INV, GETDATA and RELBATCH.
  virtual bool ReleaseRelayEnabled() const = 0;

  // True if the batch is pooled, pending verify, or already in a reject cache.
  virtual bool ShouldSkipReleaseBatch(const uint256& batch_id) const = 0;

  // Copies unplaced wire bytes from the pool; false if absent (answer NOTFOUND).
  virtual bool ReadReleaseBatch(const uint256& batch_id, std::vector<uint8_t>& out) const = 0;

  // Screens a solicited RELBATCH; true means enqueued (keep the slot), false means drop it.
  virtual bool SubmitRelayedReleaseBatch(int64_t peer_id, std::span<const uint8_t> raw_bytes) = 0;
};

}

#endif
