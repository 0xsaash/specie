// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// ReleaseBatch: unplaced P2P/RPC bridge-in batch and its canonical wire codec.
// Wire: u32 count (1..32), then that many 152-byte records (chain_id, gross, dest,
// nf), then proof and vk length prefixes, then five param Words. batch_id is
// SHA256 of that encoding. EncodeAbiReleases appends placeholder index 0 per
// item for the stateless C ABI. DeserializeUnplaced rejects oversize input before
// any allocation and requires canonical Word limbs. Gross-range checks stay in
// admission so AmountRange and AmountLimitExceeded remain distinct. See
// BRIDGE-IN-RELAYER.md.
#ifndef SPECIE_TX_RELEASE_BATCH_HPP
#define SPECIE_TX_RELEASE_BATCH_HPP

#include <consensus/consensus_constants.h>
#include <tx/transaction.hpp>

#include <array>
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

namespace specie::tx {

using BatchId = std::array<uint8_t, 32>;

struct UnplacedBurnRecord {
  Word chain_id{};
  uint64_t gross{0};
  Word dest{};
  Word nf{};
};

struct ReleaseBatch {
  std::vector<UnplacedBurnRecord> records;
  ReleaseWitness witness;
};

// Pre-parse wire ceiling of 2,364,412 bytes for a 32-record unplaced batch.
inline constexpr std::size_t MAX_RELEASE_BATCH_WIRE_BYTES =
    4u +
    static_cast<std::size_t>(specie::consensus::MAX_BRIDGE_PROOFS) *
        static_cast<std::size_t>(specie::consensus::RELEASE_VBYTES) +
    4u + MAX_RELEASE_PROOF_BYTES + 4u + MAX_RELEASE_VK_BYTES + pw::COUNT * sizeof(Word);

static_assert(MAX_RELEASE_BATCH_WIRE_BYTES == 2364412u,
              "MAX_RELEASE_BATCH_WIRE_BYTES must match BRIDGE-IN-RELAYER.md §2.1 (2,364,412 B)");

// Canonical unplaced encoding of a ReleaseBatch.
std::vector<uint8_t> SerializeUnplaced(const ReleaseBatch& batch);

// Strict inverse of SerializeUnplaced; false on any violation, including trailing bytes.
bool DeserializeUnplaced(std::span<const uint8_t> bytes, ReleaseBatch& out);

// SHA256 of the raw unplaced encoding; the canonical relay identifier.
BatchId ComputeBatchId(std::span<const uint8_t> raw_unplaced);
// SHA256 of the canonical unplaced encoding of batch.
BatchId ComputeBatchId(const ReleaseBatch& batch);

// C-ABI encoding of unplaced records with placeholder index 0 on each item.
std::vector<uint8_t> EncodeAbiReleases(std::span<const UnplacedBurnRecord> records);

// C-ABI encoding of placed releases carrying each record's assigned index.
std::vector<uint8_t> EncodePlacedAbiReleases(std::span<const BlockRelease> slice);

// Maps unplaced records onto assigned placement slots as BlockRelease values.
std::vector<BlockRelease> ToPlacedReleases(const ReleaseBatch& batch, std::span<const uint32_t> slots);

// Rebuilds an unplaced batch from a placed slice and the covering batch witness.
ReleaseBatch FromPlacedSlice(std::span<const BlockRelease> slice, const ReleaseWitness& witness);

}

#endif
