// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// disk_index_codec: codec for the on-disk block-index entry.
// Serializes a CBlockIndex node to and from the bytes BlockDB stores as the index entry written at
// commit-connect. CDiskBlockIndex carries the header view, the roots, the nFile/nDataPos body
// location and the BLOCK_VALID_* validity ladder, in Bitcoin's CDiskBlockIndex serialization format.
// CDiskBlockIndex::SERIALIZE_METHODS takes LOCK(::cs_main), so callers must provide a defined
// cs_main.

#ifndef SPECIE_CHAINSTATE_DISK_INDEX_CODEC_HPP
#define SPECIE_CHAINSTATE_DISK_INDEX_CODEC_HPP

#include <chain.h>
#include <streams.h>

#include <cstdint>
#include <span>
#include <vector>

// Encodes a block index node to BlockDB index-entry bytes (Bitcoin CDiskBlockIndex format).
inline std::vector<uint8_t> EncodeDiskIndex(const CBlockIndex& index) {
  DataStream ds;
  ds << CDiskBlockIndex{&index};
  const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
  return std::vector<uint8_t>(p, p + ds.size());
}

// Decodes index-entry bytes into a CDiskBlockIndex; false on malformed input or trailing bytes.
inline bool DecodeDiskIndex(std::span<const uint8_t> bytes, CDiskBlockIndex& out) {
  try {
    DataStream ds;
    ds.write(std::as_bytes(std::span<const uint8_t>(bytes)));
    ds >> out;
    // Trailing bytes are rejected: otherwise two distinct blobs would decode to the same index and
    // encode/decode would not be a bijection.
    return ds.empty();
  } catch (...) {
    return false;
  }
}

// Rebuilds the block header from a decoded entry, taking the parent link from hashPrev.
inline CBlockHeader HeaderFromDisk(const CDiskBlockIndex& d) {
  CBlockHeader h = d.GetBlockHeader();
  // GetBlockHeader() derives the parent hash from pprev, which is unset on a freshly decoded
  // entry, so the stored hashPrev must be copied in.
  h.hashPrevBlock = d.hashPrev;
  return h;
}

#endif
