// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// ReleaseBatch codec: canonical unplaced encode/decode, batch_id and ABI adapters.
// DeserializeUnplaced refuses input above the wire ceiling before allocating,
// requires 1..32 records and non-empty proof and vk within their caps, and
// rejects non-canonical Word limbs and trailing bytes. EncodeAbiReleases writes
// index 0 on each item; EncodePlacedAbiReleases writes the assigned slot.
// FromPlacedSlice rebuilds an unplaced batch for re-admission after disconnect.

#include "release_batch.hpp"

#include <crypto/sha256.h>

#include <algorithm>
#include <cassert>

namespace specie::tx {

namespace {

inline void PutU32LE(std::vector<uint8_t>& out, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    out.push_back(static_cast<uint8_t>((v >> (8 * i)) & 0xFFu));
}

inline void PutU64LE(std::vector<uint8_t>& out, uint64_t v) {
  for (int i = 0; i < 8; ++i)
    out.push_back(static_cast<uint8_t>((v >> (8 * i)) & 0xFFu));
}

struct BatchReader {
  const uint8_t* p;
  std::size_t n;
  std::size_t off{0};

  bool take(uint8_t* dst, std::size_t k) {
    if (k > n - off)
      return false;
    std::copy_n(p + off, k, dst);
    off += k;
    return true;
  }
  bool u32(uint32_t& out) {
    uint8_t b[4];
    if (!take(b, 4))
      return false;
    out = static_cast<uint32_t>(b[0]) | (static_cast<uint32_t>(b[1]) << 8) | (static_cast<uint32_t>(b[2]) << 16) |
          (static_cast<uint32_t>(b[3]) << 24);
    return true;
  }
  bool u64(uint64_t& out) {
    uint8_t b[8];
    if (!take(b, 8))
      return false;
    out = 0;
    for (int i = 0; i < 8; ++i)
      out |= static_cast<uint64_t>(b[i]) << (8 * i);
    return true;
  }
  bool word(Word& out) {
    if (!take(out.data(), sizeof(Word)))
      return false;
    return IsCanonicalWord(out);
  }
  bool done() const { return off == n; }
};

}

std::vector<uint8_t> SerializeUnplaced(const ReleaseBatch& batch) {
  const std::size_t total = 4u + batch.records.size() * 152u + 4u + batch.witness.proof.size() + 4u +
                            batch.witness.vk.size() + pw::COUNT * sizeof(Word);
  std::vector<uint8_t> out;
  out.reserve(total);
  PutU32LE(out, static_cast<uint32_t>(batch.records.size()));
  for (const auto& rec : batch.records) {
    out.insert(out.end(), rec.chain_id.begin(), rec.chain_id.end());
    PutU64LE(out, rec.gross);
    out.insert(out.end(), rec.dest.begin(), rec.dest.end());
    out.insert(out.end(), rec.nf.begin(), rec.nf.end());
  }
  PutU32LE(out, static_cast<uint32_t>(batch.witness.proof.size()));
  out.insert(out.end(), batch.witness.proof.begin(), batch.witness.proof.end());
  PutU32LE(out, static_cast<uint32_t>(batch.witness.vk.size()));
  out.insert(out.end(), batch.witness.vk.begin(), batch.witness.vk.end());
  for (const auto& w : batch.witness.params) {
    out.insert(out.end(), w.begin(), w.end());
  }
  return out;
}

bool DeserializeUnplaced(std::span<const uint8_t> bytes, ReleaseBatch& out) {
  if (bytes.size() > MAX_RELEASE_BATCH_WIRE_BYTES)
    return false;

  BatchReader r{bytes.data(), bytes.size()};
  uint32_t b_cnt = 0;
  if (!r.u32(b_cnt))
    return false;
  if (b_cnt == 0 || b_cnt > static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS))
    return false;

  if (static_cast<std::size_t>(b_cnt) * 152u > r.n - r.off)
    return false;

  ReleaseBatch parsed;
  parsed.records.reserve(b_cnt);
  for (uint32_t i = 0; i < b_cnt; ++i) {
    UnplacedBurnRecord rec;
    if (!r.word(rec.chain_id))
      return false;
    if (!r.u64(rec.gross))
      return false;
    if (!r.word(rec.dest))
      return false;
    if (!r.word(rec.nf))
      return false;
    parsed.records.push_back(rec);
  }

  uint32_t plen = 0;
  if (!r.u32(plen))
    return false;
  if (plen == 0 || plen > MAX_RELEASE_PROOF_BYTES || plen > r.n - r.off)
    return false;
  parsed.witness.proof.resize(plen);
  if (!r.take(parsed.witness.proof.data(), plen))
    return false;

  uint32_t vlen = 0;
  if (!r.u32(vlen))
    return false;
  if (vlen == 0 || vlen > MAX_RELEASE_VK_BYTES || vlen > r.n - r.off)
    return false;
  parsed.witness.vk.resize(vlen);
  if (!r.take(parsed.witness.vk.data(), vlen))
    return false;

  for (auto& w : parsed.witness.params) {
    if (!r.word(w))
      return false;
  }

  if (!r.done())
    return false;
  parsed.witness.b_cnt = b_cnt;
  out = std::move(parsed);
  return true;
}

BatchId ComputeBatchId(std::span<const uint8_t> raw_unplaced) {
  BatchId id{};
  CSHA256().Write(raw_unplaced.data(), raw_unplaced.size()).Finalize(id.data());
  return id;
}

BatchId ComputeBatchId(const ReleaseBatch& batch) {
  const auto raw = SerializeUnplaced(batch);
  return ComputeBatchId(raw);
}

std::vector<uint8_t> EncodeAbiReleases(std::span<const UnplacedBurnRecord> records) {
  std::vector<uint8_t> out;
  out.reserve(4u + records.size() * 156u);
  PutU32LE(out, static_cast<uint32_t>(records.size()));
  for (const auto& rec : records) {
    out.insert(out.end(), rec.chain_id.begin(), rec.chain_id.end());
    PutU64LE(out, rec.gross);
    out.insert(out.end(), rec.dest.begin(), rec.dest.end());
    out.insert(out.end(), rec.nf.begin(), rec.nf.end());
    PutU32LE(out, 0u);
  }
  return out;
}

std::vector<uint8_t> EncodePlacedAbiReleases(std::span<const BlockRelease> slice) {
  std::vector<uint8_t> out;
  out.reserve(4u + slice.size() * 156u);
  PutU32LE(out, static_cast<uint32_t>(slice.size()));
  for (const auto& rel : slice) {
    out.insert(out.end(), rel.chain_id.begin(), rel.chain_id.end());
    PutU64LE(out, rel.gross);
    out.insert(out.end(), rel.dest.begin(), rel.dest.end());
    out.insert(out.end(), rel.nf.begin(), rel.nf.end());
    PutU32LE(out, rel.index);
  }
  return out;
}

std::vector<BlockRelease> ToPlacedReleases(const ReleaseBatch& batch, std::span<const uint32_t> slots) {
  assert(slots.size() == batch.records.size());
  std::vector<BlockRelease> out;
  out.reserve(batch.records.size());
  for (std::size_t i = 0; i < batch.records.size(); ++i) {
    const auto& rec = batch.records[i];
    out.push_back(BlockRelease{rec.chain_id, rec.gross, rec.dest, rec.nf, slots[i]});
  }
  return out;
}

ReleaseBatch FromPlacedSlice(std::span<const BlockRelease> slice, const ReleaseWitness& witness) {
  ReleaseBatch out;
  out.records.reserve(slice.size());
  for (const auto& rel : slice) {
    out.records.push_back(UnplacedBurnRecord{rel.chain_id, rel.gross, rel.dest, rel.nf});
  }
  out.witness = witness;
  out.witness.b_cnt = static_cast<uint32_t>(slice.size());
  return out;
}

}
