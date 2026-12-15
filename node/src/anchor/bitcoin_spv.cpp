// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bitcoin SPV primitives used by the anchoring sidecar to check Bitcoin headers and transactions.
// Covers 80-byte header serialization and hashing, proof-of-work and per-block work from nBits,
// Merkle branch construction and verification, and the 2016-block difficulty retarget.
// Each function reproduces the corresponding Bitcoin Core rule byte for byte.

#include "anchor/bitcoin_spv.h"

#include <arith_uint256.h>
#include <hash.h>

#include <cstring>

namespace specie::spv {

uint256 BtcHeader::Hash() const {
  HashWriter ss{};
  ss << version << hashPrev << merkleRoot << time << bits << nonce;
  return ss.GetHash();
}

std::optional<BtcHeader> BtcHeaderFromBytes(std::span<const uint8_t> b) {
  if (b.size() != 80)
    return std::nullopt;
  auto rd32 = [](const uint8_t* p) -> uint32_t {
    return uint32_t(p[0]) | (uint32_t(p[1]) << 8) | (uint32_t(p[2]) << 16) | (uint32_t(p[3]) << 24);
  };
  BtcHeader h;
  h.version = static_cast<int32_t>(rd32(b.data() + 0));
  std::memcpy(h.hashPrev.begin(), b.data() + 4, 32);
  std::memcpy(h.merkleRoot.begin(), b.data() + 36, 32);
  h.time = rd32(b.data() + 68);
  h.bits = rd32(b.data() + 72);
  h.nonce = rd32(b.data() + 76);
  return h;
}

std::vector<uint8_t> BtcHeaderToBytes(const BtcHeader& h) {
  std::vector<uint8_t> b(80);
  auto wr32 = [](uint8_t* p, uint32_t v) {
    p[0] = v & 0xff;
    p[1] = (v >> 8) & 0xff;
    p[2] = (v >> 16) & 0xff;
    p[3] = (v >> 24) & 0xff;
  };
  wr32(b.data() + 0, static_cast<uint32_t>(h.version));
  std::memcpy(b.data() + 4, h.hashPrev.begin(), 32);
  std::memcpy(b.data() + 36, h.merkleRoot.begin(), 32);
  wr32(b.data() + 68, h.time);
  wr32(b.data() + 72, h.bits);
  wr32(b.data() + 76, h.nonce);
  return b;
}

bool CheckHeaderPoW(const BtcHeader& header, const uint256& pow_limit) {
  bool negative = false, overflow = false;
  arith_uint256 target;
  target.SetCompact(header.bits, &negative, &overflow);
  if (negative || target == 0 || overflow)
    return false;
  if (target > UintToArith256(pow_limit))
    return false;
  return UintToArith256(header.Hash()) <= target;
}

const uint256& MainnetPowLimit() {
  static const uint256 v = uint256::FromHex("00000000ffff0000000000000000000000000000000000000000000000000000").value();
  return v;
}

arith_uint256 GetBlockProof(uint32_t bits) {
  bool negative = false, overflow = false;
  arith_uint256 target;
  target.SetCompact(bits, &negative, &overflow);
  if (negative || overflow || target == 0)
    return arith_uint256{0};
  return (~target / (target + 1)) + 1;
}

uint256 MerkleRootFromBranch(const uint256& leaf, const std::vector<uint256>& branch, uint32_t position) {
  uint256 h = leaf;
  for (const uint256& sib : branch) {
    HashWriter ss{};
    if (position & 1)
      ss << sib << h;
    else
      ss << h << sib;
    h = ss.GetHash();
    position >>= 1;
  }
  return h;
}

bool VerifyTxInclusion(const uint256& txid,
                       const std::vector<uint256>& branch,
                       uint32_t position,
                       const uint256& expected_root) {
  return MerkleRootFromBranch(txid, branch, position) == expected_root;
}

std::vector<uint256> ComputeMerkleBranch(std::vector<uint256> layer, uint32_t position) {
  // Unchecked bounds here would read past the vector; Merkle positions can come from an external API.
  // An empty branch means no proof could be built, and callers treat it as failure.
  if (layer.empty() || position >= layer.size())
    return {};

  std::vector<uint256> branch;
  while (layer.size() > 1) {
    // Duplicating the odd tail matches Bitcoin's Merkle rule (including its CVE-2012-2459
    // malleability) so the branch reproduces the block's real Merkle root.
    if (layer.size() & 1)
      layer.push_back(layer.back());
    branch.push_back(layer[position ^ 1]);
    std::vector<uint256> next;
    next.reserve(layer.size() / 2);
    for (size_t i = 0; i < layer.size(); i += 2) {
      HashWriter ss{};
      ss << layer[i] << layer[i + 1];
      next.push_back(ss.GetHash());
    }
    layer = std::move(next);
    position >>= 1;
  }
  return branch;
}

uint32_t CalcNextWorkRequired(uint32_t last_bits,
                              int64_t last_block_time,
                              int64_t first_block_time,
                              const uint256& pow_limit) {
  static const int64_t kTargetTimespan = 14 * 24 * 60 * 60;
  int64_t timespan = last_block_time - first_block_time;
  if (timespan < kTargetTimespan / 4)
    timespan = kTargetTimespan / 4;
  if (timespan > kTargetTimespan * 4)
    timespan = kTargetTimespan * 4;

  arith_uint256 bn;
  bn.SetCompact(last_bits);
  const arith_uint256 limit = UintToArith256(pow_limit);
  // floor(bn * timespan / T) as q * timespan + floor(r * timespan / T), with bn = q * T + r, so a
  // configured pow limit near 2^256 cannot wrap the product. It equals Bitcoin's multiply-then-divide
  // whenever that fits in 256 bits; a result past 2^256 is above every limit and is capped.
  const arith_uint256 span(static_cast<uint64_t>(kTargetTimespan));
  const arith_uint256 ts(static_cast<uint64_t>(timespan));
  const arith_uint256 max = ~arith_uint256();
  const arith_uint256 q = bn / span;
  const arith_uint256 r = bn - q * span;
  if (q > max / ts)
    return limit.GetCompact();
  arith_uint256 next = q * ts;
  const arith_uint256 tail = (r * ts) / span;
  if (next > max - tail)
    return limit.GetCompact();
  next += tail;
  if (next > limit)
    next = limit;
  return next.GetCompact();
}

}
