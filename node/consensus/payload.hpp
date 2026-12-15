// payloadRoot producer: the RFC-6962 Merkle tree hash over a block body's per-item leaves.
// Byte-identical to the reference serializer prover/validity/src/header.rs::payload_root.
// Leaf set: the coinbase at index 0, then transactions in block order, then one release leaf per
// bridge release in block order. release_leaf mirrors prover/validity/src/tx_wire.rs::release_leaf and is
// checked against conformance/payload_kats.json by check_payload.cpp.
//   leaf = SHA256(0x00 || d), node = SHA256(0x01 || left || right), empty = SHA256("").
// The split is at the largest power of two below the count (3 leaves -> 2 + 1), with no odd-node
// duplication, so the tree is not malleable. This file fixes the tree shape; the per-item byte
// format is pinned by tx_kats.json. SHA-256 comes from mmr.hpp.
#pragma once
#include <array>
#include <vector>
#include <cstdint>
#include "mmr.hpp"

namespace specie_payload {

using Hash = specie_mmr::Hash;

// RFC-6962 Merkle tree hash of the given leaf serializations.
inline Hash payload_root(const std::vector<std::vector<uint8_t>>& leaves) {
  if (leaves.empty())
    return specie_mmr::sha256((const uint8_t*)"", 0);
  if (leaves.size() == 1) {
    std::vector<uint8_t> v;
    v.push_back(0x00);
    v.insert(v.end(), leaves[0].begin(), leaves[0].end());
    return specie_mmr::sha256(v);
  }
  size_t m = leaves.size();
  size_t t = 1;
  while (t * 2 < m)
    t *= 2;
  std::vector<std::vector<uint8_t>> L(leaves.begin(), leaves.begin() + t);
  std::vector<std::vector<uint8_t>> R(leaves.begin() + t, leaves.end());
  Hash lh = payload_root(L), rh = payload_root(R);
  std::vector<uint8_t> v;
  v.push_back(0x01);
  v.insert(v.end(), lh.begin(), lh.end());
  v.insert(v.end(), rh.begin(), rh.end());
  return specie_mmr::sha256(v);
}

// Serializes a bridge release into its 188-byte payload leaf.
inline std::vector<uint8_t> release_leaf(const std::array<uint32_t, 12>& chain_id,
                                         uint64_t net,
                                         const std::array<uint32_t, 12>& dest,
                                         const std::array<uint32_t, 12>& nf,
                                         uint32_t idx,
                                         const Hash& witness_sha256) {
  std::vector<uint8_t> o;
  o.reserve(188);
  auto word = [&o](const std::array<uint32_t, 12>& w) {
    for (uint32_t limb : w)
      for (int k = 0; k < 4; k++)
        o.push_back((uint8_t)(limb >> (8 * k)));
  };
  auto u64le = [&o](uint64_t x) {
    for (int k = 0; k < 8; k++)
      o.push_back((uint8_t)(x >> (8 * k)));
  };
  auto u32le = [&o](uint32_t x) {
    for (int k = 0; k < 4; k++)
      o.push_back((uint8_t)(x >> (8 * k)));
  };
  word(chain_id);
  u64le(net);
  word(dest);
  word(nf);
  u32le(idx);
  o.insert(o.end(), witness_sha256.begin(), witness_sha256.end());
  return o;
}

// spec: def:releaseleaf
// SHA-256 of a batch witness: b_cnt, length-prefixed proof and vk, then parameter words.
inline Hash batch_witness_digest(uint32_t b_cnt,
                                 const std::vector<uint8_t>& proof,
                                 const std::vector<uint8_t>& vk,
                                 const std::vector<std::array<uint32_t, 12>>& param_words) {
  std::vector<uint8_t> w;
  auto u32le = [&w](uint32_t x) {
    for (int k = 0; k < 4; k++)
      w.push_back((uint8_t)(x >> (8 * k)));
  };
  u32le(b_cnt);
  u32le((uint32_t)proof.size());
  w.insert(w.end(), proof.begin(), proof.end());
  u32le((uint32_t)vk.size());
  w.insert(w.end(), vk.begin(), vk.end());
  for (const auto& pw : param_words)
    for (uint32_t limb : pw)
      for (int k = 0; k < 4; k++)
        w.push_back((uint8_t)(limb >> (8 * k)));
  return specie_mmr::sha256(w);
}

// SHA-256 of a length-prefixed proof and vk followed by parameter words, without a b_cnt prefix.
inline Hash release_witness_digest(const std::vector<uint8_t>& proof,
                                   const std::vector<uint8_t>& vk,
                                   const std::vector<std::array<uint32_t, 12>>& param_words) {
  std::vector<uint8_t> w;
  auto u32le = [&w](uint32_t x) {
    for (int k = 0; k < 4; k++)
      w.push_back((uint8_t)(x >> (8 * k)));
  };
  u32le((uint32_t)proof.size());
  w.insert(w.end(), proof.begin(), proof.end());
  u32le((uint32_t)vk.size());
  w.insert(w.end(), vk.begin(), vk.end());
  for (const auto& pw : param_words)
    for (uint32_t limb : pw)
      for (int k = 0; k < 4; k++)
        w.push_back((uint8_t)(limb >> (8 * k)));
  return specie_mmr::sha256(w);
}

}
