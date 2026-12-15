// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bitcoin light-client primitives that let the anchor watcher trust anchors without trusting a
// Bitcoin RPC node: 80-byte header parsing, SHA256d proof-of-work checks, chain-work, Merkle
// inclusion proofs and difficulty retargeting.
// Hashing and target math reuse the vendored Bitcoin code. The header type is self-contained
// because the tree's own block header and proof-of-work differ from Bitcoin's.
// An anchor is trusted only if it sits in a Bitcoin block whose header the node validated itself
// and that is buried at least D deep on the most-work header chain.

#ifndef SPECIE_ANCHOR_BITCOIN_SPV_H
#define SPECIE_ANCHOR_BITCOIN_SPV_H

#include <arith_uint256.h>
#include <uint256.h>

#include <cstdint>
#include <optional>
#include <span>
#include <vector>

namespace specie::spv {

// Bitcoin's 80-byte block header; field order and widths are the SHA256d preimage.
struct BtcHeader {
  int32_t version{0};
  uint256 hashPrev{};
  uint256 merkleRoot{};
  uint32_t time{0};
  uint32_t bits{0};
  uint32_t nonce{0};

  // Returns the Bitcoin block id: double-SHA256 of the 80-byte serialization.
  uint256 Hash() const;
};

// Parses an 80-byte header serialization; returns nullopt unless exactly 80 bytes.
std::optional<BtcHeader> BtcHeaderFromBytes(std::span<const uint8_t> bytes);

// Serializes a header to its 80-byte wire form, the inverse of BtcHeaderFromBytes.
std::vector<uint8_t> BtcHeaderToBytes(const BtcHeader& h);

// Checks SHA256d(header) <= target(bits) with Bitcoin's range guards against pow_limit.
bool CheckHeaderPoW(const BtcHeader& header, const uint256& pow_limit);

// Returns Bitcoin mainnet's maximum target (powLimit).
const uint256& MainnetPowLimit();

// Chain selection must use cumulative work, not header count: earned difficulty is what an
// attacker cannot forge.
// Returns the chain work 2^256/(target+1) of a compact target; 0 if invalid.
arith_uint256 GetBlockProof(uint32_t bits);

// Folds a Merkle branch from a leaf up to the root; bit i of position picks left or right.
uint256 MerkleRootFromBranch(const uint256& leaf, const std::vector<uint256>& branch, uint32_t position);

// True iff the branch folds txid up to expected_root.
bool VerifyTxInclusion(const uint256& txid,
                       const std::vector<uint256>& branch,
                       uint32_t position,
                       const uint256& expected_root);

// Builds the Merkle inclusion branch for the txid at position in an ordered txid list.
std::vector<uint256> ComputeMerkleBranch(std::vector<uint256> txids, uint32_t position);

// Computes the next 2016-block period's compact target from the period's bits and end times.
uint32_t CalcNextWorkRequired(uint32_t last_bits,
                              int64_t last_block_time,
                              int64_t first_block_time,
                              const uint256& pow_limit);

}

#endif
