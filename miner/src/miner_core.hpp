// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Template parsing, height-based XMSS owner rotation, block assembly, and midstate PoW search
// shared by the standalone specie-miner binary and its unit tests.

#ifndef SPECIE_MINER_MINER_CORE_HPP
#define SPECIE_MINER_MINER_CORE_HPP

#include <arith_uint256.h>
#include <chainstate/blake3_pow.hpp>
#include <chainstate/block.hpp>
#include <uint256.h>
#include <univalue.h>

#include <atomic>
#include <cstdint>
#include <filesystem>
#include <string>
#include <vector>

namespace specie::miner {

inline constexpr uint64_t kXmssLeavesPerOwner = 65536;
inline constexpr uint64_t kDefaultRotateBlocks = 10000;

// Decoded getblocktemplate fields, expanded PoW target, and precomputed extraNonce midstate.
struct ParsedTemplate {
  CBlockHeader header;
  specie::crypto::PowExtraNonceMidstate midstate;
  std::vector<uint8_t> body;
  int64_t height{0};
  uint32_t bits{0};
  arith_uint256 target;
  std::string prev_hash_hex;
  uint64_t coinbase_value{0};
  bool split_applied{false};
  size_t tx_count{0};
};

// Returns true iff hex is a 96-character canonical KoalaBear Word owner address.
bool ValidateOwnerHex(const std::string& hex, std::string& err);

// Appends canonical 96-hex owner addresses from path (one per line, '#' comments ignored).
bool LoadOwnerFile(const std::filesystem::path& path, std::vector<std::string>& out, std::string& err);

// Selects coinbase owners deterministically from block height so rotation survives restarts.
class OwnerRotator {
public:
  OwnerRotator(std::vector<std::string> owners, uint64_t rotate_every_blocks);

  // Returns the owner address assigned to the given 1-based block height.
  const std::string& CurrentForHeight(uint64_t height) const;

  // Returns true once height has wrapped past the last owner in the list.
  bool HasWrappedForHeight(uint64_t height) const;

  size_t Size() const { return m_owners.size(); }
  uint64_t RotateEvery() const { return m_rotate_every; }

private:
  std::vector<std::string> m_owners;
  uint64_t m_rotate_every{kDefaultRotateBlocks};
};

// Parses a getblocktemplate JSON object into a ready-to-grind ParsedTemplate with midstate.
bool ParseBlockTemplate(const UniValue& gbt, ParsedTemplate& out, std::string& err);

// Stamps extra_nonce into the template header and returns serialized header || body bytes.
std::vector<uint8_t> AssembleSolvedBlock(const ParsedTemplate& tmpl, uint64_t extra_nonce);

// Grinds count extraNonce values from start_xn against target, stopping early on hit or stop.
bool MineRange(const specie::crypto::PowExtraNonceMidstate& ms,
               const arith_uint256& target,
               uint64_t start_xn,
               uint64_t count,
               const std::atomic<bool>& stop,
               uint64_t& found_xn,
               uint256& found_hash,
               std::atomic<uint64_t>& attempts_counter);

}

#endif
