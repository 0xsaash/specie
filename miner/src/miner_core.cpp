// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implements specie-miner's template parsing, owner validation/rotation, and midstate search.

#include <miner_core.hpp>

#include <chainstate/pow.hpp>
#include <ledger/word_codec.h>
#include <util/strencodings.h>
#include <util/string.h>

#include <algorithm>
#include <cassert>
#include <cstring>
#include <fstream>
#include <limits>
#include <utility>

namespace specie::miner {

namespace {

constexpr uint32_t kFieldPrime = 0x7F000001u;

bool ParseFixedHexBytes(const std::string& hex,
                        uint8_t* dst,
                        size_t expected_bytes,
                        std::string& err,
                        const char* label) {
  if (hex.size() != expected_bytes * 2 || !IsHex(hex)) {
    err = std::string(label) + ": expected " + std::to_string(expected_bytes * 2) + " hex characters";
    return false;
  }
  const auto bytes = ParseHex(hex);
  if (bytes.size() != expected_bytes) {
    err = std::string(label) + ": hex decode size mismatch";
    return false;
  }
  std::memcpy(dst, bytes.data(), expected_bytes);
  return true;
}

bool RequireStrField(const UniValue& obj, const char* key, std::string& out, std::string& err) {
  const UniValue& v = obj.find_value(key);
  if (!v.isStr()) {
    err = std::string("getblocktemplate missing string field '") + key + "'";
    return false;
  }
  out = v.get_str();
  return true;
}

bool RequireIntField(const UniValue& obj, const char* key, int64_t& out, std::string& err) {
  const UniValue& v = obj.find_value(key);
  if (!v.isNum()) {
    err = std::string("getblocktemplate missing numeric field '") + key + "'";
    return false;
  }
  out = v.getInt<int64_t>();
  return true;
}

}

bool ValidateOwnerHex(const std::string& hex, std::string& err) {
  uint8_t raw[48];
  if (!ParseFixedHexBytes(hex, raw, 48, err, "owner"))
    return false;
  const auto limbs = specie::ledger::WordFromBytes(raw);
  for (int i = 0; i < specie::ledger::WORD_LIMBS; ++i) {
    if (limbs[i] >= kFieldPrime) {
      err = "owner is not a canonical Word (limb " + std::to_string(i) + " >= field modulus)";
      return false;
    }
  }
  return true;
}

bool LoadOwnerFile(const std::filesystem::path& path, std::vector<std::string>& out, std::string& err) {
  std::ifstream in(path);
  if (!in.is_open()) {
    err = "cannot open owner file: " + path.string();
    return false;
  }
  std::string line;
  size_t lineno = 0;
  size_t added = 0;
  while (std::getline(in, line)) {
    ++lineno;
    const size_t hash_pos = line.find('#');
    if (hash_pos != std::string::npos)
      line.resize(hash_pos);
    const std::string trimmed = util::TrimString(line);
    if (trimmed.empty())
      continue;
    std::string verr;
    if (!ValidateOwnerHex(trimmed, verr)) {
      err = path.string() + ":" + std::to_string(lineno) + ": " + verr;
      return false;
    }
    out.push_back(trimmed);
    ++added;
  }
  if (added == 0) {
    err = "owner file contains no owner addresses: " + path.string();
    return false;
  }
  return true;
}

OwnerRotator::OwnerRotator(std::vector<std::string> owners, uint64_t rotate_every_blocks)
    : m_owners(std::move(owners)), m_rotate_every(rotate_every_blocks == 0 ? 1 : rotate_every_blocks) {
  assert(!m_owners.empty());
}

const std::string& OwnerRotator::CurrentForHeight(uint64_t height) const {
  const uint64_t zero_based = height > 0 ? height - 1 : 0;
  const size_t idx = static_cast<size_t>((zero_based / m_rotate_every) % m_owners.size());
  return m_owners[idx];
}

bool OwnerRotator::HasWrappedForHeight(uint64_t height) const {
  const uint64_t zero_based = height > 0 ? height - 1 : 0;
  return (zero_based / m_rotate_every) >= m_owners.size();
}

bool ParseBlockTemplate(const UniValue& gbt, ParsedTemplate& out, std::string& err) {
  if (!gbt.isObject()) {
    err = "getblocktemplate result is not a JSON object";
    return false;
  }

  std::string prev_hex, bits_hex, payload_hex, state_hex, ring_hex, exec_hex, bridge_hex, body_hex;
  int64_t height = 0;
  int64_t curtime = 0;
  int64_t basefee = 0;

  if (!RequireStrField(gbt, "previousblockhash", prev_hex, err) || !RequireIntField(gbt, "height", height, err) ||
      !RequireStrField(gbt, "bits", bits_hex, err) || !RequireIntField(gbt, "curtime", curtime, err) ||
      !RequireIntField(gbt, "basefee", basefee, err) || !RequireStrField(gbt, "payloadroot", payload_hex, err) ||
      !RequireStrField(gbt, "stateroot", state_hex, err) || !RequireStrField(gbt, "ringroot", ring_hex, err) ||
      !RequireStrField(gbt, "executionroot", exec_hex, err) || !RequireStrField(gbt, "bridgeroot", bridge_hex, err) ||
      !RequireStrField(gbt, "body", body_hex, err)) {
    return false;
  }

  if (height < 1) {
    err = "getblocktemplate height must be >= 1";
    return false;
  }
  if (curtime < 0 || curtime > static_cast<int64_t>(std::numeric_limits<uint32_t>::max())) {
    err = "getblocktemplate curtime out of uint32 range";
    return false;
  }
  if (basefee < 0) {
    err = "getblocktemplate basefee must be >= 0";
    return false;
  }

  const auto prev_opt = uint256::FromHex(prev_hex);
  if (!prev_opt) {
    err = "getblocktemplate invalid previousblockhash hex";
    return false;
  }

  if (bits_hex.empty() || bits_hex.size() > 8 || !IsHex(bits_hex)) {
    err = "getblocktemplate invalid bits hex";
    return false;
  }
  const auto bits_opt = ToIntegral<uint32_t>(bits_hex, 16);
  if (!bits_opt) {
    err = "getblocktemplate bits failed uint32 parse";
    return false;
  }
  const arith_uint256 target = specie::consensus::GetTargetFromBits(*bits_opt);
  if (target == 0) {
    err = "getblocktemplate bits expands to zero/invalid target";
    return false;
  }

  if (body_hex.empty() || (body_hex.size() % 2) != 0 || !IsHex(body_hex)) {
    err = "getblocktemplate invalid body hex";
    return false;
  }

  ParsedTemplate parsed;
  parsed.header.SetNull();
  parsed.header.nVersion = 1;
  parsed.header.hashPrevBlock = *prev_opt;
  parsed.header.nTime = static_cast<uint32_t>(curtime);
  parsed.header.nBits = *bits_opt;
  parsed.header.nNonce = 0;
  parsed.header.rulesVersion = 1;
  parsed.header.extraNonce = 0;
  parsed.header.baseFee = static_cast<uint64_t>(basefee);

  if (!ParseFixedHexBytes(payload_hex, parsed.header.payloadRoot.begin(), 32, err, "payloadroot") ||
      !ParseFixedHexBytes(state_hex, parsed.header.stateRoot.begin(), 48, err, "stateroot") ||
      !ParseFixedHexBytes(ring_hex, parsed.header.ringRoot.begin(), 48, err, "ringroot") ||
      !ParseFixedHexBytes(exec_hex, parsed.header.executionRoot.begin(), 48, err, "executionroot") ||
      !ParseFixedHexBytes(bridge_hex, parsed.header.bridgeRoot.begin(), 48, err, "bridgeroot")) {
    return false;
  }

  const auto midstate = specie::crypto::PrepareExtraNonceMidstate(parsed.header);
  if (!midstate) {
    err = "getblocktemplate header carries a non-canonical Word root";
    return false;
  }
  parsed.midstate = *midstate;
  parsed.body = ParseHex(body_hex);
  parsed.height = height;
  parsed.bits = *bits_opt;
  parsed.target = target;
  parsed.prev_hash_hex = prev_hex;

  const UniValue& cbv = gbt.find_value("coinbasevalue");
  if (cbv.isNum() && cbv.getInt<int64_t>() >= 0)
    parsed.coinbase_value = static_cast<uint64_t>(cbv.getInt<int64_t>());
  const UniValue& sa = gbt.find_value("split_applied");
  if (sa.isBool())
    parsed.split_applied = sa.get_bool();
  const UniValue& txs = gbt.find_value("transactions");
  if (txs.isArray())
    parsed.tx_count = txs.size();

  out = std::move(parsed);
  return true;
}

std::vector<uint8_t> AssembleSolvedBlock(const ParsedTemplate& tmpl, uint64_t extra_nonce) {
  CBlockHeader hdr = tmpl.header;
  hdr.extraNonce = extra_nonce;
  const auto hdr_bytes = hdr.Serialize();
  std::vector<uint8_t> block;
  block.reserve(hdr_bytes.size() + tmpl.body.size());
  block.insert(block.end(), hdr_bytes.begin(), hdr_bytes.end());
  block.insert(block.end(), tmpl.body.begin(), tmpl.body.end());
  return block;
}

bool MineRange(const specie::crypto::PowExtraNonceMidstate& ms,
               const arith_uint256& target,
               uint64_t start_xn,
               uint64_t count,
               const std::atomic<bool>& stop,
               uint64_t& found_xn,
               uint256& found_hash,
               std::atomic<uint64_t>& attempts_counter) {
  constexpr uint64_t kReportStride = 256;
  uint64_t batch = 0;
  for (uint64_t i = 0; i < count; ++i) {
    if ((i & (kReportStride - 1u)) == 0u) {
      if (batch > 0) {
        attempts_counter.fetch_add(batch, std::memory_order_relaxed);
        batch = 0;
      }
      if (stop.load(std::memory_order_relaxed))
        return false;
    }
    const uint64_t xn = start_xn + i;
    const uint256 h = specie::crypto::HashWithExtraNonce(ms, xn);
    ++batch;
    if (UintToArith256(h) <= target) {
      attempts_counter.fetch_add(batch, std::memory_order_relaxed);
      found_xn = xn;
      found_hash = h;
      return true;
    }
  }
  if (batch > 0)
    attempts_counter.fetch_add(batch, std::memory_order_relaxed);
  return false;
}

}
