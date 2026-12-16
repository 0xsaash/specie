// Copyright (c) 2009-2022 The Bitcoin Core developers
// Copyright (c) 2025 The Specie developers
// Distributed under the MIT software license
// Context-free block header validation: version floor, rulesVersion, Blake3 proof of work.
// Also holds the headers-sync helpers (PoW pre-filter, continuity check, cumulative work).
// The contextual check (nBits against ASERT, median-time-past, future bound) lives with the block
// index code, since it needs the parent index entry.

#include "chainstate/validation.hpp"

#include "chainstate/block.hpp"
#include "chainstate/chainparams.hpp"
#include "chainstate/pow.hpp"
#include "util/logging.hpp"
#include <consensus/consensus_constants.h>
#include <uint256.h>

namespace specie {
namespace validation {

bool CheckBlockHeaderFields(const CBlockHeader& header, const chainstate::ChainParams& , ValidationState& state) {
  using RC = ValidationState::RejectClass;
  if (header.nVersion < MIN_BLOCK_VERSION) {
    return state.Invalid(RC::CONSENSUS, "bad-version", "block version too old: " + std::to_string(header.nVersion));
  }
  if (header.nVersion != BLOCK_FORMAT_VERSION) {
    return state.Invalid(RC::CONSENSUS,
                         "bad-version",
                         "unsupported block version " + std::to_string(header.nVersion) + " (only " +
                             std::to_string(BLOCK_FORMAT_VERSION) + " is active)");
  }

  // rulesVersion selects the aggregate-proof verification key, so an unknown value must be
  // rejected here, before the PoW work, rather than taken on the header's word.
  if (static_cast<int64_t>(header.rulesVersion) != consensus::RULES_VERSION) {
    return state.Invalid(RC::CONSENSUS, "bad-rulesversion",
                         "unknown rulesVersion " + std::to_string(header.rulesVersion) + " (only " +
                         std::to_string(consensus::RULES_VERSION) + " is active)");
  }
  return true;
}

bool CheckBlockHeader(const CBlockHeader& header, const chainstate::ChainParams& params, ValidationState& state) {
  using RC = ValidationState::RejectClass;
  if (!CheckBlockHeaderFields(header, params, state)) return false;

  if (!consensus::CheckProofOfWork(header, header.nBits, params, crypto::POWVerifyMode::VERIFY)) {
    return state.Invalid(RC::CONSENSUS, "high-hash", "proof of work failed");
  }

  return true;
}





// Not wired into production: headers sync does not call it and the minimum chain work is
// zero on every network, so it is not an active DoS defence.
arith_uint256 CalculateHeadersWork(const std::vector<CBlockHeader>& headers) {
  arith_uint256 total_work = 0;

  for (const auto& header : headers) {
    arith_uint256 bnTarget;
    bool fNegative, fOverflow;
    bnTarget.SetCompact(header.nBits, &fNegative, &fOverflow);

    if (fNegative || fOverflow || bnTarget == 0) {
      continue;
    }

    arith_uint256 block_proof = (~bnTarget / (bnTarget + 1)) + 1;
    total_work += block_proof;
  }

  return total_work;
}

bool CheckHeadersPoW(const std::vector<CBlockHeader>& headers, const chainstate::ChainParams& params) {
  for (const auto& header : headers) {
    if (!consensus::CheckProofOfWork(header, header.nBits, params, crypto::POWVerifyMode::VERIFY)) {
      LOG_CHAIN_TRACE("Header failed PoW check: {}", header.GetHash().ToString().substr(0, 16));
      return false;
    }
  }

  return true;
}

bool CheckHeadersAreContinuous(const std::vector<CBlockHeader>& headers) {
  if (headers.empty()) {
    return true;
  }

  for (size_t i = 1; i < headers.size(); i++) {
    if (headers[i].hashPrevBlock != headers[i - 1].GetHash()) {
      LOG_CHAIN_TRACE("Headers not continuous at index {}: prevhash={}, expected={}", i,
                      headers[i].hashPrevBlock.ToString().substr(0, 16),
                      headers[i - 1].GetHash().ToString().substr(0, 16));
      return false;
    }
  }

  return true;
}

}
}
