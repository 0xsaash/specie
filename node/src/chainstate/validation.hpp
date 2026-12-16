// Copyright (c) 2009-2022 The Bitcoin Core developers
// Copyright (c) 2025 The Specie developers
// Distributed under the MIT software license
// Block header validation types and checks.
// Layer 1, headers-sync pre-filter: CheckHeadersPoW and CheckHeadersAreContinuous.
// Layer 2, context-free: CheckBlockHeader checks the version floor, rulesVersion and Blake3 PoW.
// Layer 3, contextual (parent required): nBits (ASERT) and timestamps, in ContextualCheckBlockHeader.
// ValidationState records why a check failed, with a RejectClass that says how to treat the peer.

#pragma once

#include <arith_uint256.h>

#include <cstdint>
#include <string>
#include <vector>

class CBlockHeader;

namespace specie {

namespace chainstate {
class ChainParams;
}

namespace validation {


// Outcome of a validation check: valid, invalid or system error, with reason and peer class.
class ValidationState {
public:
  enum class Result {
    VALID,
    INVALID,
    ERROR
  };

  // How a peer that supplied a rejected block or header is treated, mapped 1:1 to punishment.
  enum class RejectClass {
    CONSENSUS,
    CACHED_INVALID,
    TIME_FUTURE,
    MISSING_PREV,
    STORAGE,
  };

  ValidationState() : result_(Result::VALID), reject_class_(RejectClass::CONSENSUS) {}

  bool IsValid() const { return result_ == Result::VALID; }
  bool IsInvalid() const { return result_ == Result::INVALID; }
  bool IsError() const { return result_ == Result::ERROR; }

  // The class has no default on purpose, so a new reject reason must choose how peers are treated.
  // Marks the state invalid with a required peer-treatment class; always returns false.
  bool Invalid(RejectClass cls, const std::string& reject_reason, const std::string& debug_message = "") {
    result_ = Result::INVALID;
    reject_class_ = cls;
    reject_reason_ = reject_reason;
    debug_message_ = debug_message;
    return false;
  }

  // Marks the state as a local system error, never blamed on the peer; always returns false.
  bool Error(const std::string& reject_reason, const std::string& debug_message = "") {
    result_ = Result::ERROR;
    reject_class_ = RejectClass::STORAGE;
    reject_reason_ = reject_reason;
    debug_message_ = debug_message;
    return false;
  }

  RejectClass GetRejectClass() const { return reject_class_; }
  const std::string& GetRejectReason() const { return reject_reason_; }
  const std::string& GetDebugMessage() const { return debug_message_; }

private:
  Result result_;
  RejectClass reject_class_;
  std::string reject_reason_;
  std::string debug_message_;
};

// Context-free header check: fields plus PoW against header.nBits, not that nBits is right.
bool CheckBlockHeader(const CBlockHeader& header, const chainstate::ChainParams& params, ValidationState& state);

// CheckBlockHeader is these field checks plus the PoW check. The regtest skip-PoW seam runs
// only these, so version and ruleset drift is still caught.
// The version and rulesVersion checks of CheckBlockHeader, without the PoW recompute.
bool CheckBlockHeaderFields(const CBlockHeader& header, const chainstate::ChainParams& params, ValidationState& state);



static constexpr int64_t MAX_FUTURE_BLOCK_TIME = 2 * 60 * 60;

static constexpr int32_t MIN_BLOCK_VERSION = 1;
static constexpr int32_t BLOCK_FORMAT_VERSION = 1;

// Sums cumulative work of a header batch; headers with invalid nBits contribute zero.
arith_uint256 CalculateHeadersWork(const std::vector<CBlockHeader>& headers);

// Recomputes the PoW of each header and requires it to meet that header's nBits.
bool CheckHeadersPoW(const std::vector<CBlockHeader>& headers, const chainstate::ChainParams& params);

// True if each header's hashPrevBlock equals the previous header's hash.
bool CheckHeadersAreContinuous(const std::vector<CBlockHeader>& headers);

}
}
