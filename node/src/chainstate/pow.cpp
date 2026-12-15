// Copyright (c) 2009-2010 Satoshi Nakamoto
// Copyright (c) 2009-2022 The Bitcoin Core developers
// Copyright (c) 2020 The Bitcoin Cash developers (ASERT DAA)
// Copyright (c) 2024 The Scash developers
// Copyright (c) 2025 The Specie developers
// Distributed under the MIT software license
// Proof-of-work helpers for the chain: the ASERT difficulty kernel and header/nBits utilities.
// CalculateASERT computes the next target from an anchor target, the elapsed time and height distance
// using 512-bit intermediate math, clamped to the PoW limit. CheckProofOfWork recomputes the header's
// Blake3 combiner hash and requires it to meet the target encoded in nBits.
// The index-aware difficulty wrapper lives in the chainstate consensus graft, not in this file.

#include "chainstate/pow.hpp"
#include "chainstate/arith_uint512.hpp"

#include "chainstate/chainparams.hpp"
#include "chainstate/blake3_pow.hpp"
#include "util/logging.hpp"

#include <cassert>
#include <cstdlib>
#include <cstring>
#include <stdexcept>

namespace specie {
namespace consensus {

// Returns the next required target under ASERT, scaled from the anchor target and clamped to powLimit.
arith_uint256 CalculateASERT(
    const arith_uint256& refTarget,
    const int64_t nPowTargetSpacing,
    const int64_t nTimeDiff,
    const int64_t nHeightDiff,
    const arith_uint256& powLimit,
    const int64_t nHalfLife) noexcept {
  assert(refTarget > 0 && refTarget <= powLimit);


  assert(nHeightDiff >= 0);



  assert(llabs(nTimeDiff - nPowTargetSpacing * nHeightDiff) < (1ll << (63 - 16)));
  const int64_t exponent = ((nTimeDiff - nPowTargetSpacing * (nHeightDiff + 1)) * 65536) / nHalfLife;

  static_assert(int64_t(-1) >> 1 == int64_t(-1), "ASERT algorithm needs arithmetic shift support");


  int64_t shifts = exponent >> 16;
  const auto frac = uint16_t(exponent);
  assert(exponent == (shifts * 65536) + frac);

  const uint32_t factor =
      65536 +
      ((+195766423245049ull * frac + 971821376ull * frac * frac + 5127ull * frac * frac * frac + (1ull << 47)) >> 48);

  arith_uint512 nextTarget512 = WidenTo512(refTarget) * factor;
  arith_uint512 powLimit512 = WidenTo512(powLimit);

  shifts -= 16;
  if (shifts <= 0) {
    nextTarget512 >>= -shifts;
  } else {
    const auto nextTarget512Shifted = nextTarget512 << shifts;
    if ((nextTarget512Shifted >> shifts) != nextTarget512) {
      nextTarget512 = powLimit512;
    } else {
      nextTarget512 = nextTarget512Shifted;
    }
  }

  if (nextTarget512 > powLimit512) {
    nextTarget512 = powLimit512;
  }

  arith_uint256 nextTarget = NarrowTo256(nextTarget512);

  if (nextTarget == 0) {
    nextTarget = arith_uint256(1);
  } else if (nextTarget > powLimit) {
    nextTarget = powLimit;
  }

  return nextTarget;
}


// Converts compact nBits to a floating-point difficulty, or 0 if nBits is invalid.
double GetDifficulty(uint32_t nBits, const chainstate::ChainParams& params) {
  const auto& consensus = params.GetConsensus();
  arith_uint256 powLimit = UintToArith256(consensus.powLimit);

  bool fNegative, fOverflow;
  arith_uint256 target;
  target.SetCompact(nBits, &fNegative, &fOverflow);

  if (fNegative || fOverflow || target == 0 || target > powLimit) {
    return 0.0;
  }

  int nShift = (nBits >> 24) & 0xff;
  double dDiff = static_cast<double>(0x0000ffff) / static_cast<double>(nBits & 0x00ffffff);

  while (nShift < 29) {
    dDiff *= 256.0;
    nShift++;
  }
  while (nShift > 29) {
    dDiff /= 256.0;
    nShift--;
  }

  return dDiff;
}

// Expands compact nBits to a 256-bit target, returning 0 if negative, overflowing or zero.
arith_uint256 GetTargetFromBits(uint32_t nBits) {
  arith_uint256 target;
  bool fNegative;
  bool fOverflow;
  target.SetCompact(nBits, &fNegative, &fOverflow);

  if (fNegative || fOverflow || target == 0) {
    return arith_uint256(0);
  }

  return target;
}

// Checks that the header's PoW hash meets the target in nBits and is within powLimit.
bool CheckProofOfWork(
    const CBlockHeader& block,
    uint32_t nBits,
    const chainstate::ChainParams& params,
    crypto::POWVerifyMode mode,
    uint256* outHash) {
  const auto& consensus = params.GetConsensus();

  if (mode != crypto::POWVerifyMode::MINING) {
    LOG_CHAIN_TRACE("CheckProofOfWork: block_hash={} nBits={:#x} mode=VERIFY", block.GetHash().ToString().substr(0, 16), nBits);
  }

  bool fNegative, fOverflow;
  arith_uint256 bnTarget;
  bnTarget.SetCompact(nBits, &fNegative, &fOverflow);
  if (fNegative || bnTarget == 0 || fOverflow) {
    LOG_CHAIN_TRACE("CheckProofOfWork: FAILED - invalid nBits (negative={} overflow={} zero={})", fNegative, fOverflow,
                    bnTarget == 0);
    return false;
  }
  if (bnTarget > UintToArith256(consensus.powLimit)) {
    LOG_CHAIN_TRACE("CheckProofOfWork: FAILED - target exceeds powLimit");
    return false;
  }

  if (outHash == nullptr && mode == crypto::POWVerifyMode::MINING) {
    throw std::runtime_error("MINING mode requires outHash parameter");
  }

  const auto ph = crypto::PowHash(block);
  if (!ph) {
    LOG_CHAIN_TRACE("CheckProofOfWork: FAILED - non-canonical header root limb (>= field prime)");
    return false;
  }
  const uint256 h = *ph;
  const bool fMeetsTarget = (UintToArith256(h) <= bnTarget);

  if (mode == crypto::POWVerifyMode::MINING) {
    *outHash = h;
    return fMeetsTarget;
  }

  if (!fMeetsTarget) {
    LOG_CHAIN_TRACE("CheckProofOfWork: FAILED - hash > target");
    return false;
  }
  if (outHash != nullptr) *outHash = h;
  LOG_CHAIN_TRACE("CheckProofOfWork: SUCCESS");
  return true;
}

}
}
