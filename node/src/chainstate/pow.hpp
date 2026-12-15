// Copyright (c) 2009-2010 Satoshi Nakamoto
// Copyright (c) 2009-2022 The Bitcoin Core developers
// Copyright (c) 2020 The Bitcoin Cash developers (ASERT DAA)
// Copyright (c) 2024 The Scash developers
// Copyright (c) 2025 The Specie developers
// Distributed under the MIT software license
// Proof-of-work interface: ASERT difficulty adjustment and block proof-of-work checking.
// CalculateASERT computes the next target with the per-block exponential ASERT algorithm (as in
// Bitcoin Cash aserti3-2d): the target halves or doubles for each half-life the chain is ahead of or
// behind schedule. CheckProofOfWork recomputes the header's PoW hash and compares it with the target.
// The header stores no PoW hash; the block id is this recomputed hash.

#pragma once

#include "chainstate/block.hpp"
#include <arith_uint256.h>

#include <cstdint>

namespace specie {

namespace chainstate {
class ChainParams;
}

namespace crypto {
// VERIFY checks a header; MINING also returns the computed hash through outHash for the grinder.
enum class POWVerifyMode { VERIFY, MINING };
}

namespace consensus {


// Computes the next difficulty target from a reference target, elapsed time and height difference.
arith_uint256 CalculateASERT(
    const arith_uint256& refTarget,
    const int64_t nPowTargetSpacing,
    const int64_t nTimeDiff,
    const int64_t nHeightDiff,
    const arith_uint256& powLimit,
    const int64_t nHalfLife) noexcept;


// Returns difficulty as the ratio of the maximum target to the target for nBits (1.0 at genesis).
double GetDifficulty(uint32_t nBits, const chainstate::ChainParams& params);

// Expands compact nBits into the full 256-bit target.
arith_uint256 GetTargetFromBits(uint32_t nBits);

// Recomputes the header's PoW hash and returns whether it meets the target for nBits.
bool CheckProofOfWork(
    const CBlockHeader& block,
    uint32_t nBits,
    const chainstate::ChainParams& params,
    crypto::POWVerifyMode mode,
    uint256* outHash = nullptr);

}
}
