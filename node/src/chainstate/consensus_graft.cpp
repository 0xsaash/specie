// Copyright (c) 2009-2022 The Bitcoin Core developers
// Copyright (c) 2020 The Bitcoin Cash developers (ASERT DAA)
// Copyright (c) 2025 The Specie developers
// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license
// consensus_graft: ASERT difficulty and contextual header checks over the block index.
// RequiredBitsForHeader computes the required nBits from the anchor block's (height, nBits, time) and
// the parent's (height, time) without any CBlockIndex lookup, so the headers-sync presync gate and
// GetNextWorkRequired compute the identical value. ContextualCheckBlockHeader enforces the expected
// nBits, a timestamp above the median time past, and an upper bound on future timestamps.
// The arithmetic itself lives in the shared specie::consensus::CalculateASERT.

#include "consensus_graft.hpp"

#include "chainstate/pow.hpp"
#include <util/time.h>
#include <arith_uint256.h>

#include <cassert>
#include <string>

namespace specie::chainstate {

namespace {
namespace cc = specie::chainstate;
}

// Index-free ASERT nBits for a block given its parent's and the anchor block's height and time.
uint32_t RequiredBitsForHeader(const cc::ChainParams& params,
                               int64_t parent_height, int64_t parent_time,
                               int64_t anchor_height, uint32_t anchor_nbits, int64_t anchor_time) {
    const auto& consensus = params.GetConsensus();
    const arith_uint256 powLimit = UintToArith256(consensus.powLimit);

    if (parent_height < 0) return powLimit.GetCompact();
    if (params.GetChainType() == cc::ChainType::REGTEST) return powLimit.GetCompact();
    if (parent_height < anchor_height) return powLimit.GetCompact();

    bool fNegative = false, fOverflow = false;
    const arith_uint256 refTarget = arith_uint256().SetCompact(anchor_nbits, &fNegative, &fOverflow);
    if (fNegative || fOverflow || refTarget == 0 || refTarget > powLimit) return powLimit.GetCompact();
    // The reference is an on-schedule parent one spacing before the anchor time, so an on-schedule
    // chain has exponent 0 and its target equals the anchor's.
    const int64_t nTimeDiff = parent_time - anchor_time + consensus.nPowTargetSpacing;
    const int64_t nHeightDiff = parent_height - anchor_height;

    const arith_uint256 nextTarget = specie::consensus::CalculateASERT(
        refTarget, consensus.nPowTargetSpacing, nTimeDiff, nHeightDiff, powLimit, consensus.nASERTHalfLife);

    return nextTarget.GetCompact();
}

// True if a candidate header's nBits exactly equals the ASERT-required value for its height.
bool CheckAsertPresyncDifficulty(const cc::ChainParams& params,
                                 int64_t candidate_height, uint32_t candidate_nbits, int64_t parent_time,
                                 int64_t anchor_height, uint32_t anchor_nbits, int64_t anchor_time) {
    const uint32_t required = RequiredBitsForHeader(params, candidate_height - 1, parent_time,
                                                    anchor_height, anchor_nbits, anchor_time);
    return candidate_nbits == required;
}

// ASERT nBits for a block built on pindexPrev, via RequiredBitsForHeader.
uint32_t GetNextWorkRequired(const CBlockIndex* pindexPrev, const cc::ChainParams& params) {
    const auto& consensus = params.GetConsensus();

    if (pindexPrev == nullptr) {
        return UintToArith256(consensus.powLimit).GetCompact();
    }
    if (params.GetChainType() == cc::ChainType::REGTEST ||
        pindexPrev->nHeight < consensus.nASERTAnchorHeight) {
        return UintToArith256(consensus.powLimit).GetCompact();
    }

    const CBlockIndex* pindexAnchor = pindexPrev->GetAncestor(consensus.nASERTAnchorHeight);
    assert(pindexAnchor != nullptr);
    assert(pindexAnchor->nHeight == consensus.nASERTAnchorHeight);

    return RequiredBitsForHeader(params,
                                 static_cast<int64_t>(pindexPrev->nHeight), static_cast<int64_t>(pindexPrev->nTime),
                                 consensus.nASERTAnchorHeight, pindexAnchor->nBits,
                                 static_cast<int64_t>(pindexAnchor->nTime));
}

// Checks nBits, median-time-past and future-time bounds of a header against its parent.
bool ContextualCheckBlockHeader(const CBlockHeader& header,
                                const CBlockIndex* pindexPrev,
                                const cc::ChainParams& params,
                                int64_t adjusted_time,
                                specie::validation::ValidationState& state) {
    using RC = specie::validation::ValidationState::RejectClass;
    const uint32_t expected_bits = GetNextWorkRequired(pindexPrev, params);
    if (header.nBits != expected_bits) {
        return state.Invalid(RC::CONSENSUS, "bad-diffbits", "incorrect difficulty: expected " + std::to_string(expected_bits) +
                                                 ", got " + std::to_string(header.nBits));
    }

    if (pindexPrev) {
        const int64_t median_time_past = pindexPrev->GetMedianTimePast();
        if (header.nTime <= median_time_past) {
            return state.Invalid(RC::CONSENSUS, "time-too-old", "block's timestamp is too early: " + std::to_string(header.nTime) +
                                                     " <= MTP-11 " + std::to_string(median_time_past));
        }
    }

    // spec: rule:futuretime
    if (static_cast<int64_t>(header.nTime) > adjusted_time + specie::validation::MAX_FUTURE_BLOCK_TIME) {
        return state.Invalid(RC::TIME_FUTURE, "time-too-new", "block timestamp too far in future: " + std::to_string(header.nTime) +
                                                 " > " + std::to_string(adjusted_time + specie::validation::MAX_FUTURE_BLOCK_TIME));
    }

    // spec: rule:futuretime
    const int64_t system_time = GetTime<std::chrono::seconds>().count();
    if (static_cast<int64_t>(header.nTime) > system_time + specie::validation::MAX_FUTURE_BLOCK_TIME) {
        return state.Invalid(RC::TIME_FUTURE, "time-too-new-absolute", "block timestamp too far ahead of system time: " +
                                                          std::to_string(header.nTime) + " > " +
                                                          std::to_string(system_time + specie::validation::MAX_FUTURE_BLOCK_TIME));
    }

    return true;
}

}
