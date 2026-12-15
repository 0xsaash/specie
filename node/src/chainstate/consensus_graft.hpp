// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// consensus_graft: the two consensus helpers that read the block index (::CBlockIndex).
// The rest of the consensus layer is index-agnostic: header and proof-of-work checks take a header
// plus ChainParams, and CalculateASERT takes bare arithmetic. Only GetNextWorkRequired and
// ContextualCheckBlockHeader read a CBlockIndex, and only its nHeight, GetAncestor, nBits, nTime and
// GetMedianTimePast. Both delegate to the shared specie::consensus::CalculateASERT.

#ifndef SPECIE_CHAINSTATE_CONSENSUS_GRAFT_HPP
#define SPECIE_CHAINSTATE_CONSENSUS_GRAFT_HPP

#include <chain.h>
#include "chainstate/chainparams.hpp"
#include "chainstate/validation.hpp"

#include <cstdint>

namespace specie::chainstate {

// ASERT nBits for a block built on pindexPrev; powLimit for genesis, regtest or before the anchor.
uint32_t GetNextWorkRequired(const CBlockIndex* pindexPrev, const specie::chainstate::ChainParams& params);

// Index-free ASERT nBits for a block given its parent's and the anchor block's height and time.
uint32_t RequiredBitsForHeader(const specie::chainstate::ChainParams& params,
                               int64_t parent_height,
                               int64_t parent_time,
                               int64_t anchor_height,
                               uint32_t anchor_nbits,
                               int64_t anchor_time);

// True if a candidate header's nBits exactly equals the ASERT-required value for its height.
bool CheckAsertPresyncDifficulty(const specie::chainstate::ChainParams& params,
                                 int64_t candidate_height,
                                 uint32_t candidate_nbits,
                                 int64_t parent_time,
                                 int64_t anchor_height,
                                 uint32_t anchor_nbits,
                                 int64_t anchor_time);

// Checks a header against its parent: ASERT nBits, time above median-time-past, not too far ahead.
bool ContextualCheckBlockHeader(const CBlockHeader& header,
                                const CBlockIndex* pindexPrev,
                                const specie::chainstate::ChainParams& params,
                                int64_t adjusted_time,
                                specie::validation::ValidationState& state);

}

#endif
