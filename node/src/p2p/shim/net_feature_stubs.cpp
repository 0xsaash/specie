// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Inert definitions of optional net features that peer code references but Specie does not run.
// Each symbol must link but is switched off at runtime, so a minimal definition is correct:
// the testnet difficulty-transition check permits everything (ASERT is enforced when a header is
// accepted), the BIP157 block filter index is absent, and the fee filter rounder is the identity.
// A real implementation replaces a stub if its feature is enabled.

#include <pow.h>
#include <blockfilter.h>
#include <index/blockfilterindex.h>
#include <policy/fees/block_policy_estimator.h>
#include <policy/feerate.h>
#include <consensus/amount.h>
#include <random.h>

#include <set>
#include <string>
#include <vector>

bool PermittedDifficultyTransition(const Consensus::Params&, int64_t, uint32_t, uint32_t) {
  return true;
}

BlockFilterIndex* GetBlockFilterIndex(BlockFilterType) {
  return nullptr;
}

const std::string& BlockFilterTypeName(BlockFilterType) {
  static const std::string kBasic{"basic"};
  return kBasic;
}

bool BlockFilterIndex::LookupFilterHeader(const CBlockIndex*, uint256&) {
  return false;
}
bool BlockFilterIndex::LookupFilterRange(int, const CBlockIndex*, std::vector<BlockFilter>&) const {
  return false;
}
bool BlockFilterIndex::LookupFilterHashRange(int, const CBlockIndex*, std::vector<uint256>&) const {
  return false;
}

FeeFilterRounder::FeeFilterRounder(const CFeeRate&, FastRandomContext& rng) : m_fee_set{}, insecure_rand(rng) {}

CAmount FeeFilterRounder::round(CAmount currentMinFee) {
  return currentMinFee;
}
