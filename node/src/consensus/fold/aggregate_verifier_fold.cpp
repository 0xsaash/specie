// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// FoldVerifier, the production AggregateVerifier: calls specie_verify_aggregate with the verifier key
// selected by rulesVersion and ring depth (FoldVkFor). Compiled only under SPECIE_HAVE_FOLD, which
// links libspecie_fold.a.
//
// init.cpp installs it for every validator on a value-bearing network, where rule:aggproof
// enforcement is the default. NullVerifier is only the fallback for a plain regtest node or a build
// without the fold library.

#include "consensus/fold/aggregate_verifier.hpp"
#include "consensus/fold/fold_vk.hpp"

#include "specie_fold.h"

namespace specie::consensus::fold {

namespace {
struct FoldVerifier final : AggregateVerifier {
  // The coinbase-maturity ring depth is baked into the VK, so verification must use the depth
  // the chain runs at (mainnet 7, regtest 3).
  uint32_t m_ring_depth;
  explicit FoldVerifier(uint32_t ring_depth) : m_ring_depth(ring_depth) {}

  int32_t Verify(uint32_t rules_version,
                 std::span<const uint8_t> header,
                 uint64_t height,
                 std::span<const uint8_t> cum_work_be,
                 std::span<const uint8_t> genesis_root48,
                 std::span<const uint8_t> genesis_id32,
                 std::span<const uint8_t> agg) override {
    if (!AggregateInputsWellSized(header, cum_work_be, genesis_root48, genesis_id32))
      return MALFORMED_INPUT;
    const std::span<const uint8_t> vk = FoldVkFor(rules_version, m_ring_depth);
    // No VK is pinned for this (ruleset, ring depth): a local gap, not a fault of the sender.
    if (vk.empty())
      return VK_UNAVAILABLE;
    return specie_verify_aggregate(vk.data(),
                                   vk.size(),
                                   header.data(),
                                   height,
                                   cum_work_be.data(),
                                   genesis_root48.data(),
                                   genesis_id32.data(),
                                   agg.data(),
                                   agg.size());
  }
};
}

// Creates the production aggregate verifier bound to the given per-network ring depth.
std::unique_ptr<AggregateVerifier> MakeFoldVerifier(uint32_t ring_depth) {
  return std::make_unique<FoldVerifier>(ring_depth);
}

}
