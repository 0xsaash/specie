// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// AggregateVerifier: the injectable seam the connect path (rule:aggproof) calls instead of
// specie_verify_aggregate directly.
//
// It lets tests script verdicts and capture the node-derived inputs (a mock verifier), since real
// proving takes minutes. The default build uses NullVerifier; the real FoldVerifier is compiled only
// under SPECIE_HAVE_FOLD.
// The seam is enforcing, not advisory: rule:aggproof is on by default on value-bearing networks, and
// its verdict is the only thing behind a bridge-in release, whose proof is checked in-circuit.
// VK_UNAVAILABLE shares the positive range with reject codes: do not penalise the sender for it.
#ifndef SPECIE_CONSENSUS_FOLD_AGGREGATE_VERIFIER_HPP
#define SPECIE_CONSENSUS_FOLD_AGGREGATE_VERIFIER_HPP

#include "consensus/consensus_constants.h"

#include <cstdint>
#include <memory>
#include <span>

namespace specie::consensus::fold {

// Sentinel meaning no real verifier is linked; callers log and skip, never reject.
inline constexpr int32_t VERIFIER_UNAVAILABLE = -1;

// No verifying key is pinned for this ruleset and ring depth; a local gap, not a bad proof.
inline constexpr int32_t VK_UNAVAILABLE = 2;

// A bound input has the wrong length; the same code specie_verify_aggregate gives bad input.
inline constexpr int32_t MALFORMED_INPUT = 1;

// The verifier reads fixed-length header, work and genesis fields with no length prefix.
inline bool AggregateInputsWellSized(std::span<const uint8_t> header,
                                     std::span<const uint8_t> cum_work_be,
                                     std::span<const uint8_t> genesis_root48,
                                     std::span<const uint8_t> genesis_id32) {
  return header.size() == static_cast<size_t>(specie::consensus::HEADER_BYTES) && cum_work_be.size() == 32 &&
         genesis_root48.size() == 48 && genesis_id32.size() == 32;
}

// Interface that checks an aggregate binds the node-derived header, height, work and genesis.
struct AggregateVerifier {
  virtual ~AggregateVerifier() = default;

  // Verifies agg under the VK for rules_version; returns the verifier rc or VERIFIER_UNAVAILABLE.
  virtual int32_t Verify(uint32_t rules_version,
                         std::span<const uint8_t> header,
                         uint64_t height,
                         std::span<const uint8_t> cum_work_be,
                         std::span<const uint8_t> genesis_root48,
                         std::span<const uint8_t> genesis_id32,
                         std::span<const uint8_t> agg) = 0;
};

// Verifier that always returns VERIFIER_UNAVAILABLE; used when no fold is linked.
struct NullVerifier final : AggregateVerifier {
  int32_t Verify(uint32_t,
                 std::span<const uint8_t>,
                 uint64_t,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>) override {
    return VERIFIER_UNAVAILABLE;
  }
};

// Builds the real verifier; defined only when the node is built with SPECIE_HAVE_FOLD.
std::unique_ptr<AggregateVerifier> MakeFoldVerifier(uint32_t ring_depth);

}

#endif
