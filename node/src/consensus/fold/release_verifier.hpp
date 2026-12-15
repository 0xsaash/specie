// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// ReleaseVerifier: injectable seam the connect path calls to verify a bridge-in release-batch proof
// at the node's own tip, instead of calling specie_accept_batch_release_stateless directly.
//
// The seam makes the check testable with a mock that scripts a code and captures inputs, and keeps
// the default build free of fold code (NullReleaseVerifier; the real one needs SPECIE_HAVE_FOLD).
// The accept gate checks H(vk) equals the registered vk_commit and the param and public-input
// bindings. A Null verifier means no tip verify: the fold still verifies the release in-circuit.
// The tip verify only rejects a bad release earlier; it never accepts one the fold would reject.
#ifndef SPECIE_CONSENSUS_FOLD_RELEASE_VERIFIER_HPP
#define SPECIE_CONSENSUS_FOLD_RELEASE_VERIFIER_HPP

#include <cstdint>
#include <memory>
#include <span>
#include <string>

namespace specie::consensus::fold {

// Sentinel meaning no real verifier is linked; callers skip the tip verify rather than reject.
inline constexpr int32_t RELEASE_VERIFIER_UNAVAILABLE = -100;

// Interface for verifying a 1-to-32-release batch proof against the registered root of trust.
struct ReleaseVerifier {
  virtual ~ReleaseVerifier() = default;

  // Verifies a release-batch proof at height; 0 is success.
  virtual int32_t VerifyBatch(uint64_t height,
                              std::span<const uint8_t> releases_bytes,
                              std::span<const uint8_t> proof,
                              std::span<const uint8_t> vk,
                              std::span<const uint8_t> param_words,
                              std::span<const uint8_t> reg_vk_commit,
                              std::span<const uint8_t> reg_burn_contract,
                              std::span<const uint8_t> reg_anchor) = 0;
};

// Default verifier that always answers UNAVAILABLE.
struct NullReleaseVerifier final : ReleaseVerifier {
  int32_t VerifyBatch(uint64_t,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>) override {
    return RELEASE_VERIFIER_UNAVAILABLE;
  }
};

// Creates the real verifier wrapping specie_accept_release_stateless; needs SPECIE_HAVE_FOLD.
std::unique_ptr<ReleaseVerifier> MakeFoldReleaseVerifier();

// Sets the fold FRI mode (0 prod, 1 dev) and checks it took effect; false with err otherwise.
bool SelectAndAssertReleaseFriMode(uint32_t fri_mode, std::string& err);

}

#endif
