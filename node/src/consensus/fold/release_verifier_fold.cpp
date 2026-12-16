// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// FoldReleaseVerifier: the production ReleaseVerifier, wrapping specie_accept_batch_release_stateless
// (the tip and relay accept screen for a batch of bridge-in releases).
// Compiled only under SPECIE_HAVE_FOLD because it links libspecie_fold. A value-bearing node
// installs it; a Rust-free build or plain regtest keeps NullReleaseVerifier.
// The node must run in production FRI mode for verdicts to match the pinned production corpus.

#include <array>

#include "consensus/fold/release_verifier.hpp"

#include "specie_fold.h"

namespace specie::consensus::fold {

namespace {
struct FoldReleaseVerifier final : ReleaseVerifier {
  int32_t VerifyBatch(uint32_t network_id,
                      uint64_t height,
                      std::span<const uint8_t> releases_bytes,
                      std::span<const uint8_t> proof,
                      std::span<const uint8_t> vk,
                      std::span<const uint8_t> param_words,
                      std::span<const uint8_t> reg_vk_commit,
                      std::span<const uint8_t> reg_burn_contract,
                      std::span<const uint8_t> reg_anchor) override {
    if (releases_bytes.size() < 4 || param_words.size() != 5 * 48 || reg_vk_commit.size() != 48 ||
        reg_burn_contract.size() != 48 || reg_anchor.size() != 48) {
      return -1;
    }
    if (proof.empty() || vk.empty()) {
      return 1;
    }
    return specie_accept_batch_release_stateless(network_id,
                                                 height,
                                                 releases_bytes.data(),
                                                 releases_bytes.size(),
                                                 proof.data(),
                                                 proof.size(),
                                                 vk.data(),
                                                 vk.size(),
                                                 param_words.data(),
                                                 reg_vk_commit.data(),
                                                 reg_burn_contract.data(),
                                                 reg_anchor.data());
  }
};
}

// Creates the fold-backed release verifier.
std::unique_ptr<ReleaseVerifier> MakeFoldReleaseVerifier() {
  return std::make_unique<FoldReleaseVerifier>();
}

// Sets the FRI mode and verifies the fold reports it, so accept never runs on the wrong mode.
bool SelectAndAssertReleaseFriMode(uint32_t fri_mode, std::string& err) {
  // Set explicitly rather than via the environment, then read back: a production node on the dev
  // common would reject every valid production release (a produce/verify split).
  const int32_t rc = specie_fold_set_fri_mode(fri_mode);
  const uint32_t got = specie_fold_active_fri_mode();
  if (rc != 0 || got != fri_mode) {
    err = "requested FRI mode " + std::to_string(fri_mode) + " but the fold reports " + std::to_string(got) +
          " (rc=" + std::to_string(rc) +
          ") — the release accept screen would run on the wrong common (a prod/dev produce-verify split)";
    return false;
  }
  return true;
}

// Queries the linked fold library for its derived release common-data SHA-256 and D_release and
// checks both against the compiled-in pin generated from docs/spec/verifier-profile.json.
bool CheckReleaseProfilePin(std::string& err) {
  std::array<uint8_t, 32> got_sha{};
  std::array<uint32_t, RELEASE_D_RELEASE.size()> got_d{};
  const int32_t rc = specie_fold_release_profile_pin(got_sha.data(), got_d.data());
  if (rc != 0) {
    err = "specie_fold_release_profile_pin returned error code " + std::to_string(rc);
    return false;
  }
  return CheckReleaseProfilePinValues(got_sha, got_d, err);
}

}
