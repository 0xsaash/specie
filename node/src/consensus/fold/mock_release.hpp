// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// MockReleaseVerifier is a scripted ReleaseVerifier for the routine test suite, needing no fold
// link and no production-parameter proof.
// It returns a configured code and records each call's inputs, so a test can assert that the node
// looked up the right registered words (vk_commit, burn_contract, anchor) for the release's chain
// and gated on the verdict. The real verification is pinned separately by release_accept_kat_test.
#ifndef SPECIE_CONSENSUS_FOLD_MOCK_RELEASE_HPP
#define SPECIE_CONSENSUS_FOLD_MOCK_RELEASE_HPP

#include "consensus/fold/release_verifier.hpp"

#include <cstdint>
#include <vector>

namespace specie::consensus::fold {

// Release verifier returning a fixed code and capturing every call's inputs in `calls`.
struct MockReleaseVerifier final : ReleaseVerifier {
  int32_t code{0};

  struct Call {
    uint64_t height{0};
    uint32_t b_cnt{0};
    std::vector<uint8_t> releases_bytes;
    std::vector<uint8_t> chain_id, dest, nf;
    uint64_t gross{0};
    std::vector<uint8_t> proof, vk, param_words, reg_vk_commit, reg_burn_contract, reg_anchor;
    size_t proof_len{0}, vk_len{0};
  };
  std::vector<Call> calls;

  int32_t VerifyBatch(uint32_t,
                      uint64_t height,
                      std::span<const uint8_t> releases_bytes,
                      std::span<const uint8_t> proof,
                      std::span<const uint8_t> vk,
                      std::span<const uint8_t> param_words,
                      std::span<const uint8_t> reg_vk_commit,
                      std::span<const uint8_t> reg_burn_contract,
                      std::span<const uint8_t> reg_anchor) override {
    Call c;
    c.height = height;
    c.releases_bytes.assign(releases_bytes.begin(), releases_bytes.end());
    if (releases_bytes.size() >= 4) {
      c.b_cnt = static_cast<uint32_t>(releases_bytes[0]) | (static_cast<uint32_t>(releases_bytes[1]) << 8) |
                (static_cast<uint32_t>(releases_bytes[2]) << 16) | (static_cast<uint32_t>(releases_bytes[3]) << 24);
    }
    if (releases_bytes.size() >= 4 + 156) {
      const uint8_t* r0 = releases_bytes.data() + 4;
      c.chain_id.assign(r0, r0 + 48);
      c.gross = 0;
      for (int k = 0; k < 8; ++k)
        c.gross |= static_cast<uint64_t>(r0[48 + k]) << (8 * k);
      c.dest.assign(r0 + 56, r0 + 104);
      c.nf.assign(r0 + 104, r0 + 152);
    }
    c.proof.assign(proof.begin(), proof.end());
    c.vk.assign(vk.begin(), vk.end());
    c.param_words.assign(param_words.begin(), param_words.end());
    c.reg_vk_commit.assign(reg_vk_commit.begin(), reg_vk_commit.end());
    c.reg_burn_contract.assign(reg_burn_contract.begin(), reg_burn_contract.end());
    c.reg_anchor.assign(reg_anchor.begin(), reg_anchor.end());
    c.proof_len = proof.size();
    c.vk_len = vk.size();
    calls.push_back(std::move(c));
    return code;
  }
};

}

#endif
