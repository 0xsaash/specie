// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks that the embedded fold verification keys match their pinned digests. fold_vk.gen.h is
// generated from the vendored conformance keys. If it drifts, the node's verifier disagrees
// with the network: validators reject every real aggregate and producers mint proofs the chain
// refuses. CheckFoldVkDigest() guards this at startup; this test keeps the check in the
// always-run suite, since the other caller builds only with SPECIE_HAVE_FOLD. Also checks that
// FoldVkFor selects the pinned key for the active ruleset and no key for an unknown one.

#include <consensus/fold/fold_vk.hpp>
#include <consensus/fold/release_verifier.hpp>
#include <consensus/consensus_constants.h>

#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <fstream>
#include <sstream>
#include <string>

using specie::consensus::fold::CheckFoldVkDigest;
using specie::consensus::fold::FoldVkDigestHex;
using specie::consensus::fold::FoldVkFor;

namespace {
UniValue ReadJson(std::ifstream f, const char* description) {
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open " << description);
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse " << description);
  return j;
}

std::string PinnedDigest(const char* path) {
  return ReadJson(std::ifstream(path), path)["fold_vk_sha256"].get_str();
}
}

BOOST_AUTO_TEST_SUITE(fold_vk_digest)

BOOST_AUTO_TEST_CASE(rebake_records_both_network_key_digests) {
  const auto stamp = ReadJson(std::ifstream("conformance/rebake_provenance.json"), "rebake provenance");
  const auto& digests = stamp["fold_vk_sha256"];
  BOOST_CHECK_EQUAL(digests["mainnet"].get_str(), PinnedDigest("conformance/mainnet/fold_vk.json"));
  BOOST_CHECK_EQUAL(digests["regtest"].get_str(), PinnedDigest("conformance/regtest/fold_vk.json"));
}

BOOST_AUTO_TEST_CASE(embedded_vks_match_their_pinned_digests) {
  BOOST_CHECK_MESSAGE(CheckFoldVkDigest(),
                      "an embedded fold VK does not match its pinned digest — fold_vk.gen.h has drifted "
                      "from conformance/. This build would reject every valid aggregate; regenerate it.");
}

BOOST_AUTO_TEST_CASE(selector_returns_the_pinned_key_for_the_active_ruleset) {
  const auto rv = static_cast<uint32_t>(specie::consensus::RULES_VERSION);

  const auto mainnet = FoldVkFor(rv, specie::consensus::fold::RING_DEPTH_MAINNET);
  BOOST_REQUIRE_MESSAGE(!mainnet.empty(), "a VK is pinned for the active ruleset at mainnet ring depth");
  BOOST_CHECK_EQUAL(FoldVkDigestHex(mainnet.data(), mainnet.size()),
                    std::string(specie::consensus::fold::FOLD_VK_SHA256));
}

BOOST_AUTO_TEST_CASE(regtest_depth_selects_the_regtest_key) {
  const auto rv = static_cast<uint32_t>(specie::consensus::RULES_VERSION);
  const std::string regtest_pin = PinnedDigest("conformance/regtest/fold_vk.json");
  const std::string mainnet_pin = PinnedDigest("conformance/mainnet/fold_vk.json");
  BOOST_REQUIRE_MESSAGE(regtest_pin != mainnet_pin, "regtest and mainnet VKs must be distinct for this to bite");

  const auto mainnet = FoldVkFor(rv, specie::consensus::fold::RING_DEPTH_MAINNET);
  BOOST_REQUIRE(!mainnet.empty());
  BOOST_CHECK_EQUAL(FoldVkDigestHex(mainnet.data(), mainnet.size()), mainnet_pin);

  const auto regtest = FoldVkFor(rv, specie::consensus::fold::RING_DEPTH_REGTEST);
  BOOST_REQUIRE_MESSAGE(!regtest.empty(), "a VK is pinned for the active ruleset at regtest ring depth");
  BOOST_CHECK_EQUAL(FoldVkDigestHex(regtest.data(), regtest.size()), regtest_pin);
}

BOOST_AUTO_TEST_CASE(unknown_ring_depth_selects_no_key) {
  const auto rv = static_cast<uint32_t>(specie::consensus::RULES_VERSION);
  for (const uint32_t depth : {0u, 1u, 2u, 4u, 5u, 6u, 8u, 0xFFFFFFFFu})
    BOOST_CHECK_MESSAGE(FoldVkFor(rv, depth).empty(), "ring depth " << depth << " selects NO VK (fails closed)");
}

BOOST_AUTO_TEST_CASE(unknown_ruleset_selects_no_key) {
  const auto rv = static_cast<uint32_t>(specie::consensus::RULES_VERSION);
  BOOST_CHECK_MESSAGE(FoldVkFor(rv + 1, specie::consensus::fold::RING_DEPTH_MAINNET).empty(),
                      "an unknown rulesVersion selects NO VK (fails closed)");
  BOOST_CHECK_MESSAGE(FoldVkFor(0, specie::consensus::fold::RING_DEPTH_MAINNET).empty(),
                      "rulesVersion 0 selects NO VK (fails closed)");
}

BOOST_AUTO_TEST_CASE(release_profile_pin_matches_json_and_rejects_mismatch) {
  const auto profile = ReadJson(std::ifstream("docs/spec/verifier-profile.json"), "verifier profile");
  const auto& rel = profile["release"];
  const std::string want_sha = rel["common_data"]["sha256"].get_str();
  BOOST_CHECK_EQUAL(std::string(specie::consensus::fold::RELEASE_COMMON_SHA256), want_sha);

  const auto& want_d = rel["d_release"];
  BOOST_REQUIRE_EQUAL(want_d.size(), 8u);
  for (size_t i = 0; i < 8; ++i) {
    BOOST_CHECK_EQUAL(specie::consensus::fold::RELEASE_D_RELEASE[i],
                      static_cast<uint32_t>(want_d[i].getInt<int64_t>()));
  }

  std::string err;
  auto sha = specie::consensus::fold::RELEASE_COMMON_SHA256_BYTES;
  auto d = specie::consensus::fold::RELEASE_D_RELEASE;
  BOOST_CHECK_MESSAGE(specie::consensus::fold::CheckReleaseProfilePinValues(sha, d, err), err);

  sha[0] ^= 0x01;
  err.clear();
  BOOST_CHECK(!specie::consensus::fold::CheckReleaseProfilePinValues(sha, d, err));
  BOOST_CHECK(err.find("release-common.bin") != std::string::npos);

  sha = specie::consensus::fold::RELEASE_COMMON_SHA256_BYTES;
  d[7] ^= 0x01;
  err.clear();
  BOOST_CHECK(!specie::consensus::fold::CheckReleaseProfilePinValues(sha, d, err));
  BOOST_CHECK(err.find("D_release[7]") != std::string::npos);
}

BOOST_AUTO_TEST_SUITE_END()
