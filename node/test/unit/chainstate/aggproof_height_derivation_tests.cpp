// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that the aggregate verifier is handed the ancestor's index-assigned height.
// The header carries no height field, so height is assigned once by the block index and passed to
// the verifier beside the header; nothing cryptographic binds it, so the node must keep it correct.
// The tests cover the relay path (a peer-supplied aggregate stored under a named ancestor) and the
// connect path, using two distinct ancestor heights above 1 so that no constant can satisfy them.
// They pin the verifier seam, not the height assignment, which chain construction covers.

#include <node/node_context.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/aggregate_store.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/aggregate_verifier.hpp>

#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <climits>
#include <cstdint>
#include <filesystem>
#include <span>
#include <string>
#include <vector>

namespace {
namespace fs = std::filesystem;

std::vector<uint8_t> FromHex(const std::string& h) {
  std::vector<uint8_t> b(h.size() / 2);
  for (size_t i = 0; i < b.size(); ++i)
    b[i] = (uint8_t)std::stoi(h.substr(2 * i, 2), nullptr, 16);
  return b;
}

uint256 IdFromDisplayHex(const std::string& disp) {
  std::vector<uint8_t> in = FromHex(disp);
  std::reverse(in.begin(), in.end());
  return uint256(std::span<const unsigned char>(in.data(), in.size()));
}

struct HeightCapturingVerifier final : specie::consensus::fold::AggregateVerifier {
  std::vector<uint64_t> heights;
  int32_t Verify(uint32_t,
                 std::span<const uint8_t>,
                 uint64_t h,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>) override {
    heights.push_back(h);
    return 0;
  }
};
}

BOOST_AUTO_TEST_SUITE(aggproof_height_derivation)

BOOST_AUTO_TEST_CASE(relay_verify_receives_the_ancestors_index_height) {
  const fs::path dir = fs::temp_directory_path() / "specie-aggproof-height-derivation";
  fs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  HeightCapturingVerifier cap;
  node.SetAggregateVerifier(&cap);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node.MineTo(LAG + 6));
  BOOST_REQUIRE_EQUAL(node.Height(), LAG + 6);
  BOOST_REQUIRE(node.AggStore());

  const std::vector<int> probe{LAG - 3, LAG + 4};
  BOOST_REQUIRE_MESSAGE(probe[0] != probe[1], "non-vacuity: the two probes must be distinct heights");
  BOOST_REQUIRE_MESSAGE(probe[0] > 1 && probe[1] > 1,
                        "non-vacuity: a probe at height 1 is exactly what this test exists to strengthen");

  for (size_t i = 0; i < probe.size(); ++i) {
    const auto disp = node.BlockHashAtHeightHex(probe[i]);
    BOOST_REQUIRE_MESSAGE(disp.has_value(), "probe height " << probe[i] << " is not on the mined chain");
    const std::vector<uint8_t> agg(64, static_cast<uint8_t>(0x40 + i));
    BOOST_REQUIRE_EQUAL(node.VerifyAndStoreAggregate(IdFromDisplayHex(*disp), agg), 0);
  }

  BOOST_REQUIRE_EQUAL(cap.heights.size(), probe.size());

  for (size_t i = 0; i < probe.size(); ++i) {
    BOOST_CHECK_EQUAL(cap.heights[i], static_cast<uint64_t>(probe[i]));
  }

  BOOST_CHECK_MESSAGE(cap.heights[0] != cap.heights[1],
                      "a derivation returning a constant would make these equal: " << cap.heights[0] << " vs "
                                                                                   << cap.heights[1]);

  node.SetAggregateVerifier(nullptr);
}

BOOST_AUTO_TEST_CASE(connect_path_verify_receives_an_ancestor_height_above_one) {
  const fs::path dir = fs::temp_directory_path() / "specie-aggproof-height-connect";
  fs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  HeightCapturingVerifier cap;
  node.SetAggregateVerifier(&cap);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const int Ah = LAG - 1;
  BOOST_REQUIRE_MESSAGE(Ah > 1, "non-vacuity: an ancestor at height 1 is the blind case this case replaces");

  BOOST_REQUIRE(node.MineTo(Ah + LAG - 1));
  BOOST_REQUIRE_EQUAL(node.Height(), Ah + LAG - 1);
  BOOST_REQUIRE_MESSAGE(cap.heights.empty(),
                        "precondition: no aggregate is held yet, so no verify may have run (saw " << cap.heights.size()
                                                                                                  << ")");

  const auto disp = node.BlockHashAtHeightHex(Ah);
  BOOST_REQUIRE(disp.has_value());
  BOOST_REQUIRE(node.AggStore());
  BOOST_REQUIRE(node.AggStore()->Write(IdFromDisplayHex(*disp), std::vector<uint8_t>(500, 0x5a)));

  BOOST_REQUIRE(node.MineTo(Ah + LAG));
  BOOST_REQUIRE_EQUAL(node.Height(), Ah + LAG);

  BOOST_REQUIRE_EQUAL(cap.heights.size(), 1u);
  BOOST_CHECK_EQUAL(cap.heights[0], static_cast<uint64_t>(Ah));
  BOOST_CHECK_MESSAGE(cap.heights[0] != 1,
                      "a derivation hard-wired to 1 must not pass this case — that is the hole it closes");

  node.SetAggregateVerifier(nullptr);
}

// Pins ClassifyAggCoverage and AggCovered. The arms_retry and mint_failed lambdas restate the consumer
// mapping only; the production consumers are driven in aggproof_retain (mint_* and f4_* cases).
BOOST_AUTO_TEST_CASE(agg_coverage_classification_and_accept_predicate) {
  using NC = specie::node::NodeContext;
  using C = NC::AggCoverage;
  namespace fold = specie::consensus::fold;

  auto V = [](bool exempt, bool present, int32_t rc) {
    NC::AggVerdict v;
    v.exempt = exempt;
    v.present = present;
    v.rc = rc;
    return v;
  };

  BOOST_CHECK(NC::ClassifyAggCoverage(V(true, false, 0)) == C::Exempt);
  BOOST_CHECK(NC::ClassifyAggCoverage(V(true, true, 5)) == C::Exempt);
  BOOST_CHECK(NC::ClassifyAggCoverage(V(false, false, 0)) == C::Pending);
  BOOST_CHECK(NC::ClassifyAggCoverage(V(false, true, 0)) == C::Covered);
  BOOST_CHECK(NC::ClassifyAggCoverage(V(false, true, fold::VERIFIER_UNAVAILABLE)) == C::TransientUnavailable);
  for (int32_t rc : {-2, -100, INT32_MIN})
    BOOST_CHECK_MESSAGE(NC::ClassifyAggCoverage(V(false, true, rc)) == C::TransientUnavailable,
                        "every negative rc is a transient local fault (rc=" << rc << ")");
  BOOST_CHECK(NC::ClassifyAggCoverage(V(false, false, 4)) == C::Pending);
  BOOST_CHECK(NC::ClassifyAggCoverage(V(false, true, INT32_MAX)) == C::Invalid);
  BOOST_CHECK(NC::ClassifyAggCoverage(V(false, true, fold::VK_UNAVAILABLE)) == C::ConfigUnavailable);
  for (int32_t rc : {1, 3, 4, 5})
    BOOST_CHECK_MESSAGE(NC::ClassifyAggCoverage(V(false, true, rc)) == C::Invalid,
                        "a positive rc other than VK_UNAVAILABLE is a provably-bad proof (rc=" << rc << ")");

  BOOST_CHECK(NC::AggCovered(V(true, false, 0)));
  BOOST_CHECK(NC::AggCovered(V(false, true, 0)));
  BOOST_CHECK(!NC::AggCovered(V(false, false, 0)));
  BOOST_CHECK(!NC::AggCovered(V(false, true, fold::VERIFIER_UNAVAILABLE)));
  BOOST_CHECK(!NC::AggCovered(V(false, true, fold::VK_UNAVAILABLE)));
  BOOST_CHECK(!NC::AggCovered(V(false, true, 4)));

  auto arms_retry = [](C c) { return c == C::TransientUnavailable; };
  auto mint_failed = [](C c) { return c == C::Invalid || c == C::ConfigUnavailable; };
  BOOST_CHECK(arms_retry(C::TransientUnavailable));
  for (C c : {C::Exempt, C::Covered, C::Pending, C::Invalid, C::ConfigUnavailable})
    BOOST_CHECK_MESSAGE(!arms_retry(c), "only a transient fault arms the coverage retry");
  BOOST_CHECK(mint_failed(C::Invalid));
  BOOST_CHECK(mint_failed(C::ConfigUnavailable));
  for (C c : {C::Exempt, C::Covered, C::Pending, C::TransientUnavailable})
    BOOST_CHECK_MESSAGE(!mint_failed(c), "mint retires terminally only on a byte-verdict or an un-waitable config gap");
}

BOOST_AUTO_TEST_SUITE_END()
