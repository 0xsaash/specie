// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests how block connection classifies the result code of the ledger value-gate check.
// The gate returns 0 to accept, a positive value for a consensus rejection, and a negative value for
// a local or ABI fault (for example the membership oracle erroring). Zero must continue, a positive
// must map to VALUE_FAIL, and a negative must map to COINSTATE_ERR, never VALUE_FAIL. Otherwise a
// local coin-state read failure would condemn a possibly valid block and ban the peer that sent it.
#include <chainstate/block_commit.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <limits>
#include <optional>

using specie::chainstate::ClassifyValueGateResult;
using specie::chainstate::CommitResult;

BOOST_AUTO_TEST_SUITE(value_gate_classify)

BOOST_AUTO_TEST_CASE(zero_passes_the_gate) {
  BOOST_CHECK_MESSAGE(!ClassifyValueGateResult(0).has_value(), "rc 0 = accept -> continue (no early return)");
}

BOOST_AUTO_TEST_CASE(positive_is_a_consensus_rejection) {
  BOOST_CHECK(ClassifyValueGateResult(1) == std::optional{CommitResult::VALUE_FAIL});
  BOOST_CHECK(ClassifyValueGateResult(17) == std::optional{CommitResult::VALUE_FAIL});
  BOOST_CHECK(ClassifyValueGateResult(255) == std::optional{CommitResult::VALUE_FAIL});
}

BOOST_AUTO_TEST_CASE(negative_is_a_local_fault_not_a_condemnation) {
  BOOST_CHECK(ClassifyValueGateResult(-2) == std::optional{CommitResult::COINSTATE_ERR});
  BOOST_CHECK(ClassifyValueGateResult(-1) == std::optional{CommitResult::COINSTATE_ERR});
  BOOST_CHECK_MESSAGE(ClassifyValueGateResult(-2) != std::optional{CommitResult::VALUE_FAIL},
                      "a lookup-error (-2) must not condemn the block as a consensus failure");
}

BOOST_AUTO_TEST_CASE(extremes_keep_their_sign_class) {
  BOOST_CHECK(ClassifyValueGateResult(std::numeric_limits<int32_t>::max()) == std::optional{CommitResult::VALUE_FAIL});
  BOOST_CHECK(ClassifyValueGateResult(std::numeric_limits<int32_t>::min()) ==
              std::optional{CommitResult::COINSTATE_ERR});
}

BOOST_AUTO_TEST_SUITE_END()
