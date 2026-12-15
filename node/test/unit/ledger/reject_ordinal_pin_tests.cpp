// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that the vendored ledger's Reject and BlockReject ordinals equal the ordinals published in
// conformance/consensus_constants.json.
// This catches a partial re-vendor: each vendored file can match its own recorded pin while the two
// files come from different pins, and the ordinals are where they disagree. The ordinals cross the C
// ABI as the reject sub-code and select the reject strings returned to users, so a shifted ordinal
// mislabels every reject after it.
// The comparison is driven from the conformance list, so a reject added upstream without a table row
// fails on the count. Index must equal ordinal, which catches an insertion rather than an append.
#include <consensus/ledger.hpp>

#include <boost/test/unit_test.hpp>

#include <univalue.h>

#include <fstream>
#include <map>
#include <sstream>
#include <string>

namespace {

UniValue LoadConformance() {
  std::ifstream f("conformance/consensus_constants.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/consensus_constants.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue v;
  BOOST_REQUIRE_MESSAGE(v.read(ss.str()), "conformance/consensus_constants.json is not valid JSON");
  return v;
}

const std::map<std::string, int>& RejectOrdinals() {
  using R = specie_core::Reject;
  static const std::map<std::string, int> m{
      {"None", (int)R::None},
      {"MalformedNoInputs", (int)R::MalformedNoInputs},
      {"MalformedNoOutputs", (int)R::MalformedNoOutputs},
      {"MalformedDuplicateInput", (int)R::MalformedDuplicateInput},
      {"BelowFloor", (int)R::BelowFloor},
      {"UnknownInput", (int)R::UnknownInput},
      {"ChainedSpendNotAllowed", (int)R::ChainedSpendNotAllowed},
      {"DoubleSpendInBatch", (int)R::DoubleSpendInBatch},
      {"DuplicateNewCommitment", (int)R::DuplicateNewCommitment},
      {"BadConservation", (int)R::BadConservation},
      {"AmountOverflow", (int)R::AmountOverflow},
      {"TooManyInputs", (int)R::TooManyInputs},
      {"TooManyOutputs", (int)R::TooManyOutputs},
      {"FeeBelowMinimum", (int)R::FeeBelowMinimum},
      {"FeeCeilingExceeded", (int)R::FeeCeilingExceeded},
      {"BadSignature", (int)R::BadSignature},
      {"CommitmentIsEmpty", (int)R::CommitmentIsEmpty},
      {"BridgeLockInvalidOutputs", (int)R::BridgeLockInvalidOutputs},
      {"BridgeLockAmountOutOfRange", (int)R::BridgeLockAmountOutOfRange},
      {"BridgeLockChainIdMismatch", (int)R::BridgeLockChainIdMismatch},
      {"BridgeLockReserveMismatch", (int)R::BridgeLockReserveMismatch},
      {"BridgeLockFieldsInV1", (int)R::BridgeLockFieldsInV1},
      {"BridgeLockMalformedCommitment", (int)R::BridgeLockMalformedCommitment},
      {"UnsupportedTxVersion", (int)R::UnsupportedTxVersion},
      {"ExpiredTx", (int)R::ExpiredTx},
      {"BridgeRegisterInvalidOutputs", (int)R::BridgeRegisterInvalidOutputs},
      {"BridgeLockUnregisteredChain", (int)R::BridgeLockUnregisteredChain},
      // spec: def:placement
      {"IndexOutOfRange", (int)R::IndexOutOfRange},
      {"InputSlotMismatch", (int)R::InputSlotMismatch},
      {"InputSlotConsumed", (int)R::InputSlotConsumed},
      {"OutputSlotOccupied", (int)R::OutputSlotOccupied},
  };
  return m;
}

const std::map<std::string, int>& BlockRejectOrdinals() {
  using B = specie_core::BlockReject;
  static const std::map<std::string, int> m{
      {"None", (int)B::None},
      {"CoinbaseWrongEmission", (int)B::CoinbaseWrongEmission},
      {"CoinbaseBelowFloor", (int)B::CoinbaseBelowFloor},
      {"CoinbaseDuplicateCommitment", (int)B::CoinbaseDuplicateCommitment},
      {"InputReusedInBlock", (int)B::InputReusedInBlock},
      {"TxInvalid", (int)B::TxInvalid},
      {"CoinbaseBadSalt", (int)B::CoinbaseBadSalt},
      {"BaseFeeWrong", (int)B::BaseFeeWrong},
      // spec: rule:releaseheight
      {"ReleaseBeforeAggLag", (int)B::ReleaseBeforeAggLag},
      // spec: rule:releaseheight
      {"ReleaseAtRampHeight", (int)B::ReleaseAtRampHeight},
      {"MaturedCountMismatch", (int)B::MaturedCountMismatch},
      {"ExecRootMismatch", (int)B::ExecRootMismatch},
      {"BodyMalformed", (int)B::BodyMalformed},
      {"BridgeTxNotLast", (int)B::BridgeTxNotLast},
  };
  return m;
}

void CheckTaxonomy(const UniValue& arr, const std::map<std::string, int>& table, const char* what) {
  BOOST_REQUIRE_MESSAGE(arr.isArray(), std::string(what) + " must be an array");
  BOOST_CHECK_MESSAGE(
      arr.size() == table.size(),
      std::string(what) + ": conformance publishes " + std::to_string(arr.size()) +
          " reasons but the "
          "vendored enum table names " +
          std::to_string(table.size()) +
          " — a reject was added upstream (adopt "
          "the matching ledger.hpp and add its row) or removed (ordinals are APPEND-ONLY; it must keep its slot)");
  for (size_t i = 0; i < arr.size(); ++i) {
    const std::string name = arr[i]["name"].get_str();
    const int ordinal = arr[i]["ordinal"].getInt<int>();
    const auto it = table.find(name);
    BOOST_REQUIRE_MESSAGE(it != table.end(),
                          std::string(what) + ": conformance names '" + name +
                              "' but the vendored enum has no such "
                              "enumerator — consensus_constants.json and ledger.hpp came from DIFFERENT pins");
    BOOST_CHECK_MESSAGE(it->second == ordinal,
                        std::string(what) + ": '" + name + "' is ordinal " + std::to_string(ordinal) +
                            " in conformance "
                            "but " +
                            std::to_string(it->second) + " in the vendored enum");
    BOOST_CHECK_MESSAGE(static_cast<size_t>(ordinal) == i,
                        std::string(what) + ": '" + name + "' is at index " + std::to_string(i) +
                            " but claims ordinal " + std::to_string(ordinal) +
                            " — the list is not in ordinal order, so something was INSERTED");
  }
}

}

BOOST_AUTO_TEST_SUITE(reject_ordinal_pin)

BOOST_AUTO_TEST_CASE(tx_reject_ordinals_match_conformance) {
  const UniValue c = LoadConformance();
  CheckTaxonomy(c["reject_reasons"], RejectOrdinals(), "reject_reasons");
}

BOOST_AUTO_TEST_CASE(block_reject_ordinals_match_conformance) {
  const UniValue c = LoadConformance();
  CheckTaxonomy(c["block_rejects"], BlockRejectOrdinals(), "block_rejects");
}

BOOST_AUTO_TEST_CASE(reject_taxonomy_is_not_the_normative_list) {
  const UniValue c = LoadConformance();
  BOOST_REQUIRE(c["reject_taxonomy"].isArray());
  BOOST_CHECK_MESSAGE(c["reject_taxonomy"].size() != c["reject_reasons"].size(),
                      "reject_taxonomy is the structural-engine subset, NOT the consensus reject registry — if the two "
                      "ever have the same length, check that this file is still reading the right one");
}

BOOST_AUTO_TEST_SUITE_END()
