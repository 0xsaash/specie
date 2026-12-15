// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the Specie CLI argument-conversion supplement.
// The vendored RPC conversion table has no entries for the Specie-only RPCs, so their numeric,
// boolean and array command-line arguments would be sent as JSON strings and the handler would
// throw a type error (for example `specie-cli generatetoowner <owner> 5`).
// These tests check that the supplement types those arguments on both the positional and named
// paths, and leaves vendored-table arguments and non-JSON values untouched.
#include <cli/specie_client_convert.h>

#include <boost/test/unit_test.hpp>

#include <string>
#include <vector>

using namespace specie::cli;

BOOST_AUTO_TEST_SUITE(specie_client_convert)

BOOST_AUTO_TEST_CASE(generatetoowner_nblocks_is_typed_as_a_number) {
  const auto p = SpecieRPCConvertValues("generatetoowner", {"ab12", "5"});
  BOOST_REQUIRE_EQUAL(p.size(), 2u);
  BOOST_CHECK_MESSAGE(p[0].isStr(), "owner stays a string");
  BOOST_CHECK_MESSAGE(p[1].isNum(), "nblocks '5' must be a JSON number, not a string");
  BOOST_CHECK_EQUAL(p[1].getInt<int>(), 5);
}

BOOST_AUTO_TEST_CASE(submitanchor_array_and_numeric_args_are_typed) {
  const auto p = SpecieRPCConvertValues("submitanchor", {"hdr", "tx", "[\"ab\",\"cd\"]", "3", "6"});
  BOOST_REQUIRE_EQUAL(p.size(), 5u);
  BOOST_CHECK_MESSAGE(p[0].isStr() && p[1].isStr(), "btc_header, anchor_tx stay strings");
  BOOST_CHECK_MESSAGE(p[2].isArray() && p[2].size() == 2, "merkle_branch must be a JSON array");
  BOOST_CHECK_MESSAGE(p[3].isNum() && p[3].getInt<int>() == 3, "merkle_position must be NUM");
  BOOST_CHECK_MESSAGE(p[4].isNum() && p[4].getInt<int>() == 6, "min_confirmations must be NUM");
}

BOOST_AUTO_TEST_CASE(verbose_bool_and_headers_array_are_typed) {
  const auto e = SpecieRPCConvertValues("getmempoolentry", {"deadbeef", "true"});
  BOOST_REQUIRE_EQUAL(e.size(), 2u);
  BOOST_CHECK_MESSAGE(e[0].isStr(), "txid stays a string");
  BOOST_CHECK_MESSAGE(e[1].isBool() && e[1].get_bool(), "verbose 'true' must be a JSON bool");

  const auto h = SpecieRPCConvertValues("submitbtcheaders", {"[\"00\",\"11\"]"});
  BOOST_REQUIRE_EQUAL(h.size(), 1u);
  BOOST_CHECK_MESSAGE(h[0].isArray() && h[0].size() == 2, "submitbtcheaders headers must be a JSON array");
}

BOOST_AUTO_TEST_CASE(gethistoryproof_height_is_typed_as_a_number_both_paths) {
  const auto p = SpecieRPCConvertValues("gethistoryproof", {"5"});
  BOOST_REQUIRE_EQUAL(p.size(), 1u);
  BOOST_CHECK_MESSAGE(p[0].isNum() && p[0].getInt<int>() == 5, "positional height '5' must be a JSON number");
  const auto n = SpecieRPCConvertNamedValues("gethistoryproof", {"height=5"});
  BOOST_REQUIRE(n.isObject());
  BOOST_CHECK_MESSAGE(n["height"].isNum() && n["height"].getInt<int>() == 5, "named height must be NUM");
}

BOOST_AUTO_TEST_CASE(verifyrelease_gross_is_typed_as_a_number_both_paths) {
  const auto p = SpecieRPCConvertValues("verifyrelease", {"ab12", "40000", "dd", "49", "beef", "0bad", "cafe"});
  BOOST_REQUIRE_EQUAL(p.size(), 7u);
  BOOST_CHECK_MESSAGE(p[0].isStr(), "chain_id stays a string");
  BOOST_CHECK_MESSAGE(p[1].isNum() && p[1].getInt<int64_t>() == 40000,
                      "positional gross '40000' must be a JSON number");
  BOOST_CHECK_MESSAGE(p[2].isStr() && p[3].isStr() && p[4].isStr() && p[5].isStr() && p[6].isStr(),
                      "dest, nf, proof, vk and param_words all stay hex strings");
  const auto n = SpecieRPCConvertNamedValues("verifyrelease", {"chain_id=ab12", "gross=40000", "dest=dd"});
  BOOST_REQUIRE(n.isObject());
  BOOST_CHECK_MESSAGE(n["gross"].isNum() && n["gross"].getInt<int64_t>() == 40000, "named gross must be NUM");
  BOOST_CHECK_MESSAGE(n["chain_id"].isStr() && n["dest"].isStr(), "the hex args stay strings in the named form");
}

BOOST_AUTO_TEST_CASE(stage_and_submit_release_amounts_are_typed_as_numbers) {
  for (const char* m : {"stagerelease", "submitreleaseblock"}) {
    const auto p = SpecieRPCConvertValues(m, {"aa", "ab12", "40000", "dd", "49", "beef", "0bad", "cafe", "3"});
    BOOST_REQUIRE_EQUAL(p.size(), 9u);
    BOOST_CHECK_MESSAGE(p[0].isStr() && p[1].isStr(), "owner and chain_id stay strings");
    BOOST_CHECK_MESSAGE(p[2].isNum() && p[2].getInt<int64_t>() == 40000, "gross must be a JSON number");
    BOOST_CHECK_MESSAGE(p[8].isNum() && p[8].getInt<int64_t>() == 3, "index must be a JSON number");
  }
  const auto x =
      SpecieRPCConvertValues("submitreleaseblock",
                             {"aa", "ab12", "1", "dd", "49", "beef", "0bad", "cafe", "0", R"([{"gross":5}])"});
  BOOST_CHECK_MESSAGE(x[9].isArray(), "extra must parse as a JSON array");
}

BOOST_AUTO_TEST_CASE(non_gap_methods_and_non_json_args_are_untouched) {
  const auto b = SpecieRPCConvertValues("getblockheader", {"deadbeef"});
  BOOST_REQUIRE_EQUAL(b.size(), 1u);
  BOOST_CHECK_MESSAGE(b[0].isStr(), "a non-gap method's args are converted exactly as the vendored table says");

  const auto n = SpecieRPCConvertValues("generatetoowner", {"ab12", "notanumber"});
  BOOST_REQUIRE_EQUAL(n.size(), 2u);
  BOOST_CHECK_MESSAGE(n[1].isStr(), "a non-JSON nblocks stays a string");
}

BOOST_AUTO_TEST_CASE(named_path_types_the_specie_gap_keys) {
  const auto p = SpecieRPCConvertNamedValues("generatetoowner", {"owner=ab12", "nblocks=5"});
  BOOST_REQUIRE(p.isObject());
  BOOST_CHECK_MESSAGE(p["nblocks"].isNum() && p["nblocks"].getInt<int>() == 5, "named nblocks must be NUM");
}

BOOST_AUTO_TEST_CASE(named_path_types_positional_gap_args_in_the_args_array) {
  const auto p = SpecieRPCConvertNamedValues("generatetoowner", {"ab12", "5"});
  BOOST_REQUIRE(p.isObject());
  const UniValue& args = p.find_value("args");
  BOOST_REQUIRE_MESSAGE(args.isArray() && args.size() == 2, "positional args land in the args array");
  BOOST_CHECK_MESSAGE(args[0].isStr(), "owner (pos 0) stays a string");
  BOOST_CHECK_MESSAGE(args[1].isNum() && args[1].getInt<int>() == 5,
                      "nblocks (pos 1) must be a JSON number, not \"5\"");

  const auto q = SpecieRPCConvertNamedValues("generatetoowner", {"ab12", "notanumber"});
  BOOST_REQUIRE(q.isObject());
  BOOST_CHECK_MESSAGE(q.find_value("args")[1].isStr(), "a non-JSON positional nblocks stays a string");
}

BOOST_AUTO_TEST_CASE(generateblock_txids_is_typed_as_an_array_both_paths) {
  const auto pos = SpecieRPCConvertValues("generateblock", {"ab12", "[\"ab\"]"});
  BOOST_REQUIRE_EQUAL(pos.size(), 2u);
  BOOST_CHECK_MESSAGE(pos[0].isStr(), "owner stays a string");
  BOOST_CHECK_MESSAGE(pos[1].isArray() && pos[1].size() == 1, "positional txids must be a JSON array");

  const auto named = SpecieRPCConvertNamedValues("generateblock", {"owner=ab12", "txids=[]"});
  BOOST_REQUIRE(named.isObject());
  BOOST_CHECK_MESSAGE(named["txids"].isArray() && named["txids"].empty(),
                      "named txids must be a JSON array, not a string");
}

BOOST_AUTO_TEST_SUITE_END()
