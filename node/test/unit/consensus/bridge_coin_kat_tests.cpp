// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests released-coin materialisation for bridge releases against conformance/bridge_mint_kats.json,
// and the net/gross fee split of CheckRelease against pinned epoch-0 values.
// Each materialization sample records production release_fee at AGG_LAG+1; the coin is hashed over net.
// The released coin is the SMT key a release inserts, an ordinary commitment over a derived salt.
// The coin is minted from the net amount while the reserve is debited the gross amount; swapping
// them would issue the release fee from nothing, so the two are tested together.
// The tests also cover the dust floor boundaries and rejection of a gross that overflows A_MAX.
#include <consensus/bridge_release_gate.hpp>
#include <consensus/ledger.hpp>
#include <tx/transaction.hpp>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>

using specie::consensus::CheckRelease;
using specie::consensus::DeriveReleasedCoin;
using specie::consensus::ReleaseEffect;
using specie::consensus::ReleaseGateError;
using specie::tx::BlockRelease;
using specie::tx::Word;

namespace {

Word WordFromKatHex(const std::string& s) {
  BOOST_REQUIRE_EQUAL(s.size(), 96u);
  uint32_t limbs[12];
  for (int i = 0; i < 12; ++i)
    limbs[i] = static_cast<uint32_t>(std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16));
  Word w{};
  specie::ledger::WordToBytes(limbs, w.data());
  return w;
}

std::string KatHexFromWord(const Word& w) {
  uint32_t limbs[12];
  specie::ledger::WordFromBytes(w.data(), limbs);
  char buf[9];
  std::string s;
  for (uint32_t l : limbs) {
    std::snprintf(buf, sizeof buf, "%08x", l);
    s += buf;
  }
  return s;
}

UniValue LoadKat() {
  std::ifstream f("conformance/bridge_mint_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/bridge_mint_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse bridge_mint_kats.json");
  return j;
}

}

BOOST_AUTO_TEST_SUITE(bridge_coin_kat)

BOOST_AUTO_TEST_CASE(released_coin_matches_conformance_derivation) {
  const UniValue j = LoadKat();

  BOOST_REQUIRE_EQUAL(j["f_fee"].getInt<uint64_t>(), static_cast<uint64_t>(specie::consensus::F_FEE_UNITS));

  const UniValue& samples = j["materialization_samples"];
  BOOST_REQUIRE(samples.isArray() && samples.size() > 0);

  for (size_t i = 0; i < samples.size(); ++i) {
    const UniValue& s = samples[i];
    const uint64_t gross = s["a"].getInt<uint64_t>();
    const uint64_t json_fee = s["release_fee"].getInt<uint64_t>();
    const uint64_t net = s["net"].getInt<uint64_t>();
    BOOST_CHECK_EQUAL(json_fee, specie_core::release_fee(specie_core::AGG_LAG + 1, gross));
    BOOST_CHECK_EQUAL(net, gross - json_fee);

    const Word dest = WordFromKatHex(s["dest_owner"].get_str());
    const Word nf = WordFromKatHex(s["nf"].get_str());

    BOOST_CHECK_MESSAGE(KatHexFromWord(DeriveReleasedCoin(net, dest, nf)) == s["released_coin"].get_str(),
                        "sample " << i << ": released_coin must match the conformance derivation exactly");
  }
}

BOOST_AUTO_TEST_CASE(a_coin_minted_from_gross_would_not_match) {
  const UniValue j = LoadKat();
  const UniValue& s = j["materialization_samples"][0];
  const Word dest = WordFromKatHex(s["dest_owner"].get_str());
  const Word nf = WordFromKatHex(s["nf"].get_str());

  BOOST_CHECK_MESSAGE(
      KatHexFromWord(DeriveReleasedCoin(s["a"].getInt<uint64_t>(), dest, nf)) != s["released_coin"].get_str(),
      "net and gross must produce DIFFERENT coins — if they collided, the fee split would be unobservable "
      "in the coin and the vector above would pass under an implementation that mints the wrong amount");
}

BOOST_AUTO_TEST_CASE(gate_materialises_the_same_coin_the_derivation_does) {
  BlockRelease r;
  r.gross = 100000;
  r.dest = WordFromKatHex(LoadKat()["materialization_samples"][0]["dest_owner"].get_str());
  r.nf = WordFromKatHex(LoadKat()["materialization_samples"][0]["nf"].get_str());

  ReleaseEffect eff;
  constexpr uint64_t kHeight = 100;
  BOOST_REQUIRE(CheckRelease(r, kHeight, eff) == ReleaseGateError::Ok);
  BOOST_CHECK_EQUAL(eff.fee, 80u);
  BOOST_CHECK_EQUAL(eff.net, 99920u);
  BOOST_CHECK_EQUAL(eff.gross, 100000u);
  BOOST_CHECK(eff.coin == DeriveReleasedCoin(eff.net, r.dest, r.nf));
  BOOST_CHECK_MESSAGE(eff.coin != DeriveReleasedCoin(eff.gross, r.dest, r.nf),
                      "the gate must mint from net, not from the gross it was given");
}

BOOST_AUTO_TEST_CASE(net_exactly_at_floor_is_accepted) {
  BlockRelease r;
  r.gross = 21016;
  ReleaseEffect eff;
  BOOST_CHECK(CheckRelease(r, 100, eff) == ReleaseGateError::Ok);
  BOOST_CHECK_EQUAL(eff.fee, 16u);
  BOOST_CHECK_EQUAL(eff.net, static_cast<uint64_t>(specie::consensus::FLOOR_UNITS));
  BOOST_CHECK_EQUAL(eff.gross, 21016u);
}

BOOST_AUTO_TEST_CASE(net_one_below_floor_is_belowfee) {
  BlockRelease r;
  r.gross = 21015;
  ReleaseEffect eff;
  BOOST_CHECK_MESSAGE(CheckRelease(r, 100, eff) == ReleaseGateError::BelowFee,
                      "one unit below the floor must reject — the boundary, not a token value, is where an off-by-one "
                      "lives");
}

BOOST_AUTO_TEST_CASE(zero_net_is_belowfee_not_a_free_pass) {
  BlockRelease r;
  r.gross = 0;
  ReleaseEffect eff;
  BOOST_CHECK(CheckRelease(r, 100, eff) == ReleaseGateError::BelowFee);
}

BOOST_AUTO_TEST_CASE(gross_overflowing_a_max_is_rejected) {
  BlockRelease r;
  r.gross = static_cast<uint64_t>(specie::tx::A_MAX) + 1;
  ReleaseEffect eff;
  BOOST_CHECK_MESSAGE(CheckRelease(r, 100, eff) == ReleaseGateError::AmountRange,
                      "gross > A_MAX must be rejected with AmountRange");
}

BOOST_AUTO_TEST_SUITE_END()
