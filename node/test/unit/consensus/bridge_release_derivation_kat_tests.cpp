// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Replays conformance/bridge_mint_kats.json, which despite its name pins bridge-in release
// derivation rather than the bridge-out mint commitment. Checks that CheckRelease at epoch 0
// accepts the minimum gross whose net equals FLOOR, and the release derivation chain
// (nullifier, salt, released coin) independent of the bridge coin vectors.
// The vector's net_amount and min_release_amount predate the ad-valorem release fee
// (max(F_FEE, gross * 8 / 1e4) at epoch 0) and are not compared against production fees;
// fee expectations here are pinned literals.
#include <consensus/bridge_release_gate.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/poseidon2_w24.hpp>
#include <ledger/word_codec.h>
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

uint32_t AsU32(const UniValue& v) {
  if (v.isNum())
    return v.getInt<uint32_t>();
  return static_cast<uint32_t>(std::strtoul(v.get_str().c_str(), nullptr, 16));
}

}

BOOST_AUTO_TEST_SUITE(bridge_release_derivation_kat)

BOOST_AUTO_TEST_CASE(epoch0_minimum_gross_release_nets_exactly_floor) {
  const UniValue j = LoadKat();
  const uint64_t f_fee = j["f_fee"].getInt<uint64_t>();
  const uint64_t floor = j["floor"].getInt<uint64_t>();

  BOOST_CHECK_EQUAL(f_fee, static_cast<uint64_t>(specie::consensus::F_FEE_UNITS));
  BOOST_CHECK_EQUAL(floor, static_cast<uint64_t>(specie::consensus::FLOOR_UNITS));

  // Epoch 0: fee = floor(21016 * 8 / 1e4) = 16, net = 21000 = FLOOR.
  BlockRelease at_min;
  at_min.gross = 21016;
  ReleaseEffect eff;
  BOOST_CHECK_MESSAGE(CheckRelease(at_min, 100, eff) == ReleaseGateError::Ok,
                      "gross=21016 at epoch 0 (net=FLOOR) must be accepted");
  BOOST_CHECK_EQUAL(eff.gross, 21016u);
  BOOST_CHECK_EQUAL(eff.fee, 16u);
  BOOST_CHECK_EQUAL(eff.net, 21000u);

  BlockRelease below;
  below.gross = 21015;
  BOOST_CHECK_MESSAGE(CheckRelease(below, 100, eff) == ReleaseGateError::BelowFee,
                      "one unit under epoch-0 minimum gross must be BelowFee");
}

BOOST_AUTO_TEST_CASE(sample_release_derivation_chain_matches) {
  const UniValue j = LoadKat();
  const UniValue& s = j["sample_release"];

  const Word chain_id = WordFromKatHex(s["chain_id"].get_str());
  const Word dest = WordFromKatHex(s["dest_owner"].get_str());
  const Word burn_id = WordFromKatHex(s["burn_id"].get_str());
  const uint64_t amount = s["amount"].getInt<uint64_t>();
  const uint64_t kat_net = s["net_amount"].getInt<uint64_t>();

  uint32_t c[12], b[12], nf_limbs[12];
  specie::ledger::WordFromBytes(chain_id.data(), c);
  specie::ledger::WordFromBytes(burn_id.data(), b);
  specie_core::hash_two_n12(c, b, nf_limbs);
  Word nf{};
  specie::ledger::WordToBytes(nf_limbs, nf.data());
  BOOST_CHECK_MESSAGE(KatHexFromWord(nf) == s["nf"].get_str(),
                      "nf = h2(chain_id, burn_id) — a derivation that folded amount or dest would let one burn pay out "
                      "twice at different values");

  uint32_t salt_limbs[12];
  specie_core::bridge_derived_salt_12(nf_limbs, salt_limbs);
  Word salt{};
  specie::ledger::WordToBytes(salt_limbs, salt.data());
  BOOST_CHECK_EQUAL(KatHexFromWord(salt), s["derived_salt"].get_str());

  BOOST_CHECK_MESSAGE(KatHexFromWord(DeriveReleasedCoin(kat_net, dest, nf)) == s["released_coin"].get_str(),
                      "released_coin(net_amount, dest, nf) must match the vector; this checks the coin derivation "
                      "only, the vector's net_amount uses the pre-ad-valorem fee");

  BlockRelease r;
  r.chain_id = chain_id;
  r.gross = amount;
  r.dest = dest;
  r.nf = nf;
  ReleaseEffect eff;
  // Epoch 0: fee = floor(25000 * 8 / 1e4) = 20, net = 24980.
  BOOST_REQUIRE_EQUAL(amount, 25000u);
  BOOST_REQUIRE(CheckRelease(r, 100, eff) == ReleaseGateError::Ok);
  BOOST_CHECK_EQUAL(eff.gross, 25000u);
  BOOST_CHECK_EQUAL(eff.fee, 20u);
  BOOST_CHECK_EQUAL(eff.net, 24980u);
  BOOST_CHECK(eff.coin == DeriveReleasedCoin(24980u, dest, nf));
}

BOOST_AUTO_TEST_SUITE_END()
