// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Runs the cross-language fee-model KATs (conformance/fee_model_kats.json). Drives BaseFeeNext
// over the base_fee_next vectors (EIP-1559-style ratchet steered by the larger of byte and
// signature-load occupancy) and specie_sec_fee over the security-fee vectors. The same vectors
// are consumed by the Rust conformance suite, so the engines cannot drift apart. A
// differential sweep also compares the native BaseFeeNext with the vendored base_fee_next at
// the canonical targets across boundary inputs.

#include <consensus/base_fee.h>
#include <ledger/ledger_abi.h>

#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <fstream>
#include <sstream>
#include <string>

using specie::consensus::BaseFeeNext;

namespace {
uint64_t U64(const UniValue& v) {
  return std::stoull(v.get_str());
}

UniValue LoadFeeKats() {
  std::ifstream f("conformance/fee_model_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "open conformance/fee_model_kats.json (run from repo root)");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue root;
  BOOST_REQUIRE_MESSAGE(root.read(ss.str()), "parse fee_model_kats.json");
  return root;
}
}

BOOST_AUTO_TEST_SUITE(fee_model_kat)

BOOST_AUTO_TEST_CASE(base_fee_next_vectors) {
  const UniValue root = LoadFeeKats();
  const UniValue& v = root["base_fee_next"];
  BOOST_REQUIRE_GE(v.size(), 1u);
  for (size_t i = 0; i < v.size(); ++i) {
    const UniValue& k = v[i];
    const std::string name = k["name"].get_str();
    const uint64_t got = BaseFeeNext(U64(k["b"]), U64(k["payload_len"]), U64(k["load"]));
    BOOST_CHECK_MESSAGE(got == U64(k["next"]),
                        name + ": base_fee_next == " + k["next"].get_str() + " (got " + std::to_string(got) + ")");
  }
}

BOOST_AUTO_TEST_CASE(sec_fee_vectors) {
  const UniValue root = LoadFeeKats();
  const UniValue& v = root["sec_fee"];
  BOOST_REQUIRE_GE(v.size(), 1u);
  for (size_t i = 0; i < v.size(); ++i) {
    const UniValue& k = v[i];
    const std::string name = k["name"].get_str();
    const uint64_t got = specie_sec_fee(U64(k["height"]), U64(k["sum_in"]));
    BOOST_CHECK_MESSAGE(got == U64(k["sec"]),
                        name + ": sec_fee == " + k["sec"].get_str() + " (got " + std::to_string(got) + ")");
  }
}

BOOST_AUTO_TEST_CASE(base_fee_native_matches_the_vendored_oracle) {
  const uint64_t TB = static_cast<uint64_t>(specie::consensus::TARGET_PAYLOAD_BYTES);
  const uint64_t TL = specie::consensus::TARGET_LOAD;
  const uint64_t FF = static_cast<uint64_t>(specie::consensus::F_FEE_UNITS);
  const uint64_t MX = UINT64_MAX;

  const uint64_t bs[] = {0, 1, FF, FF + 1, 1000, 1'000'000, 1ull << 40, MX / 2, MX - 1000, MX};
  const uint64_t pls[] = {0, 1, TB / 2, TB - 1, TB, TB + 1, 2 * TB, 1ull << 40};
  const uint64_t lds[] =
      {0, 1, TL - 1, TL, TL + 1, 2 * TL, static_cast<uint64_t>(specie::consensus::TOP_SIG_CLASS), 1ull << 40};

  for (uint64_t b : bs)
    for (uint64_t pl : pls)
      for (uint64_t ld : lds) {
        const uint64_t native = BaseFeeNext(b, pl, ld);
        const uint64_t oracle = specie_base_fee_next(b, pl, ld);
        BOOST_CHECK_MESSAGE(native == oracle,
                            "native BaseFeeNext drifted from vendored base_fee_next at b="
                                << b << " payload_len=" << pl << " load=" << ld << " (native " << native
                                << " vs oracle " << oracle << ")");
      }
}

BOOST_AUTO_TEST_SUITE_END()
