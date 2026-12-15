// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks the block occupancy formulas against conformance/occupancy_kats.json.
// The single consensus occupancy source is ledger_abi.h:
//   payload_vbytes = BODY_FRAMING + COINBASE_OUTPUT_VBYTES*coinbase_outputs
//                    + sum specie_tx_vsize(ver,in,out) + RELEASE_VBYTES*releases (matured not priced)
//   load = specie_block_load(coinbase_outputs, sum in, sum out, #v2, #v3, releases)
// Every pinned payload_vbytes and load must be reproduced. A divergence would fork the base-fee
// update, since nodes would compute different base fees. The vectors span coinbase-only and
// multi-output coinbase, v1/v2/v3 transactions, 1..32 inputs/outputs, releases, and matured inserts,
// so each formula term is exercised.

#include <ledger/ledger_abi.h>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {
struct TxShape {
  uint8_t ver;
  uint32_t nin;
  uint32_t nout;
};
std::vector<TxShape> ParseTxs(const std::string& s) {
  std::vector<TxShape> out;
  std::stringstream ss(s);
  std::string tok;
  while (std::getline(ss, tok, ',')) {
    if (tok.empty())
      continue;
    int ver = 0, nin = 0, nout = 0;
    BOOST_REQUIRE_MESSAGE(std::sscanf(tok.c_str(), "%d:%d:%d", &ver, &nin, &nout) == 3,
                          "malformed tx shape '" << tok << "'");
    out.push_back({(uint8_t)ver, (uint32_t)nin, (uint32_t)nout});
  }
  return out;
}
uint64_t AsU64(const UniValue& v) {
  return (uint64_t)std::stoull(v.get_str());
}
}

BOOST_AUTO_TEST_SUITE(occupancy_kat)

BOOST_AUTO_TEST_CASE(payload_vbytes_and_load_match_conformance) {
  std::ifstream f("conformance/occupancy_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/occupancy_kats.json (run from repo root)");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse occupancy_kats.json");

  const UniValue& vecs = j["vectors"];
  BOOST_REQUIRE_MESSAGE(vecs.isArray() && vecs.size() > 0, "no vectors");

  for (size_t i = 0; i < vecs.size(); ++i) {
    const UniValue& v = vecs[i];
    const std::string name = v["name"].get_str();
    const uint64_t cb_outputs = AsU64(v["coinbase_outputs"]);
    const uint64_t releases = AsU64(v["releases"]);
    const auto txs = ParseTxs(v["txs"].get_str());

    uint64_t sum_vsize = 0, tin = 0, tout = 0, nv2 = 0, nv3 = 0;
    for (const auto& t : txs) {
      sum_vsize += specie_tx_vsize(t.ver, t.nin, t.nout);
      tin += t.nin;
      tout += t.nout;
      if (t.ver == 2)
        ++nv2;
      else if (t.ver == 3)
        ++nv3;
    }
    const uint64_t payload = specie_payload_vbytes(cb_outputs, sum_vsize, releases);
    const uint64_t load = specie_block_load(cb_outputs, tin, tout, nv2, nv3, releases);

    BOOST_CHECK_MESSAGE(payload == AsU64(v["payload_vbytes"]),
                        "[" << name << "] payload_vbytes: node " << payload << " != KAT "
                            << v["payload_vbytes"].get_str());
    BOOST_CHECK_MESSAGE(load == AsU64(v["load"]),
                        "[" << name << "] load: node " << load << " != KAT " << v["load"].get_str());
  }
}

BOOST_AUTO_TEST_SUITE_END()
