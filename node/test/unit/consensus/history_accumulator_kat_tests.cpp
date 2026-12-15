// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Reproduces conformance/history_accumulator_kats.json through the vendored history
// accumulator. The accumulator is a Poseidon2 width-24 Merkle Mountain Range over block-header
// identifiers. Pinned here: leaf hashing over id groups, frontier append with all 24 slots and
// the root at each step, receipts with derived position (covering peak, path verification,
// forgery rejection for older heights), and the capacity boundary at 2^24-2 leaves.
// Expectations come from the KAT file. The header-to-id binding is the node's GetHash and is
// not exercised here.

#include <consensus/history_w24.hpp>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using specie_core::W12;
using specie_core::HistFrontier;

namespace {

UniValue LoadKats() {
  std::ifstream f("conformance/history_accumulator_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "open conformance/history_accumulator_kats.json (run from repo root)");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "parse history_accumulator_kats.json");
  return j;
}

uint64_t U64(const UniValue& v) {
  return std::stoull(v.getValStr());
}

W12 WordFromHex(const std::string& s) {
  BOOST_REQUIRE_EQUAL(s.size(), 96u);
  W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = static_cast<uint32_t>(std::strtoul(s.substr(8 * i, 8).c_str(), nullptr, 16));
  return w;
}
std::array<uint8_t, 32> IdFromHex(const std::string& s) {
  BOOST_REQUIRE_EQUAL(s.size(), 64u);
  std::array<uint8_t, 32> out{};
  for (int i = 0; i < 32; ++i)
    out[i] = static_cast<uint8_t>(std::strtoul(s.substr(2 * i, 2).c_str(), nullptr, 16));
  return out;
}
W12 LeafOfId(const std::string& id_hex) {
  const std::array<uint8_t, 32> id = IdFromHex(id_hex);
  W12 leaf{};
  specie_core::hist_leaf(id.data(), leaf.data());
  return leaf;
}

}

BOOST_AUTO_TEST_SUITE(history_accumulator_kat)

BOOST_AUTO_TEST_CASE(history_constants_match_the_vendored_primitive) {
  const UniValue j = LoadKats();
  BOOST_CHECK_EQUAL(U64(j["hist_peaks"]), static_cast<uint64_t>(specie_core::HIST_PEAKS));
  BOOST_CHECK_EQUAL(U64(j["hist_max_height"]), specie_core::HIST_MAX_HEIGHT);
  BOOST_CHECK_EQUAL(j["dom_hist_leaf"].get_str(), "0x484c4546");
  BOOST_CHECK_EQUAL(j["dom_hist_node"].get_str(), "0x484e4f44");
  BOOST_CHECK_EQUAL(j["dom_hist_bag"].get_str(), "0x48424147");
}

BOOST_AUTO_TEST_CASE(history_steps_reproduce_every_frontier_slot_and_root) {
  const UniValue j = LoadKats();
  const UniValue& ids = j["leaf_ids"];
  const UniValue& steps = j["steps"];
  BOOST_REQUIRE(ids.isArray() && steps.isArray());
  BOOST_REQUIRE_EQUAL(ids.size(), steps.size());

  HistFrontier f;
  for (size_t k = 0; k < ids.size(); ++k) {
    const W12 leaf = LeafOfId(ids[k].get_str());
    BOOST_REQUIRE_MESSAGE(f.append(leaf.data()), "append leaf " << k << " is in range");

    const UniValue& st = steps[k];
    BOOST_CHECK_MESSAGE(f.count == U64(st["count"]), "step " << k << " count");
    const UniValue& peaks = st["peaks"];
    BOOST_REQUIRE_EQUAL(peaks.size(), static_cast<size_t>(specie_core::HIST_PEAKS));
    bool slots_ok = true;
    for (int i = 0; i < specie_core::HIST_PEAKS; ++i)
      if (WordFromHex(peaks[i].get_str()) != f.peaks[i])
        slots_ok = false;
    BOOST_CHECK_MESSAGE(slots_ok, "step " << k << " all 24 peak slots (occupied + empty)");
    BOOST_CHECK_MESSAGE(WordFromHex(st["root"].get_str()) == f.root(), "step " << k << " root");
  }
}

BOOST_AUTO_TEST_CASE(history_receipts_derive_position_verify_and_reject_forgery) {
  const UniValue j = LoadKats();
  const UniValue& ids = j["leaf_ids"];
  const UniValue& steps = j["steps"];
  const UniValue& receipts = j["receipts"];

  std::vector<W12> leaves;
  for (size_t i = 0; i < ids.size(); ++i)
    leaves.push_back(LeafOfId(ids[i].get_str()));
  std::vector<HistFrontier> at(ids.size() + 1);
  HistFrontier f;
  for (size_t k = 0; k < ids.size(); ++k) {
    BOOST_REQUIRE(f.append(leaves[k].data()));
    at[f.count] = f;
    (void)steps;
  }

  BOOST_REQUIRE_EQUAL(receipts.size(), 14u);
  size_t flipped = 0;
  for (size_t r = 0; r < receipts.size(); ++r) {
    const UniValue& rc = receipts[r];
    const uint64_t n = U64(rc["against_count"]);
    const uint64_t h = U64(rc["height"]);
    const uint64_t slot = U64(rc["peak_slot"]);
    const uint64_t start = U64(rc["interval_start"]);
    BOOST_REQUIRE_MESSAGE(n <= ids.size() && h < n, "receipt " << r << " indices in range");
    const HistFrontier& fr = at[n];

    int dslot = -1;
    uint64_t dstart = 0;
    BOOST_CHECK_MESSAGE(fr.covering_peak(h, dslot, dstart) && static_cast<uint64_t>(dslot) == slot && dstart == start,
                        "receipt " << r << " (n=" << n << ",h=" << h << ") derives peak_slot/interval_start");

    std::vector<W12> path;
    for (size_t i = 0; i < rc["path"].size(); ++i)
      path.push_back(WordFromHex(rc["path"][i].get_str()));

    BOOST_CHECK_MESSAGE(fr.verify_leaf_at(h, leaves[h].data(), path),
                        "receipt " << r << " the pinned path verifies leaf_h at height h");
    if (h + 1 < n)
      BOOST_CHECK_MESSAGE(!fr.verify_leaf_at(h, leaves[n - 1].data(), path),
                          "receipt " << r << " a later leaf at an older height is rejected");

    {
      auto longer = path;
      longer.push_back(path.empty() ? leaves[h] : path.back());
      BOOST_CHECK_MESSAGE(!fr.verify_leaf_at(h, leaves[h].data(), longer),
                          "receipt " << r << " a path with one extra word is rejected");
    }
    if (!path.empty()) {
      ++flipped;
      auto bad = path;
      bad[0][0] ^= 1u;
      BOOST_CHECK_MESSAGE(!fr.verify_leaf_at(h, leaves[h].data(), bad),
                          "receipt " << r << " path[0] limb 0 flipped is rejected");
    }
    {
      int s2 = -1;
      uint64_t st2 = 0;
      BOOST_CHECK_MESSAGE(!fr.covering_peak(n, s2, st2), "receipt " << r << " no covering peak for h == count");
      BOOST_CHECK_MESSAGE(!fr.verify_leaf_at(n, leaves[h].data(), path), "receipt " << r << " h == count is rejected");
      BOOST_CHECK_MESSAGE(!fr.verify_leaf_at(n + 1, leaves[h].data(), path),
                          "receipt " << r << " h > count is rejected");
    }
  }
  BOOST_CHECK_MESSAGE(flipped > 0, "at least one receipt has a non-empty path, so the flip check ran");
}

// spec: rule:histappend
BOOST_AUTO_TEST_CASE(history_capacity_boundary) {
  const UniValue j = LoadKats();
  const UniValue& cap = j["capacity"];
  const uint64_t ec = U64(cap["entering_count"]);

  HistFrontier cf;
  cf.count = ec;
  for (int i = 0; i < specie_core::HIST_PEAKS; ++i) {
    if (((ec >> i) & 1) == 0)
      continue;
    std::array<uint8_t, 32> id{};
    const uint64_t v = static_cast<uint64_t>(i);
    for (int b = 0; b < 8; ++b)
      id[b] = static_cast<uint8_t>(v >> (8 * b));
    id[31] = 0xA5;
    specie_core::hist_leaf(id.data(), cf.peaks[i].data());
  }
  BOOST_CHECK_MESSAGE(cf.root() == WordFromHex(cap["entering_root"].get_str()), "capacity: entering root");

  const W12 al = LeafOfId(cap["appended_leaf_id"].get_str());
  BOOST_CHECK_MESSAGE(cf.append(al.data()) && cf.count == U64(cap["exit_count"]),
                      "capacity: 2^24-2 appends to exit_count");
  BOOST_CHECK_MESSAGE(cf.root() == WordFromHex(cap["exit_root"].get_str()), "capacity: exit root");
  BOOST_CHECK_MESSAGE(!cf.append(al.data()), "capacity: appending at 2^24-1 is REJECTED");

  HistFrontier big;
  big.count = 1ull << 24;
  BOOST_CHECK_MESSAGE(!big.append(al.data()), "capacity: a bare 2^24 count is REJECTED (not only the carry case)");
}

BOOST_AUTO_TEST_SUITE_END()
