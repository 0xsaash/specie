// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the node-local HistoryArchive against pinned conformance vectors.
// Expected frontier roots and receipt paths come from the KAT file, never from the archive under
// test. Also checks structural and corruption-contract invariants: snapshot, prefix, receipt and
// truncate behaviour, lagging receipts needing an independent anchor, torn stores not being
// serve-ready, and load-time validation of counts, levels and canonical limbs. The hashing
// itself is the vendored history_w24 primitive, tested separately.

#include <node/history_archive.hpp>
#include <consensus/history_w24.hpp>
#include <consensus/koalabear.hpp>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using specie::node::HistoryArchive;
using specie::node::HistoryReceipt;
using specie_core::W12;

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

std::array<uint8_t, 32> SynthId(uint64_t v) {
  std::array<uint8_t, 32> id{};
  for (int b = 0; b < 8; ++b)
    id[b] = static_cast<uint8_t>(v >> (8 * b));
  id[31] = 0x5A;
  return id;
}
W12 LeafOfSynth(uint64_t v) {
  const auto id = SynthId(v);
  W12 w{};
  specie_core::hist_leaf(id.data(), w.data());
  return w;
}
W12 BumpLimb(W12 w) {
  w[0] = (w[0] + 1u) % specie_core::KB::P;
  return w;
}

}

BOOST_AUTO_TEST_SUITE(history_archive)

BOOST_AUTO_TEST_CASE(archive_appends_reproduce_every_pinned_frontier_root) {
  const UniValue j = LoadKats();
  const UniValue& ids = j["leaf_ids"];
  const UniValue& steps = j["steps"];
  BOOST_REQUIRE(ids.isArray() && steps.isArray());
  BOOST_REQUIRE_EQUAL(ids.size(), steps.size());

  HistoryArchive arc;
  for (size_t k = 0; k < ids.size(); ++k) {
    const std::array<uint8_t, 32> id = IdFromHex(ids[k].get_str());
    BOOST_REQUIRE_MESSAGE(arc.Append(id.data()), "append leaf " << k << " in range");
    BOOST_REQUIRE_EQUAL(arc.Count(), static_cast<uint64_t>(k + 1));

    const auto f = arc.FrontierAt(arc.Count());
    BOOST_REQUIRE_MESSAGE(f, "step " << k << " frontier reconstructs (serve-ready, no absent peak)");
    const UniValue& st = steps[k];
    BOOST_CHECK_MESSAGE(f->count == U64(st["count"]), "step " << k << " count");
    const UniValue& peaks = st["peaks"];
    bool slots_ok = true;
    for (int i = 0; i < specie_core::HIST_PEAKS; ++i)
      if (WordFromHex(peaks[i].get_str()) != f->peaks[i])
        slots_ok = false;
    BOOST_CHECK_MESSAGE(slots_ok, "step " << k << " all 24 peak slots");
    const auto root = arc.Root();
    BOOST_REQUIRE(root);
    BOOST_CHECK_MESSAGE(WordFromHex(st["root"].get_str()) == *root, "step " << k << " root");
  }
}

BOOST_AUTO_TEST_CASE(archive_receipts_at_a_lagging_count_match_the_kats) {
  const UniValue j = LoadKats();
  const UniValue& ids = j["leaf_ids"];
  const UniValue& steps = j["steps"];
  const UniValue& receipts = j["receipts"];
  BOOST_REQUIRE_EQUAL(receipts.size(), 14u);

  HistoryArchive arc;
  for (size_t i = 0; i < ids.size(); ++i) {
    const auto id = IdFromHex(ids[i].get_str());
    BOOST_REQUIRE(arc.Append(id.data()));
  }
  BOOST_REQUIRE_EQUAL(arc.Count(), ids.size());

  for (size_t r = 0; r < receipts.size(); ++r) {
    const UniValue& rc = receipts[r];
    const uint64_t n = U64(rc["against_count"]);
    const uint64_t h = U64(rc["height"]);
    BOOST_REQUIRE_MESSAGE(n <= arc.Count() && h < n, "receipt " << r << " indices in range");

    const W12 expected_root = WordFromHex(steps[n - 1]["root"].get_str());
    const auto built = arc.BuildReceipt(h, n, expected_root);
    BOOST_REQUIRE_MESSAGE(built, "receipt " << r << " (n=" << n << ",h=" << h << ") builds against the anchor");
    BOOST_CHECK_MESSAGE(built->count == n, "receipt " << r << " echoes the lagging count n");
    BOOST_CHECK_MESSAGE(built->height == h, "receipt " << r << " height");
    BOOST_CHECK_MESSAGE(built->root == expected_root, "receipt " << r << " root is the anchored frontier-at-n root");

    const UniValue& kp = rc["path"];
    BOOST_REQUIRE_EQUAL(built->path.size(), kp.size());
    for (size_t l = 0; l < kp.size(); ++l)
      BOOST_CHECK_MESSAGE(built->path[l] == WordFromHex(kp[l].get_str()),
                          "receipt " << r << " path[" << l << "] matches the pinned sibling");

    const W12 wrong = WordFromHex(steps[0]["root"].get_str());
    if (!(wrong == expected_root))
      BOOST_CHECK_MESSAGE(!arc.BuildReceipt(h, n, wrong), "receipt " << r << " refused against a wrong anchor");
  }

  const W12 tip_root = *arc.Root();
  BOOST_CHECK_MESSAGE(!arc.BuildReceipt(0, arc.Count() + 1, tip_root), "count beyond the live archive is refused");
  BOOST_CHECK_MESSAGE(!arc.BuildReceipt(arc.Count(), arc.Count(), tip_root), "height == count is refused");
}

BOOST_AUTO_TEST_CASE(gap1_lagging_receipt_requires_an_independent_anchor) {
  HistoryArchive clean;
  const auto id0 = SynthId(0), id1 = SynthId(1);
  BOOST_REQUIRE(clean.Append(id0.data()));
  const W12 root1 = *clean.Root();
  BOOST_REQUIRE(clean.Append(id1.data()));
  const W12 root2 = *clean.Root();

  const W12 leaf0 = LeafOfSynth(0), leaf1 = LeafOfSynth(1);
  W12 parent{};
  specie_core::hist_node(leaf0.data(), leaf1.data(), parent.data());
  const W12 leaf0_bad = BumpLimb(leaf0);
  HistoryArchive corrupt;
  BOOST_REQUIRE(corrupt.LoadFromNodes({{leaf0_bad, leaf1}, {parent}}, 2));
  BOOST_REQUIRE(corrupt.Valid());

  BOOST_REQUIRE(corrupt.FrontierAt(2));
  BOOST_CHECK(corrupt.FrontierAt(2)->root() == root2);

  BOOST_CHECK_MESSAGE(!corrupt.BuildReceipt(0, 1, root1),
                      "corrupt lagging leaf refused against the independent (authoritative) anchor");

  const W12 self_root1 = corrupt.FrontierAt(1)->root();
  BOOST_REQUIRE(!(self_root1 == root1));
  BOOST_CHECK_MESSAGE(corrupt.BuildReceipt(0, 1, self_root1),
                      "self-derived anchor cannot catch the corruption (the gap the independent anchor closes)");
}

BOOST_AUTO_TEST_CASE(truncate_is_prefix_retention_identical_to_a_fresh_rebuild) {
  const size_t kN = 40;
  auto build_to = [](size_t n) {
    HistoryArchive a;
    for (size_t i = 0; i < n; ++i) {
      const auto id = SynthId(i);
      BOOST_REQUIRE(a.Append(id.data()));
    }
    return a;
  };

  HistoryArchive full = build_to(kN);
  const auto full_root = full.Root();
  BOOST_REQUIRE(full_root);

  for (uint64_t nc : {uint64_t{1}, uint64_t{7}, uint64_t{8}, uint64_t{13}, uint64_t{32}}) {
    HistoryArchive trunc = build_to(kN);
    trunc.TruncateTo(nc);
    BOOST_REQUIRE_EQUAL(trunc.Count(), nc);
    BOOST_REQUIRE(trunc.Valid());

    HistoryArchive fresh = build_to(static_cast<size_t>(nc));
    BOOST_REQUIRE_EQUAL(fresh.Count(), nc);

    for (size_t lv = 0;; ++lv) {
      bool any = false;
      for (uint64_t idx = 0;; ++idx) {
        const auto a = trunc.Node(lv, idx);
        const auto b = fresh.Node(lv, idx);
        BOOST_REQUIRE_MESSAGE((bool)a == (bool)b,
                              "truncate nc=" << nc << " level " << lv << " idx " << idx << " presence");
        if (!a)
          break;
        any = true;
        BOOST_CHECK_MESSAGE(*a == *b, "truncate nc=" << nc << " node(" << lv << "," << idx << ") identical");
      }
      if (!any)
        break;
    }

    for (size_t i = static_cast<size_t>(nc); i < kN; ++i) {
      const auto id = SynthId(i);
      BOOST_REQUIRE(trunc.Append(id.data()));
    }
    const auto back = trunc.Root();
    BOOST_REQUIRE(back);
    BOOST_CHECK_MESSAGE(*back == *full_root, "truncate nc=" << nc << " re-append restores the full root");
  }
}

BOOST_AUTO_TEST_CASE(rebuild_from_leaves_equals_incremental_append) {
  const size_t kN = 23;
  HistoryArchive inc;
  std::vector<W12> leaves;
  for (size_t i = 0; i < kN; ++i) {
    const auto id = SynthId(i);
    BOOST_REQUIRE(inc.Append(id.data()));
    leaves.push_back(LeafOfSynth(i));
  }
  HistoryArchive rebuilt;
  BOOST_CHECK_MESSAGE(!rebuilt.LoadFromNodes({leaves}, kN), "leaves-only load is NOT serve-ready");
  BOOST_CHECK(!rebuilt.Valid());
  BOOST_CHECK(!rebuilt.Root());
  rebuilt.Rebuild();
  BOOST_REQUIRE(rebuilt.Valid());
  BOOST_REQUIRE_EQUAL(rebuilt.Count(), kN);
  const auto a = inc.Root();
  const auto b = rebuilt.Root();
  BOOST_REQUIRE(a && b);
  BOOST_CHECK(*a == *b);
}

BOOST_AUTO_TEST_CASE(torn_store_is_not_serve_ready_and_rebuild_restores) {
  const size_t kN = 8;
  HistoryArchive good;
  std::vector<W12> leaves;
  for (size_t i = 0; i < kN; ++i) {
    const auto id = SynthId(i);
    BOOST_REQUIRE(good.Append(id.data()));
    leaves.push_back(LeafOfSynth(i));
  }
  const W12 good_root = *good.Root();

  std::vector<std::vector<W12>> levels;
  levels.push_back(leaves);
  for (size_t lv = 0;; ++lv) {
    const size_t len = levels[lv].size();
    if (len < 2)
      break;
    std::vector<W12> up;
    for (size_t i = 0; i + 1 < len; i += 2) {
      W12 p{};
      specie_core::hist_node(levels[lv][i].data(), levels[lv][i + 1].data(), p.data());
      up.push_back(p);
    }
    levels.push_back(std::move(up));
  }
  BOOST_REQUIRE_GE(levels.size(), 4u);
  std::vector<std::vector<W12>> torn = levels;
  torn.resize(3);

  HistoryArchive bad;
  BOOST_CHECK_MESSAGE(!bad.LoadFromNodes(torn, kN), "torn store fails structural validation at load");
  BOOST_CHECK(!bad.Valid());
  BOOST_CHECK_MESSAGE(!bad.FrontierAt(kN), "frontier of a torn store is an explicit failure");
  BOOST_CHECK_MESSAGE(!bad.Root(), "root of a torn store is an explicit failure");
  BOOST_CHECK_MESSAGE(!bad.BuildReceipt(5, kN, good_root), "receipt from a torn store is an explicit failure");

  bad.Rebuild();
  BOOST_REQUIRE(bad.Valid());
  const auto ba = bad.Root();
  BOOST_REQUIRE(ba);
  BOOST_CHECK(*ba == good_root);
}

BOOST_AUTO_TEST_CASE(gap2_load_validates_count_structure_and_canonical_limbs) {
  {
    HistoryArchive a;
    BOOST_CHECK_MESSAGE(!a.LoadFromNodes({}, (1ull << 24)), "count 2^24 is out of capacity");
    BOOST_CHECK(!a.Valid());
    BOOST_CHECK_MESSAGE(!a.FrontierAt(1ull << 24), "no frontier for an impossible count");
    BOOST_CHECK(!a.Root());
  }
  {
    HistoryArchive a;
    std::vector<W12> four = {LeafOfSynth(0), LeafOfSynth(1), LeafOfSynth(2), LeafOfSynth(3)};
    BOOST_CHECK_MESSAGE(!a.LoadFromNodes({four}, 4), "missing upper levels is rejected");
    BOOST_CHECK(!a.Valid());
  }
  {
    HistoryArchive a;
    std::vector<W12> l0 = {LeafOfSynth(0), LeafOfSynth(1), LeafOfSynth(2), LeafOfSynth(3)};
    W12 n{};
    specie_core::hist_node(l0[0].data(), l0[1].data(), n.data());
    std::vector<W12> top{};
    specie_core::hist_node(n.data(), n.data(), top.emplace_back().data());
    BOOST_CHECK_MESSAGE(!a.LoadFromNodes({l0, {n}, top}, 4), "wrong node count at a level is rejected");
    BOOST_CHECK(!a.Valid());
  }
  {
    HistoryArchive a;
    W12 bad{};
    bad[0] = specie_core::KB::P;
    BOOST_CHECK_MESSAGE(!a.LoadFromNodes({{bad}}, 1), "a non-canonical limb is rejected");
    BOOST_CHECK(!a.Valid());
    a.TruncateTo(0);
    BOOST_CHECK_EQUAL(a.Count(), 1u);
  }
}

BOOST_AUTO_TEST_CASE(append_refuses_on_a_not_serve_ready_archive) {
  HistoryArchive a;
  W12 bad{};
  bad[0] = specie_core::KB::P;
  BOOST_REQUIRE(!a.LoadFromNodes({{bad}}, 1));
  BOOST_REQUIRE(!a.Valid());
  const auto id = SynthId(0);
  BOOST_CHECK(!a.Append(id.data()));
  BOOST_CHECK(!a.Valid());
}

BOOST_AUTO_TEST_CASE(gap2_load_rejects_extra_levels_nodes_and_upper_level_noncanonical) {
  HistoryArchive base;
  for (int i = 0; i < 4; ++i) {
    const auto id = SynthId(i);
    BOOST_REQUIRE(base.Append(id.data()));
  }
  const std::vector<W12> l0 = {*base.Node(0, 0), *base.Node(0, 1), *base.Node(0, 2), *base.Node(0, 3)};
  const std::vector<W12> l1 = {*base.Node(1, 0), *base.Node(1, 1)};
  const std::vector<W12> l2 = {*base.Node(2, 0)};
  BOOST_REQUIRE(HistoryArchive().LoadFromNodes({l0, l1, l2}, 4));

  {
    HistoryArchive a;
    BOOST_CHECK_MESSAGE(!a.LoadFromNodes({l0, l1, l2, {l2[0]}}, 4), "an extra top level is rejected");
    BOOST_CHECK(!a.Valid());
  }
  {
    HistoryArchive a;
    const std::vector<W12> l1x = {l1[0], l1[1], l1[0]};
    BOOST_CHECK_MESSAGE(!a.LoadFromNodes({l0, l1x, l2}, 4), "an extra node at a level is rejected");
    BOOST_CHECK(!a.Valid());
  }
  {
    HistoryArchive a;
    std::vector<W12> l1b = l1;
    l1b[1][3] = specie_core::KB::P;
    BOOST_CHECK_MESSAGE(!a.LoadFromNodes({l0, l1b, l2}, 4), "a non-canonical limb at an upper level is rejected");
    BOOST_CHECK(!a.Valid());
  }
}

BOOST_AUTO_TEST_SUITE_END()
