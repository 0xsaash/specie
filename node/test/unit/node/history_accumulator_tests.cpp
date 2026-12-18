// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the node history accumulator adapter over a durable HistoryStore.
// Uses a temporary directory and a mock header ancestry. Checks the 12-word to 48-byte
// per-limb little-endian conversion, startup recovery that rebuilds from headers and reconciles
// the store (fresh rewrite, authentic-prefix extend, divergence rewrite), connect and reorg
// handling, and anchored serving that uses an independent header-authenticated root and refuses
// a wrong anchor. One case connects the conformance leaf ids one by one and checks every root,
// receipt path and the persisted root and peaks against the pinned vectors.

#include <node/history_accumulator.hpp>
#include <node/history_archive.hpp>
#include <storage/history_store.hpp>
#include <consensus/history_w24.hpp>
#include <consensus/koalabear.hpp>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using specie::node::HistoryAccumulator;
using specie::node::HistoryChainReads;
using specie::storage::HistoryStore;
using specie_core::W12;
using specie_core::HistFrontier;

namespace {

namespace sfs = std::filesystem;

std::array<uint8_t, 32> MkId(uint64_t branch, uint64_t height) {
  std::array<uint8_t, 32> id{};
  for (int i = 0; i < 8; ++i)
    id[i] = static_cast<uint8_t>(height >> (8 * i));
  for (int i = 0; i < 8; ++i)
    id[8 + i] = static_cast<uint8_t>(branch >> (8 * i));
  id[31] = 0x7E;
  return id;
}

struct MockHeaders {
  std::vector<std::array<uint8_t, 32>> ids;
  int64_t fail_at = -1;
  HistoryChainReads Reads() {
    return HistoryChainReads{[this] { return static_cast<uint64_t>(ids.size()); },
                             [this](uint64_t i, uint8_t out[32]) -> bool {
                               if (fail_at >= 0 && i == static_cast<uint64_t>(fail_at))
                                 return false;
                               if (i >= ids.size())
                                 return false;
                               std::memcpy(out, ids[static_cast<size_t>(i)].data(), 32);
                               return true;
                             }};
  }
  void FillBranch(uint64_t branch, uint64_t n) {
    ids.clear();
    for (uint64_t h = 0; h < n; ++h)
      ids.push_back(MkId(branch, h));
  }
};

W12 FrontierRoot(const std::vector<std::array<uint8_t, 32>>& ids, uint64_t count) {
  HistFrontier f;
  for (uint64_t h = 0; h < count; ++h) {
    W12 leaf{};
    specie_core::hist_leaf(ids[h].data(), leaf.data());
    f.append(leaf.data());
  }
  return f.root();
}

HistoryStore::Word MkWord_corrupt() {
  HistoryStore::Word w{};
  w[0] = 0xDE;
  w[1] = 0xAD;
  w[2] = 0xBE;
  w[3] = 0xEF;
  return w;
}

HistoryStore::Levels ExpectedLevels(const std::vector<std::array<uint8_t, 32>>& ids, uint64_t count) {
  specie::node::HistoryArchive a;
  for (uint64_t i = 0; i < count; ++i)
    a.Append(ids[i].data());
  HistoryStore::Levels out;
  for (size_t l = 0;; ++l) {
    std::vector<HistoryStore::Word> lvl;
    for (uint64_t idx = 0;; ++idx) {
      const auto n = a.Node(l, idx);
      if (!n)
        break;
      lvl.push_back(HistoryAccumulator::ToWord(*n));
    }
    if (lvl.empty())
      break;
    out.push_back(std::move(lvl));
  }
  return out;
}

UniValue LoadKats() {
  std::ifstream f("conformance/history_accumulator_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "open conformance/history_accumulator_kats.json (run from repo root)");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "parse history_accumulator_kats.json");
  return j;
}
W12 KatWord(const std::string& s) {
  BOOST_REQUIRE_EQUAL(s.size(), 96u);
  W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = static_cast<uint32_t>(std::strtoul(s.substr(8 * i, 8).c_str(), nullptr, 16));
  return w;
}
std::array<uint8_t, 32> KatId(const std::string& s) {
  BOOST_REQUIRE_EQUAL(s.size(), 64u);
  std::array<uint8_t, 32> out{};
  for (int i = 0; i < 32; ++i)
    out[i] = static_cast<uint8_t>(std::strtoul(s.substr(2 * i, 2).c_str(), nullptr, 16));
  return out;
}

sfs::path FreshDir(const char* name) {
  const sfs::path d = sfs::temp_directory_path() / name;
  sfs::remove_all(d);
  return d;
}

}

BOOST_AUTO_TEST_SUITE(history_accumulator)

BOOST_AUTO_TEST_CASE(word_conversion_roundtrips_and_has_exact_little_endian_bytes) {
  W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = 0x01020304u + static_cast<uint32_t>(i);
  const auto word = HistoryAccumulator::ToWord(w);
  BOOST_CHECK_EQUAL(word[0], 0x04);
  BOOST_CHECK_EQUAL(word[1], 0x03);
  BOOST_CHECK_EQUAL(word[2], 0x02);
  BOOST_CHECK_EQUAL(word[3], 0x01);
  BOOST_CHECK(HistoryAccumulator::FromWord(word) == w);
}

BOOST_AUTO_TEST_CASE(recover_fresh_builds_store_and_authenticates) {
  const sfs::path dir = FreshDir("specie-histacc-fresh");
  MockHeaders h;
  h.FillBranch(1, 20);
  {
    HistoryStore store(dir, false, true);
    HistoryAccumulator acc(store, h.Reads());
    BOOST_REQUIRE(acc.Recover());
    BOOST_CHECK_EQUAL(acc.Count(), 20u);
    const auto r = acc.AuthenticatedRootAt(20);
    BOOST_REQUIRE(r);
    BOOST_CHECK(*r == FrontierRoot(h.ids, 20));
  }
  {
    HistoryStore store(dir, false, false);
    const auto L = store.Load();
    BOOST_REQUIRE(L.status == HistoryStore::LoadStatus::Loaded);
    BOOST_CHECK_EQUAL(L.count, 20u);
    BOOST_CHECK(HistoryAccumulator::FromWord(L.root) == FrontierRoot(h.ids, 20));
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(recover_extends_authentic_prefix_without_a_rewrite) {
  const sfs::path dir = FreshDir("specie-histacc-extend");
  MockHeaders hK;
  hK.FillBranch(1, 8);
  {
    HistoryStore store(dir, false, true);
    HistoryAccumulator acc(store, hK.Reads());
    BOOST_REQUIRE(acc.Recover());
    BOOST_CHECK_EQUAL(store.Generation(), 1u);
  }
  MockHeaders hN;
  hN.FillBranch(1, 13);
  {
    HistoryStore store(dir, false, false);
    HistoryAccumulator acc(store, hN.Reads());
    BOOST_REQUIRE(acc.Recover());
    BOOST_CHECK_EQUAL(acc.Count(), 13u);
    BOOST_CHECK_EQUAL(store.Generation(), 1u);
    const auto r = acc.AuthenticatedRootAt(13);
    BOOST_REQUIRE(r);
    BOOST_CHECK(*r == FrontierRoot(hN.ids, 13));
  }
  {
    HistoryStore store(dir, false, false);
    HistoryAccumulator acc(store, hN.Reads());
    BOOST_REQUIRE(acc.Recover());
    BOOST_CHECK_EQUAL(acc.Count(), 13u);
    BOOST_CHECK_MESSAGE(store.Generation() == 1u, "a restart over an identical authentic store does not rewrite it");
    BOOST_CHECK(*acc.AuthenticatedRootAt(13) == FrontierRoot(hN.ids, 13));
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(recover_rewrites_on_divergence) {
  const sfs::path dir = FreshDir("specie-histacc-diverge");
  MockHeaders hA;
  hA.FillBranch(1, 10);
  {
    HistoryStore store(dir, false, true);
    HistoryAccumulator acc(store, hA.Reads());
    BOOST_REQUIRE(acc.Recover());
  }
  MockHeaders hB;
  hB.ids = hA.ids;
  hB.ids.resize(6);
  for (uint64_t h = 6; h < 11; ++h)
    hB.ids.push_back(MkId(2, h));
  {
    HistoryStore store(dir, false, false);
    HistoryAccumulator acc(store, hB.Reads());
    BOOST_REQUIRE(acc.Recover());
    BOOST_CHECK_EQUAL(acc.Count(), 11u);
    BOOST_CHECK_GE(store.Generation(), 2u);
    const auto r = acc.AuthenticatedRootAt(11);
    BOOST_REQUIRE(r);
    BOOST_CHECK(*r == FrontierRoot(hB.ids, 11));
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(onconnect_appends_and_persists) {
  const sfs::path dir = FreshDir("specie-histacc-connect");
  MockHeaders h;
  h.FillBranch(1, 5);
  HistoryStore store(dir, false, true);
  HistoryAccumulator acc(store, h.Reads());
  BOOST_REQUIRE(acc.Recover());
  for (uint64_t ht = 5; ht < 8; ++ht)
    h.ids.push_back(MkId(1, ht));
  BOOST_REQUIRE(acc.OnConnect());
  BOOST_CHECK_EQUAL(acc.Count(), 8u);
  const auto r = acc.AuthenticatedRootAt(8);
  BOOST_REQUIRE(r && *r == FrontierRoot(h.ids, 8));
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(onreorg_truncates_and_reappends) {
  const sfs::path dir = FreshDir("specie-histacc-reorg");
  MockHeaders h;
  h.FillBranch(1, 10);
  {
    HistoryStore store(dir, false, true);
    HistoryAccumulator acc(store, h.Reads());
    BOOST_REQUIRE(acc.Recover());
    h.ids.resize(6);
    for (uint64_t ht = 6; ht < 9; ++ht)
      h.ids.push_back(MkId(2, ht));
    BOOST_REQUIRE(acc.OnReorg(6));
    BOOST_CHECK_EQUAL(acc.Count(), 9u);
    const auto r = acc.AuthenticatedRootAt(9);
    BOOST_REQUIRE(r && *r == FrontierRoot(h.ids, 9));
  }
  {
    HistoryStore s2(dir, false, false);
    const auto L = s2.Load();
    BOOST_REQUIRE(L.status == HistoryStore::LoadStatus::Loaded);
    BOOST_CHECK_EQUAL(L.count, 9u);
    BOOST_CHECK(HistoryAccumulator::FromWord(L.root) == FrontierRoot(h.ids, 9));
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(build_receipt_uses_an_independent_anchor) {
  const sfs::path dir = FreshDir("specie-histacc-receipt");
  MockHeaders h;
  h.FillBranch(1, 16);
  HistoryStore store(dir, false, true);
  HistoryAccumulator acc(store, h.Reads());
  BOOST_REQUIRE(acc.Recover());

  const uint64_t count = 13, height = 5;
  const W12 anchor = *acc.AuthenticatedRootAt(count);
  const auto rc = acc.BuildReceipt(height, count, anchor);
  BOOST_REQUIRE(rc);
  BOOST_CHECK_EQUAL(rc->count, count);
  BOOST_CHECK(rc->root == anchor);

  HistFrontier f;
  for (uint64_t hh = 0; hh < count; ++hh) {
    W12 lf{};
    specie_core::hist_leaf(h.ids[hh].data(), lf.data());
    f.append(lf.data());
  }
  W12 leaf_h{};
  specie_core::hist_leaf(h.ids[height].data(), leaf_h.data());
  BOOST_CHECK(f.verify_leaf_at(height, leaf_h.data(), rc->path));

  BOOST_REQUIRE_EQUAL(rc->path.size(), 3u);

  std::vector<W12> forged = rc->path;
  forged[1][0] = (forged[1][0] + 1u) % specie_core::KB::P;
  BOOST_CHECK_MESSAGE(!f.verify_leaf_at(height, leaf_h.data(), forged), "a forged sibling does not verify");
  W12 leaf_4{};
  specie_core::hist_leaf(h.ids[4].data(), leaf_4.data());
  BOOST_CHECK_MESSAGE(!f.verify_leaf_at(4, leaf_h.data(), rc->path), "the path does not verify at a wrong height");
  BOOST_CHECK_MESSAGE(!f.verify_leaf_at(height, leaf_4.data(), rc->path), "a different leaf does not verify");
  HistFrontier fother;
  for (uint64_t hh = 0; hh < count; ++hh) {
    W12 lf{};
    const auto id = (hh == 7) ? MkId(2, 7) : h.ids[hh];
    specie_core::hist_leaf(id.data(), lf.data());
    fother.append(lf.data());
  }
  BOOST_CHECK_MESSAGE(!fother.verify_leaf_at(height, leaf_h.data(), rc->path),
                      "the path does not verify under a peak that differs in one other leaf");

  const W12 wrong = *acc.AuthenticatedRootAt(count - 1);
  BOOST_CHECK(!acc.BuildReceipt(height, count, wrong));
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(recover_fails_closed_on_header_source_failure) {
  const sfs::path dir = FreshDir("specie-histacc-hdrfail");
  MockHeaders h;
  h.FillBranch(1, 10);
  h.fail_at = 4;
  HistoryStore store(dir, false, true);
  HistoryAccumulator acc(store, h.Reads());
  BOOST_CHECK(!acc.Recover());
  BOOST_CHECK(!acc.Ready());
  BOOST_CHECK(!acc.BuildReceipt(0, 1, W12{}));
  BOOST_CHECK(!acc.AuthenticatedRootAt(1));
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(onconnect_failure_is_atomic_and_retryable) {
  const sfs::path dir = FreshDir("specie-histacc-connectfail");
  MockHeaders h;
  h.FillBranch(1, 5);
  HistoryStore store(dir, false, true);
  HistoryAccumulator acc(store, h.Reads());
  BOOST_REQUIRE(acc.Recover());
  const auto r5 = *acc.AuthenticatedRootAt(5);

  for (uint64_t ht = 5; ht < 8; ++ht)
    h.ids.push_back(MkId(1, ht));
  h.fail_at = 6;
  BOOST_CHECK(!acc.OnConnect());
  BOOST_CHECK(acc.Ready());
  BOOST_CHECK_EQUAL(acc.Count(), 5u);
  BOOST_CHECK(*acc.AuthenticatedRootAt(5) == r5);

  h.fail_at = -1;
  BOOST_REQUIRE(acc.OnConnect());
  BOOST_CHECK_EQUAL(acc.Count(), 8u);
  BOOST_CHECK(*acc.AuthenticatedRootAt(8) == FrontierRoot(h.ids, 8));

  for (uint64_t ht = 8; ht < 10; ++ht)
    h.ids.push_back(MkId(1, ht));
  store.SetFailNextAppendForTest(true);
  BOOST_CHECK(!acc.OnConnect());
  BOOST_CHECK(!acc.Ready());
  BOOST_CHECK(!acc.AuthenticatedRootAt(8));
  BOOST_REQUIRE(acc.Recover());
  BOOST_CHECK_EQUAL(acc.Count(), 10u);
  BOOST_CHECK(*acc.AuthenticatedRootAt(10) == FrontierRoot(h.ids, 10));
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(failed_recover_clears_readiness_on_a_ready_instance) {
  const sfs::path dir = FreshDir("specie-histacc-recfail");
  MockHeaders h;
  h.FillBranch(1, 6);
  HistoryStore store(dir, false, true);
  HistoryAccumulator acc(store, h.Reads());
  BOOST_REQUIRE(acc.Recover());
  BOOST_REQUIRE(acc.Ready());

  h.fail_at = 3;
  BOOST_CHECK(!acc.Recover());
  BOOST_CHECK(!acc.Ready());
  BOOST_CHECK(!acc.AuthenticatedRootAt(1));

  h.fail_at = -1;
  BOOST_REQUIRE(acc.Recover());
  BOOST_CHECK(acc.Ready());
  BOOST_CHECK_EQUAL(acc.Count(), 6u);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(recover_rewrites_over_a_corrupt_store_load) {
  const sfs::path dir = FreshDir("specie-histacc-corruptload");
  MockHeaders h;
  h.FillBranch(1, 10);
  {
    HistoryStore store(dir, false, true);
    HistoryAccumulator acc(store, h.Reads());
    BOOST_REQUIRE(acc.Recover());
    store.EraseNodeForTest(0, 4);
  }
  {
    HistoryStore store(dir, false, false);
    BOOST_REQUIRE(store.Load().status == HistoryStore::LoadStatus::Corrupt);
  }
  {
    HistoryStore store(dir, false, false);
    HistoryAccumulator acc(store, h.Reads());
    BOOST_REQUIRE(acc.Recover());
    BOOST_CHECK_EQUAL(acc.Count(), 10u);
    BOOST_CHECK(*acc.AuthenticatedRootAt(10) == FrontierRoot(h.ids, 10));
  }
  {
    HistoryStore store(dir, false, false);
    const auto L = store.Load();
    BOOST_REQUIRE(L.status == HistoryStore::LoadStatus::Loaded);
    BOOST_CHECK_EQUAL(L.count, 10u);
    BOOST_CHECK(L.levels == ExpectedLevels(h.ids, 10));
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(recover_rejects_correct_marker_over_corrupt_nodes) {
  {
    const sfs::path dir = FreshDir("specie-histacc-corrupt-eq");
    MockHeaders h;
    h.FillBranch(1, 10);
    {
      HistoryStore store(dir, false, true);
      HistoryAccumulator acc(store, h.Reads());
      BOOST_REQUIRE(acc.Recover());
      store.WriteRawNodeForTest(0, 3, MkWord_corrupt());
    }
    {
      HistoryStore store(dir, false, false);
      const uint64_t gen_before = store.Generation();
      HistoryAccumulator acc(store, h.Reads());
      BOOST_REQUIRE(acc.Recover());
      BOOST_CHECK_GT(store.Generation(), gen_before);
      BOOST_CHECK(*acc.AuthenticatedRootAt(10) == FrontierRoot(h.ids, 10));
    }
    {
      HistoryStore store(dir, false, false);
      const auto L = store.Load();
      BOOST_REQUIRE(L.status == HistoryStore::LoadStatus::Loaded);
      BOOST_CHECK_EQUAL(L.count, 10u);
      BOOST_CHECK(L.levels == ExpectedLevels(h.ids, 10));
      BOOST_CHECK(HistoryAccumulator::FromWord(L.root) == FrontierRoot(h.ids, 10));
    }
    sfs::remove_all(dir);
  }
  {
    const sfs::path dir = FreshDir("specie-histacc-corrupt-short");
    MockHeaders hK;
    hK.FillBranch(1, 6);
    {
      HistoryStore store(dir, false, true);
      HistoryAccumulator acc(store, hK.Reads());
      BOOST_REQUIRE(acc.Recover());
      store.WriteRawNodeForTest(1, 0, MkWord_corrupt());
    }
    MockHeaders hN;
    hN.FillBranch(1, 11);
    {
      HistoryStore store(dir, false, false);
      const uint64_t gen_before = store.Generation();
      HistoryAccumulator acc(store, hN.Reads());
      BOOST_REQUIRE(acc.Recover());
      BOOST_CHECK_GT(store.Generation(), gen_before);
      BOOST_CHECK(*acc.AuthenticatedRootAt(11) == FrontierRoot(hN.ids, 11));
    }
    {
      HistoryStore store(dir, false, false);
      const auto L = store.Load();
      BOOST_REQUIRE(L.status == HistoryStore::LoadStatus::Loaded);
      BOOST_CHECK_EQUAL(L.count, 11u);
      BOOST_CHECK(L.levels == ExpectedLevels(hN.ids, 11));
    }
    sfs::remove_all(dir);
  }
}

BOOST_AUTO_TEST_CASE(connect_one_by_one_reproduces_every_pinned_root_and_persists_it) {
  const UniValue j = LoadKats();
  const UniValue& ids = j["leaf_ids"];
  const UniValue& steps = j["steps"];
  const UniValue& receipts = j["receipts"];
  BOOST_REQUIRE(ids.isArray() && steps.isArray() && receipts.isArray());
  BOOST_REQUIRE_EQUAL(ids.size(), 40u);
  BOOST_REQUIRE_EQUAL(steps.size(), 40u);

  std::vector<std::array<uint8_t, 32>> all;
  for (size_t k = 0; k < ids.size(); ++k)
    all.push_back(KatId(ids[k].get_str()));

  const sfs::path dir = FreshDir("specie-histacc-kat");
  MockHeaders h;
  h.ids.assign(all.begin(), all.begin() + 1);
  {
    HistoryStore store(dir, false, true);
    HistoryAccumulator acc(store, h.Reads());
    BOOST_REQUIRE(acc.Recover());
    for (size_t k = 1; k < all.size(); ++k) {
      h.ids.push_back(all[k]);
      BOOST_REQUIRE_MESSAGE(acc.OnConnect(), "connect leaf " << k);
      BOOST_REQUIRE_EQUAL(acc.Count(), static_cast<uint64_t>(k + 1));
    }
    BOOST_CHECK_EQUAL(store.Generation(), 1u);
    for (size_t n = 1; n <= all.size(); ++n) {
      const auto r = acc.AuthenticatedRootAt(n);
      BOOST_REQUIRE(r);
      BOOST_CHECK_MESSAGE(*r == KatWord(steps[n - 1]["root"].get_str()), "pinned root at count " << n);
    }
    BOOST_CHECK(!acc.AuthenticatedRootAt(all.size() + 1));

    for (size_t i = 0; i < receipts.size(); ++i) {
      const UniValue& kr = receipts[i];
      const uint64_t n = std::stoull(kr["against_count"].getValStr());
      const uint64_t ht = std::stoull(kr["height"].getValStr());
      const auto rc = acc.BuildReceipt(ht, n, KatWord(steps[n - 1]["root"].get_str()));
      BOOST_REQUIRE_MESSAGE(rc, "receipt " << i << " builds");
      const UniValue& kp = kr["path"];
      BOOST_REQUIRE_EQUAL(rc->path.size(), kp.size());
      for (size_t l = 0; l < kp.size(); ++l)
        BOOST_CHECK_MESSAGE(rc->path[l] == KatWord(kp[l].get_str()), "receipt " << i << " sibling " << l);
    }
  }
  {
    HistoryStore store(dir, false, false);
    const auto L = store.Load();
    BOOST_REQUIRE(L.status == HistoryStore::LoadStatus::Loaded);
    BOOST_CHECK_EQUAL(L.count, 40u);
    const W12 want = KatWord(steps[39]["root"].get_str());
    std::array<uint8_t, 48> le{};
    for (int i = 0; i < 12; ++i)
      for (int b = 0; b < 4; ++b)
        le[4 * i + b] = static_cast<uint8_t>(want[i] >> (8 * b));
    BOOST_CHECK_MESSAGE(L.root == le, "stored root is the pinned root, per-limb little-endian");
    BOOST_REQUIRE_EQUAL(L.levels.size(), 6u);
    BOOST_REQUIRE_EQUAL(L.levels[5].size(), 1u);
    BOOST_CHECK_MESSAGE(HistoryAccumulator::FromWord(L.levels[5][0]) == KatWord(steps[39]["peaks"][5].get_str()),
                        "stored level-5 node is the pinned slot-5 peak at count 40");
    BOOST_REQUIRE_EQUAL(L.levels[3].size(), 5u);
    BOOST_CHECK_MESSAGE(HistoryAccumulator::FromWord(L.levels[3][4]) == KatWord(steps[39]["peaks"][3].get_str()),
                        "stored level-3 node 4 is the pinned slot-3 peak at count 40");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(stale_connect_and_out_of_range_reorg_are_refused_without_dropping_readiness) {
  const sfs::path dir = FreshDir("specie-histacc-badargs");
  MockHeaders h;
  h.FillBranch(1, 10);
  HistoryStore store(dir, false, true);
  HistoryAccumulator acc(store, h.Reads());
  BOOST_REQUIRE(acc.Recover());
  const W12 r10 = *acc.AuthenticatedRootAt(10);

  h.ids.push_back(MkId(1, 10));
  BOOST_CHECK_MESSAGE(!acc.OnReorg(11), "a fork count above the archive is refused");
  BOOST_CHECK(acc.Ready());
  BOOST_CHECK_EQUAL(acc.Count(), 10u);
  BOOST_CHECK(*acc.AuthenticatedRootAt(10) == r10);

  h.ids.resize(8);
  BOOST_CHECK_MESSAGE(!acc.OnConnect(), "a header source behind the archive is refused by connect");
  BOOST_CHECK(acc.Ready());
  BOOST_CHECK_EQUAL(acc.Count(), 10u);
  BOOST_CHECK_MESSAGE(!acc.OnReorg(9), "a header source behind the fork count is refused by reorg");
  BOOST_CHECK(acc.Ready());
  BOOST_CHECK_EQUAL(acc.Count(), 10u);
  BOOST_CHECK(*acc.AuthenticatedRootAt(10) == r10);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(onreorg_updates_incrementally_without_generation_rewrite) {
  const sfs::path dir = FreshDir("specie-histacc-inc-reorg");
  MockHeaders h;
  h.FillBranch(1, 16);
  {
    HistoryStore store(dir, false, true);
    HistoryAccumulator acc(store, h.Reads());
    BOOST_REQUIRE(acc.Recover());
    BOOST_REQUIRE_EQUAL(store.Generation(), 1u);

    // Shallow reorg at fork_count = 12 (shorter and then longer branch).
    h.ids.resize(12);
    for (uint64_t ht = 12; ht < 14; ++ht)
      h.ids.push_back(MkId(2, ht));
    BOOST_REQUIRE(acc.OnReorg(12));
    BOOST_CHECK_EQUAL(acc.Count(), 14u);
    BOOST_CHECK_MESSAGE(store.Generation() == 1u,
                        "incremental reorg must update active generation in-place without full rewrite");
    const auto r14 = acc.AuthenticatedRootAt(14);
    BOOST_REQUIRE(r14);
    BOOST_CHECK(*r14 == FrontierRoot(h.ids, 14));
  }
  {
    HistoryStore store(dir, false, false);
    const auto L = store.Load();
    BOOST_REQUIRE(L.status == HistoryStore::LoadStatus::Loaded);
    BOOST_CHECK_EQUAL(L.count, 14u);
    BOOST_CHECK_EQUAL(store.Generation(), 1u);
    BOOST_CHECK(HistoryAccumulator::FromWord(L.root) == FrontierRoot(h.ids, 14));
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
