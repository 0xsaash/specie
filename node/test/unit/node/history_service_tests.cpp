// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the node history service (node/history_service.hpp), over a scripted immutable
// ancestry and a real durable store in a temp directory.
// It checks that a receipt is served bound to the actual tip and that its path verifies against an
// independent frontier, and that connect advances the bound tip.
// It also checks that a failed reorg keeps serving the old tip instead of mislabelling it as the new
// branch, and that a persistence failure or storage exception degrades the service (serving refused,
// retry requested) until a fresh Recover repairs it.

#include <node/history_service.hpp>
#include <consensus/history_w24.hpp>

#include <uint256.h>
#include <util/strencodings.h>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using specie::node::HistoryService;
using specie::node::HistoryAncestry;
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

struct VecAncestry : HistoryAncestry {
  std::vector<std::array<uint8_t, 32>> ids;
  int64_t fail_at = -1;
  int64_t fail_index = -1;
  int fail_on_occurrence = -1;
  mutable int occ = 0;
  uint64_t Count() const override { return ids.size(); }
  bool IdAt(uint64_t h, uint8_t out[32]) const override {
    if (fail_at >= 0 && h == static_cast<uint64_t>(fail_at))
      return false;
    if (fail_index >= 0 && h == static_cast<uint64_t>(fail_index)) {
      if (++occ == fail_on_occurrence)
        return false;
    }
    if (h >= ids.size())
      return false;
    std::memcpy(out, ids[static_cast<size_t>(h)].data(), 32);
    return true;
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

bool PathVerifies(const std::vector<std::array<uint8_t, 32>>& ids,
                  uint64_t count,
                  uint64_t height,
                  const std::vector<W12>& path) {
  HistFrontier f;
  for (uint64_t h = 0; h < count; ++h) {
    W12 leaf{};
    specie_core::hist_leaf(ids[h].data(), leaf.data());
    f.append(leaf.data());
  }
  W12 leaf_h{};
  specie_core::hist_leaf(ids[height].data(), leaf_h.data());
  return f.verify_leaf_at(height, leaf_h.data(), path);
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

BOOST_AUTO_TEST_SUITE(history_service)

BOOST_AUTO_TEST_CASE(recover_then_serve_bound_to_the_actual_tip) {
  const sfs::path dir = FreshDir("specie-histsvc-serve");
  VecAncestry a;
  a.FillBranch(1, 16);
  HistoryService svc(dir);
  BOOST_REQUIRE(svc.Recover(a));
  BOOST_CHECK(!svc.Degraded());
  BOOST_CHECK_EQUAL(svc.Count(), 16u);

  const auto p = svc.ServeProof(5);
  BOOST_REQUIRE(p);
  BOOST_CHECK_EQUAL(p->count, 16u);
  BOOST_CHECK_EQUAL(p->height, 5u);
  BOOST_CHECK(p->tip_id == a.ids[15]);
  BOOST_CHECK(p->hist_root == FrontierRoot(a.ids, 16));
  BOOST_CHECK(PathVerifies(a.ids, 16, 5, p->path));
  BOOST_CHECK(!svc.ServeProof(16));
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(connect_advances_the_bound_tip) {
  const sfs::path dir = FreshDir("specie-histsvc-connect");
  VecAncestry a;
  a.FillBranch(1, 5);
  HistoryService svc(dir);
  BOOST_REQUIRE(svc.Recover(a));
  BOOST_CHECK(svc.ServeProof(0)->tip_id == a.ids[4]);

  for (uint64_t ht = 5; ht < 8; ++ht)
    a.ids.push_back(MkId(1, ht));
  BOOST_REQUIRE(svc.OnConnect(a));
  const auto p = svc.ServeProof(0);
  BOOST_REQUIRE(p);
  BOOST_CHECK_EQUAL(p->count, 8u);
  BOOST_CHECK(p->tip_id == a.ids[7]);
  BOOST_CHECK(p->hist_root == FrontierRoot(a.ids, 8));
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(failed_reorg_keeps_serving_the_old_tip) {
  const sfs::path dir = FreshDir("specie-histsvc-reorgfail");
  VecAncestry a;
  a.FillBranch(1, 10);
  HistoryService svc(dir);
  BOOST_REQUIRE(svc.Recover(a));
  const auto old_tip = a.ids[9];

  VecAncestry b;
  b.ids = a.ids;
  b.ids.resize(6);
  for (uint64_t ht = 6; ht < 9; ++ht)
    b.ids.push_back(MkId(2, ht));
  b.fail_at = 7;
  BOOST_CHECK(!svc.OnReorg(b, 6));
  BOOST_CHECK(!svc.Degraded());
  BOOST_CHECK(svc.NeedsRetry());
  const auto p = svc.ServeProof(0);
  BOOST_REQUIRE(p);
  BOOST_CHECK_EQUAL(p->count, 10u);
  BOOST_CHECK(p->tip_id == old_tip);
  BOOST_CHECK(p->hist_root == FrontierRoot(a.ids, 10));

  b.fail_at = -1;
  BOOST_REQUIRE(svc.OnReorg(b, 6));
  const auto q = svc.ServeProof(0);
  BOOST_REQUIRE(q);
  BOOST_CHECK_EQUAL(q->count, 9u);
  BOOST_CHECK(q->tip_id == b.ids[8]);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(current_target_drive_clears_a_stale_needs_retry) {
  const sfs::path dir = FreshDir("specie-histsvc-retryclear");
  VecAncestry a;
  a.FillBranch(1, 10);
  HistoryService svc(dir);
  BOOST_REQUIRE(svc.Recover(a));
  BOOST_CHECK(!svc.NeedsRetry());

  VecAncestry b;
  b.ids = a.ids;
  b.ids.resize(6);
  for (uint64_t ht = 6; ht < 9; ++ht)
    b.ids.push_back(MkId(2, ht));
  b.fail_at = 7;
  BOOST_CHECK(!svc.OnReorg(b, 6));
  BOOST_CHECK(!svc.Degraded());
  BOOST_REQUIRE(svc.NeedsRetry());

  BOOST_CHECK(svc.Drive(a));
  BOOST_CHECK(!svc.NeedsRetry());
  BOOST_CHECK_EQUAL(svc.Count(), 10u);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(persist_failure_and_exception_go_degraded_then_recover) {
  {
    const sfs::path dir = FreshDir("specie-histsvc-degraded");
    VecAncestry a;
    a.FillBranch(1, 5);
    HistoryService svc(dir);
    BOOST_REQUIRE(svc.Recover(a));
    for (uint64_t ht = 5; ht < 7; ++ht)
      a.ids.push_back(MkId(1, ht));
    svc.StoreForTest().SetFailNextAppendForTest(true);
    BOOST_CHECK(!svc.OnConnect(a));
    BOOST_CHECK(svc.Degraded());
    BOOST_CHECK(svc.NeedsRetry());
    BOOST_CHECK(!svc.ServeProof(0));
    BOOST_REQUIRE(svc.Recover(a));
    BOOST_CHECK(!svc.Degraded());
    BOOST_CHECK_EQUAL(svc.Count(), 7u);
    sfs::remove_all(dir);
  }
  {
    const sfs::path dir = FreshDir("specie-histsvc-throw");
    VecAncestry a;
    a.FillBranch(1, 5);
    HistoryService svc(dir);
    BOOST_REQUIRE(svc.Recover(a));
    for (uint64_t ht = 5; ht < 7; ++ht)
      a.ids.push_back(MkId(1, ht));
    svc.StoreForTest().SetThrowNextAppendForTest(true);
    BOOST_CHECK_NO_THROW(BOOST_CHECK(!svc.OnConnect(a)));
    BOOST_CHECK(svc.Degraded());
    BOOST_CHECK(!svc.ServeProof(0));
    BOOST_REQUIRE(svc.Recover(a));
    BOOST_CHECK(!svc.Degraded());
    BOOST_CHECK_EQUAL(svc.Count(), 7u);
    sfs::remove_all(dir);
  }
}

BOOST_AUTO_TEST_CASE(serve_at_a_lagging_tip_binds_and_refuses_other_branches) {
  const sfs::path dir = FreshDir("specie-histsvc-aggtip");
  VecAncestry a;
  a.FillBranch(1, 16);
  HistoryService svc(dir);
  BOOST_REQUIRE(svc.Recover(a));

  const std::array<uint8_t, 32> tip10 = a.ids[9];
  const auto p = svc.ServeProofAtTip(3, 10, tip10);
  BOOST_REQUIRE(p);
  BOOST_CHECK_EQUAL(p->count, 10u);
  BOOST_CHECK(p->tip_id == tip10);
  BOOST_CHECK(p->hist_root == FrontierRoot(a.ids, 10));
  BOOST_CHECK(PathVerifies(a.ids, 10, 3, p->path));

  BOOST_CHECK(!svc.ServeProofAtTip(3, 10, MkId(2, 9)));
  BOOST_CHECK(!svc.ServeProofAtTip(3, 17, tip10));
  BOOST_CHECK(!svc.ServeProofAtTip(10, 10, tip10));
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(tip_identity_read_failure_does_not_mislabel_the_archive) {
  const sfs::path dir = FreshDir("specie-histsvc-tipfail");
  VecAncestry a;
  a.FillBranch(1, 6);
  HistoryService svc(dir);
  BOOST_REQUIRE(svc.Recover(a));
  const auto old_tip = a.ids[5];

  VecAncestry a8;
  a8.FillBranch(1, 8);
  a8.fail_index = 7;
  a8.fail_on_occurrence = 2;
  BOOST_CHECK(!svc.OnConnect(a8));
  BOOST_CHECK(!svc.Degraded());
  BOOST_CHECK_EQUAL(svc.Count(), 6u);
  const auto p = svc.ServeProof(0);
  BOOST_REQUIRE(p);
  BOOST_CHECK(p->tip_id == old_tip);
  BOOST_CHECK_EQUAL(p->count, 6u);

  VecAncestry ok8;
  ok8.FillBranch(1, 8);
  BOOST_REQUIRE(svc.OnConnect(ok8));
  const auto q = svc.ServeProof(0);
  BOOST_REQUIRE(q);
  BOOST_CHECK_EQUAL(q->count, 8u);
  BOOST_CHECK(q->tip_id == ok8.ids[7]);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(served_tip_id_round_trips_through_the_display_representation) {
  const uint256 u = uint256::FromHex("0011223344556677889900aabbccddeeff00112233445566778899aabbccddee").value();
  std::array<uint8_t, 32> raw{};
  std::memcpy(raw.data(), u.begin(), 32);

  uint256 t;
  std::memcpy(t.begin(), raw.data(), 32);
  const std::string display = t.ToString();
  BOOST_CHECK(uint256::FromHex(display).value() == u);

  const std::string internal_hex = HexStr(raw);
  BOOST_CHECK(internal_hex != display);
  BOOST_CHECK(uint256::FromHex(internal_hex).value() != u);
}

BOOST_AUTO_TEST_CASE(a_set_cancel_aborts_the_recovery_scan) {
  VecAncestry a;
  a.FillBranch(1, 16);

  {
    HistoryService svc(FreshDir("specie-hist-cancel-ok"));
    std::atomic<bool> cancel{false};
    BOOST_REQUIRE(svc.Recover(a, &cancel));
    BOOST_CHECK_EQUAL(svc.Count(), 16u);
  }
  {
    HistoryService svc(FreshDir("specie-hist-cancel-set"));
    std::atomic<bool> cancel{true};
    BOOST_CHECK_MESSAGE(!svc.Recover(a, &cancel),
                        "a set cancel must abort the recovery scan and fail the drive, not complete it");
    BOOST_CHECK_EQUAL(svc.Count(), 0u);
  }
}

BOOST_AUTO_TEST_CASE(serving_refuses_busy_instead_of_blocking_behind_a_drive) {
  using namespace std::chrono_literals;
  auto wait_flag = [](std::atomic<bool>& f, std::chrono::milliseconds budget) {
    const auto deadline = std::chrono::steady_clock::now() + budget;
    while (!f.load()) {
      if (std::chrono::steady_clock::now() > deadline)
        return false;
      std::this_thread::sleep_for(1ms);
    }
    return true;
  };

  const sfs::path dir = FreshDir("specie-histsvc-busy");
  VecAncestry a;
  a.FillBranch(1, 12);
  HistoryService svc(dir);
  BOOST_REQUIRE(svc.Recover(a));
  BOOST_REQUIRE(svc.ServeProof(0));

  std::atomic<bool> in_drive{false};
  std::atomic<bool> release{false};
  svc.SetDriveMidHookForTest([&] {
    in_drive = true;
    while (!release.load())
      std::this_thread::yield();
  });

  std::thread worker([&] { svc.Recover(a); });
  const bool drive_entered = wait_flag(in_drive, 5s);

  std::atomic<bool> sp_done{false}, spat_done{false};
  std::atomic<bool> sp_busy{false}, spat_busy{false};
  std::thread t_sp([&] {
    sp_busy = !svc.ServeProof(0).has_value();
    sp_done = true;
  });
  std::thread t_spat([&] {
    spat_busy = !svc.ServeProofAtTip(0, 12, a.ids[11]).has_value();
    spat_done = true;
  });
  const bool sp_completed = wait_flag(sp_done, 5s);
  const bool spat_completed = wait_flag(spat_done, 5s);

  release = true;
  worker.join();
  t_sp.join();
  t_spat.join();
  svc.SetDriveMidHookForTest(nullptr);

  BOOST_CHECK(drive_entered);
  BOOST_CHECK_MESSAGE(sp_completed, "ServeProof blocked behind the drive (regression)");
  BOOST_CHECK_MESSAGE(spat_completed, "ServeProofAtTip blocked behind the drive (regression)");
  BOOST_CHECK(sp_busy);
  BOOST_CHECK(spat_busy);
  BOOST_CHECK(!svc.Degraded());

  const auto p = svc.ServeProof(0);
  BOOST_REQUIRE(p);
  BOOST_CHECK_EQUAL(p->count, 12u);
  const auto q = svc.ServeProofAtTip(0, 12, a.ids[11]);
  BOOST_REQUIRE(q);
  BOOST_CHECK_EQUAL(q->count, 12u);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(recover_rejects_over_capacity_before_replaying) {
  struct CapAncestry : HistoryAncestry {
    mutable std::atomic<uint64_t> reads{0};
    uint64_t count = 0;
    uint64_t budget = 2;
    uint64_t Count() const override { return count; }
    bool IdAt(uint64_t, uint8_t out[32]) const override {
      if (reads.fetch_add(1) >= budget)
        return false;
      std::memset(out, 0, 32);
      return true;
    }
  };
  const sfs::path dir = FreshDir("specie-histsvc-overcap");
  HistoryService svc(dir);
  CapAncestry over;
  over.count = specie_core::HIST_MAX_HEIGHT + 2;
  BOOST_CHECK(!svc.Recover(over));
  BOOST_CHECK(svc.Degraded());
  BOOST_CHECK_MESSAGE(over.reads.load() == 1u,
                      "over-capacity Recover must reject before replaying ids; reads=" << over.reads.load());
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(root_at_count_matches_pinned_roots_and_refuses_outside_the_window) {
  const UniValue j = LoadKats();
  const UniValue& ids = j["leaf_ids"];
  const UniValue& steps = j["steps"];
  const UniValue& receipts = j["receipts"];
  BOOST_REQUIRE_EQUAL(ids.size(), 40u);

  const sfs::path dir = FreshDir("specie-histsvc-kat");
  VecAncestry a;
  for (size_t k = 0; k < ids.size(); ++k)
    a.ids.push_back(KatId(ids[k].get_str()));
  HistoryService svc(dir);
  BOOST_REQUIRE(svc.Recover(a));
  BOOST_REQUIRE_EQUAL(svc.Count(), 40u);

  for (uint64_t n = 1; n <= 40; ++n) {
    const auto r = svc.RootAtCount(n, a.ids[n - 1]);
    BOOST_REQUIRE_MESSAGE(r, "root at count " << n << " is served");
    BOOST_CHECK_MESSAGE(*r == KatWord(steps[n - 1]["root"].get_str()), "pinned root at count " << n);
    if (n >= 2)
      BOOST_CHECK_MESSAGE(!svc.RootAtCount(n, a.ids[n - 2]),
                          "count " << n << " with the previous block's id is refused");
  }
  BOOST_CHECK_MESSAGE(!svc.RootAtCount(0, a.ids[0]), "count 0 is refused");
  BOOST_CHECK_MESSAGE(!svc.RootAtCount(41, a.ids[39]), "a count beyond the archive is refused");

  for (size_t i = 0; i < receipts.size(); ++i) {
    const UniValue& kr = receipts[i];
    const uint64_t n = std::stoull(kr["against_count"].getValStr());
    const uint64_t ht = std::stoull(kr["height"].getValStr());
    const auto p = svc.ServeProofAtTip(ht, n, a.ids[n - 1]);
    BOOST_REQUIRE_MESSAGE(p, "receipt " << i << " is served");
    BOOST_CHECK(p->hist_root == KatWord(steps[n - 1]["root"].get_str()));
    const UniValue& kp = kr["path"];
    BOOST_REQUIRE_EQUAL(p->path.size(), kp.size());
    for (size_t l = 0; l < kp.size(); ++l)
      BOOST_CHECK_MESSAGE(p->path[l] == KatWord(kp[l].get_str()), "receipt " << i << " sibling " << l);
  }
  const auto tip = svc.ServeProof(39);
  BOOST_REQUIRE(tip);
  BOOST_CHECK(tip->hist_root == KatWord(steps[39]["root"].get_str()));
  BOOST_CHECK(tip->path.size() == 3u);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(drive_follows_reorgs_across_a_restart) {
  const sfs::path dir = FreshDir("specie-histsvc-drive-reorg");
  VecAncestry a;
  a.FillBranch(1, 10);
  VecAncestry b;
  b.ids.assign(a.ids.begin(), a.ids.begin() + 6);
  for (uint64_t ht = 6; ht < 9; ++ht)
    b.ids.push_back(MkId(2, ht));
  {
    HistoryService svc(dir);
    BOOST_REQUIRE(svc.Drive(a));
    BOOST_CHECK_EQUAL(svc.Count(), 10u);
    BOOST_REQUIRE(svc.Drive(b));
    BOOST_CHECK_EQUAL(svc.Count(), 9u);
    const auto p = svc.ServeProof(7);
    BOOST_REQUIRE(p);
    BOOST_CHECK(p->tip_id == b.ids[8]);
    BOOST_CHECK(p->hist_root == FrontierRoot(b.ids, 9));
    BOOST_CHECK(PathVerifies(b.ids, 9, 7, p->path));
    BOOST_CHECK_MESSAGE(!svc.RootAtCount(10, a.ids[9]), "the abandoned tip is no longer served");
    BOOST_CHECK(svc.RootAtCount(6, a.ids[5]) && *svc.RootAtCount(6, a.ids[5]) == FrontierRoot(a.ids, 6));
  }
  for (uint64_t ht = 9; ht < 12; ++ht)
    b.ids.push_back(MkId(2, ht));
  {
    HistoryService svc(dir);
    BOOST_CHECK_EQUAL(svc.Count(), 0u);
    BOOST_REQUIRE(svc.Drive(b));
    BOOST_CHECK_EQUAL(svc.Count(), 12u);
    BOOST_CHECK(svc.ServeProof(0)->hist_root == FrontierRoot(b.ids, 12));
    BOOST_CHECK_EQUAL(svc.StoreForTest().Generation(), 2u);

    VecAncestry c;
    c.ids.assign(b.ids.begin(), b.ids.begin() + 7);
    for (uint64_t ht = 7; ht < 13; ++ht)
      c.ids.push_back(MkId(3, ht));
    BOOST_REQUIRE(svc.Drive(c));
    BOOST_CHECK_EQUAL(svc.Count(), 13u);
    const auto q = svc.ServeProof(7);
    BOOST_REQUIRE(q);
    BOOST_CHECK(q->tip_id == c.ids[12]);
    BOOST_CHECK(q->hist_root == FrontierRoot(c.ids, 13));
    BOOST_CHECK(PathVerifies(c.ids, 13, 7, q->path));
    BOOST_CHECK(!svc.NeedsRetry());
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
