// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the fold producer state machine (node/specs/FOLD-PRODUCER-STATE-MACHINE.md, section 5)
// as pure logic over a mock ProducerEnv and a mock FOLD reply. It pins these invariants: folds
// run sequentially at height coverage+1; a relayed aggregate is adopted rather than re-folded;
// a transient failure re-issues the same FOLD without re-assembling; a bundle-decode failure
// reconciles or stalls; the durable write happens before coverage advances. It also checks
// that the driver never spins on persistent failures and never condemns a block.

#include <consensus/fold/producer_driver.hpp>
#include <consensus/fold/stateless_fold.hpp>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <functional>
#include <map>
#include <set>
#include <thread>
#include <vector>

using namespace specie::consensus::fold;

namespace {

struct MockEnv : ProducerEnv {
  int64_t target = 0;
  std::set<int64_t> covered;
  std::map<int64_t, int> commit_fail;
  std::set<int64_t> stale_once;
  std::set<int64_t> assembled_once;
  std::set<int64_t> stale_forever;
  bool stale_always = false;
  std::set<int64_t> prev_hole;
  bool reconcile_ok = true;
  bool cancel_requested = false;
  // Per-height counts of leading stale assembles and leading empty prev_agg replies.
  std::map<int64_t, int> stale_n;
  std::map<int64_t, int> hole_n;
  // A commit at these heights succeeds but lands on an orphaned branch, so coverage does not extend.
  std::set<int64_t> orphan_once;
  std::map<int64_t, std::vector<uint8_t>> committed_agg;
  std::vector<std::pair<int64_t, int64_t>> prove_samples;
  std::function<void(int64_t)> on_assemble;

  int64_t Cov() override {
    int64_t h = 0;
    while (covered.count(h + 1))
      ++h;
    return h;
  }
  int64_t Target() override { return target; }
  bool Assemble(int64_t H,
                std::vector<uint8_t>& block_wire,
                std::vector<uint8_t>& witness_bundle,
                std::vector<uint8_t>& prev_agg) override {
    if (on_assemble)
      on_assemble(H);
    if (stale_always || stale_forever.count(H))
      return false;
    if (auto it = stale_n.find(H); it != stale_n.end() && it->second > 0) {
      --it->second;
      return false;
    }
    if (stale_once.count(H) && !assembled_once.count(H)) {
      assembled_once.insert(H);
      return false;
    }
    block_wire = {static_cast<uint8_t>(H)};
    witness_bundle = {static_cast<uint8_t>(H), 0xBB};
    prev_agg.clear();
    if (auto it = hole_n.find(H); it != hole_n.end() && it->second > 0) {
      --it->second;
      return true;
    }
    if (H > 1 && !prev_hole.count(H)) {
      auto c = committed_agg.find(H - 1);
      if (c != committed_agg.end())
        prev_agg = c->second;
      else
        prev_agg.push_back(static_cast<uint8_t>(H - 1));
    }
    return true;
  }
  bool Commit(int64_t H, std::span<const uint8_t>, const std::vector<uint8_t>& agg) override {
    auto it = commit_fail.find(H);
    if (it != commit_fail.end() && it->second > 0) {
      --it->second;
      return false;
    }
    if (orphan_once.erase(H))
      return true;
    committed_agg[H] = agg;
    covered.insert(H);
    return true;
  }
  bool Reconcile(int64_t) override { return reconcile_ok; }
  bool Cancelled() override { return cancel_requested; }
  void NoteProveSample(int64_t H, int64_t ms) override { prove_samples.push_back({H, ms}); }
};

struct MockFold : IStatelessFold {
  std::vector<int32_t> rc_script;
  size_t call = 0;
  std::function<void(int64_t)> on_fold;
  bool always_transient = false;
  std::chrono::microseconds per_call_delay{0};
  struct Call {
    std::vector<uint8_t> prev_agg, block_wire, bundle, out_agg;
  };
  std::vector<Call> calls;
  int32_t Fold(std::span<const uint8_t> prev_agg,
               std::span<const uint8_t> block_wire,
               std::span<const uint8_t> bundle,
               std::vector<uint8_t>& out_agg) override {
    if (per_call_delay.count() > 0)
      std::this_thread::sleep_for(per_call_delay);
    const int32_t rc = always_transient ? kFoldTransient : (call < rc_script.size()) ? rc_script[call] : kFoldSuccess;
    ++call;
    out_agg = {0xA9, static_cast<uint8_t>(call)};
    calls.push_back({{prev_agg.begin(), prev_agg.end()},
                     {block_wire.begin(), block_wire.end()},
                     {bundle.begin(), bundle.end()},
                     out_agg});
    if (on_fold)
      on_fold(block_wire.empty() ? 0 : static_cast<int64_t>(block_wire[0]));
    return rc;
  }
};

}

BOOST_AUTO_TEST_SUITE(producer_driver)

BOOST_AUTO_TEST_CASE(cancellation_during_a_proof_prevents_the_next) {
  MockEnv env;
  env.target = 5;
  MockFold fold;
  fold.on_fold = [&env](int64_t h) {
    if (h == 1)
      env.cancel_requested = true;
  };
  DriveTrace t;
  BOOST_CHECK(DriveToTarget(env, fold, t) == DriveResult::Cancelled);
  BOOST_CHECK_MESSAGE((t.folded == std::vector<int64_t>{1}), "only proof 1 was folded; proof 2 never started");
  BOOST_CHECK((t.committed == std::vector<int64_t>{1}));
  BOOST_CHECK_MESSAGE((t.assembled == std::vector<int64_t>{1}), "block 2 was never assembled after the cancel");
  BOOST_CHECK_EQUAL(env.Cov(), 1);
}

BOOST_AUTO_TEST_CASE(cancellation_during_a_transient_retry_stops_without_committing) {
  MockEnv env;
  env.target = 1;
  MockFold fold;
  fold.always_transient = true;
  fold.on_fold = [&env](int64_t) { env.cancel_requested = true; };
  DriveTrace t;
  BOOST_CHECK(DriveToTarget(env, fold, t) == DriveResult::Cancelled);
  BOOST_CHECK_MESSAGE(fold.call == 1u, "the retry checked the cancel before re-issuing the FOLD");
  BOOST_CHECK(t.committed.empty());
  BOOST_CHECK(env.prove_samples.empty());
  BOOST_CHECK_EQUAL(env.Cov(), 0);
}

BOOST_AUTO_TEST_CASE(folds_and_commits_to_target) {
  MockEnv env;
  env.target = 3;
  MockFold fold;
  DriveTrace t;
  BOOST_REQUIRE(DriveToTarget(env, fold, t) == DriveResult::ReachedTarget);
  BOOST_CHECK((t.folded == std::vector<int64_t>{1, 2, 3}));
  BOOST_CHECK((t.committed == std::vector<int64_t>{1, 2, 3}));
  BOOST_CHECK((t.assembled == std::vector<int64_t>{1, 2, 3}));
  BOOST_CHECK_EQUAL(env.Cov(), 3);
  BOOST_REQUIRE_EQUAL(env.prove_samples.size(), t.committed.size());
  BOOST_REQUIRE_EQUAL(t.committed_ms.size(), t.committed.size());
  for (size_t i = 0; i < t.committed.size(); ++i) {
    BOOST_CHECK_EQUAL(env.prove_samples[i].first, t.committed[i]);
    BOOST_CHECK_EQUAL(env.prove_samples[i].second, t.committed_ms[i]);
  }
}

// Each FOLD gets block H's own wire and bundle and the aggregate committed at H-1; each commit
// stores that FOLD's output.
BOOST_AUTO_TEST_CASE(fold_inputs_chain_the_previous_aggregate_and_commit_the_fold_output) {
  MockEnv env;
  env.target = 3;
  MockFold fold;
  DriveTrace t;
  BOOST_REQUIRE(DriveToTarget(env, fold, t) == DriveResult::ReachedTarget);
  BOOST_REQUIRE_EQUAL(fold.calls.size(), 3u);
  for (int64_t H = 1; H <= 3; ++H) {
    const auto& c = fold.calls[static_cast<size_t>(H - 1)];
    BOOST_CHECK_MESSAGE((c.block_wire == std::vector<uint8_t>{static_cast<uint8_t>(H)}), "H=" << H << " wire");
    BOOST_CHECK_MESSAGE((c.bundle == std::vector<uint8_t>{static_cast<uint8_t>(H), 0xBB}), "H=" << H << " bundle");
    if (H == 1)
      BOOST_CHECK_MESSAGE(c.prev_agg.empty(), "height 1 folds from genesis");
    else
      BOOST_CHECK_MESSAGE(c.prev_agg == env.committed_agg.at(H - 1), "H=" << H << " folds onto the H-1 aggregate");
    BOOST_CHECK_MESSAGE(env.committed_agg.at(H) == c.out_agg, "H=" << H << " commits its own fold output");
  }
  BOOST_CHECK((env.committed_agg.at(1) == std::vector<uint8_t>{0xA9, 1}));
  BOOST_CHECK((fold.calls[1].prev_agg == std::vector<uint8_t>{0xA9, 1}));
  BOOST_CHECK((fold.calls[2].prev_agg == std::vector<uint8_t>{0xA9, 2}));
}

BOOST_AUTO_TEST_CASE(relayed_tail_absorbed_not_refolded) {
  MockEnv env;
  env.target = 4;
  env.covered = {3, 4};
  MockFold fold;
  DriveTrace t;
  BOOST_REQUIRE(DriveToTarget(env, fold, t) == DriveResult::ReachedTarget);
  BOOST_CHECK((t.folded == std::vector<int64_t>{1, 2}));
  BOOST_CHECK((t.committed == std::vector<int64_t>{1, 2}));
  BOOST_CHECK_EQUAL(fold.call, 2u);
  BOOST_CHECK_EQUAL(env.Cov(), 4);
}

BOOST_AUTO_TEST_CASE(reorg_readopts_relayed_coverage_without_refolding) {
  MockEnv env;
  env.target = 3;
  MockFold fold;
  DriveTrace t1;
  BOOST_REQUIRE(DriveToTarget(env, fold, t1) == DriveResult::ReachedTarget);
  BOOST_CHECK((t1.folded == std::vector<int64_t>{1, 2, 3}));
  const size_t folds_on_B = fold.call;
  BOOST_CHECK_EQUAL(folds_on_B, 3u);

  env.covered = {1, 2, 3};
  env.target = 5;
  DriveTrace t2;
  BOOST_REQUIRE(DriveToTarget(env, fold, t2) == DriveResult::ReachedTarget);
  BOOST_CHECK((t2.folded == std::vector<int64_t>{4, 5}));
  BOOST_CHECK_EQUAL(fold.call - folds_on_B, 2u);
  BOOST_CHECK_EQUAL(env.Cov(), 5);
}

// The tip moves up during the fold of height 1; the driver keeps going to the new target.
BOOST_AUTO_TEST_CASE(target_raised_during_a_fold_is_driven_to) {
  MockEnv env;
  env.target = 1;
  MockFold fold;
  fold.on_fold = [&](int64_t h) {
    if (h == 1)
      env.target = 5;
  };
  DriveTrace t;
  const DriveResult r = DriveToTarget(env, fold, t);
  BOOST_CHECK(r == DriveResult::ReachedTarget);
  BOOST_CHECK(std::find(t.committed.begin(), t.committed.end(), int64_t{1}) != t.committed.end());
  BOOST_CHECK_EQUAL(t.folded.front(), 1);
  BOOST_CHECK_EQUAL(env.Cov(), 5);
  const size_t folds_before = fold.call;
  DriveTrace t2;
  BOOST_REQUIRE(DriveToTarget(env, fold, t2) == DriveResult::ReachedTarget);
  BOOST_CHECK(t2.folded.empty());
  BOOST_CHECK_EQUAL(fold.call, folds_before);
}

// A reorg during the fold of height 3 drops coverage to 1 and orphans the in-flight commit. The
// driver re-derives H from Cov() and re-folds 2 and 3 on the new branch; it keeps no cursor.
BOOST_AUTO_TEST_CASE(reorg_below_coverage_refolds_from_the_new_coverage) {
  MockEnv env;
  env.target = 4;
  MockFold fold;
  bool reorged = false;
  fold.on_fold = [&](int64_t h) {
    if (h == 3 && !reorged) {
      reorged = true;
      env.covered = {1};
      env.orphan_once = {3};
    }
  };
  DriveTrace t;
  BOOST_REQUIRE(DriveToTarget(env, fold, t) == DriveResult::ReachedTarget);
  BOOST_CHECK(reorged);
  BOOST_CHECK((t.assembled == std::vector<int64_t>{1, 2, 3, 2, 3, 4}));
  BOOST_CHECK((t.folded == std::vector<int64_t>{1, 2, 3, 2, 3, 4}));
  BOOST_CHECK_EQUAL(env.Cov(), 4);
}

BOOST_AUTO_TEST_CASE(transient_reissues_same_without_reassembling) {
  MockEnv env;
  env.target = 1;
  MockFold fold;
  fold.rc_script = {kFoldTransient, kFoldSuccess};
  DriveTrace t;
  BOOST_REQUIRE(DriveToTarget(env, fold, t) == DriveResult::ReachedTarget);
  BOOST_CHECK((t.folded == std::vector<int64_t>{1, 1}));
  BOOST_CHECK((t.assembled == std::vector<int64_t>{1}));
  BOOST_CHECK((t.committed == std::vector<int64_t>{1}));
}

BOOST_AUTO_TEST_CASE(bundle_stale_reassembles_before_folding) {
  MockEnv env;
  env.target = 1;
  env.stale_once = {1};
  MockFold fold;
  DriveTrace t;
  BOOST_REQUIRE(DriveToTarget(env, fold, t) == DriveResult::ReachedTarget);
  BOOST_CHECK((t.assembled == std::vector<int64_t>{1, 1}));
  BOOST_CHECK((t.folded == std::vector<int64_t>{1}));
  BOOST_CHECK_EQUAL(fold.call, 1u);
}

BOOST_AUTO_TEST_CASE(bundle_decode_reconciles_and_reassembles) {
  MockEnv env;
  env.target = 1;
  MockFold fold;
  fold.rc_script = {kFoldBundleDecode, kFoldSuccess};
  DriveTrace t;
  BOOST_REQUIRE(DriveToTarget(env, fold, t) == DriveResult::ReachedTarget);
  BOOST_CHECK((t.folded == std::vector<int64_t>{1, 1}));
  BOOST_CHECK((t.assembled == std::vector<int64_t>{1, 1}));
  BOOST_CHECK((t.committed == std::vector<int64_t>{1}));
}

BOOST_AUTO_TEST_CASE(bundle_decode_unreconcilable_stalls) {
  MockEnv env;
  env.target = 1;
  env.reconcile_ok = false;
  MockFold fold;
  fold.rc_script = {kFoldBundleDecode};
  DriveTrace t;
  BOOST_CHECK(DriveToTarget(env, fold, t) == DriveResult::Stalled);
  BOOST_CHECK(t.committed.empty());
  BOOST_CHECK_EQUAL(env.Cov(), 0);
}

BOOST_AUTO_TEST_CASE(permanent_halts_without_advancing) {
  MockEnv env;
  env.target = 1;
  MockFold fold;
  fold.rc_script = {5};
  DriveTrace t;
  BOOST_CHECK(DriveToTarget(env, fold, t) == DriveResult::Halted);
  BOOST_CHECK(t.committed.empty());
  BOOST_CHECK_EQUAL(env.Cov(), 0);
}

BOOST_AUTO_TEST_CASE(commit_retries_then_recovers) {
  MockEnv env;
  env.target = 1;
  env.commit_fail[1] = 2;
  MockFold fold;
  DriveTrace t;
  BOOST_REQUIRE(DriveToTarget(env, fold, t) == DriveResult::ReachedTarget);
  BOOST_CHECK((t.committed == std::vector<int64_t>{1}));
  BOOST_CHECK_EQUAL(env.Cov(), 1);
}

BOOST_AUTO_TEST_CASE(persistent_bundle_stale_yields_not_spins) {
  MockEnv env;
  env.target = 1;
  env.stale_always = true;
  MockFold fold;
  DriveTrace t;
  BOOST_CHECK(DriveToTarget(env, fold, t, 8) == DriveResult::Yielded);
  BOOST_CHECK(t.folded.empty());
  BOOST_CHECK(t.committed.empty());
  BOOST_CHECK_EQUAL(env.Cov(), 0);
}

BOOST_AUTO_TEST_CASE(wedged_daemon_transient_bounded_by_elapsed_not_count) {
  MockEnv env;
  env.target = 1;
  MockFold fold;
  fold.always_transient = true;
  fold.per_call_delay = std::chrono::milliseconds(2);
  DriveTrace t;
  const auto budget = std::chrono::milliseconds(40);
  const auto t0 = std::chrono::steady_clock::now();
  const DriveResult r = DriveToTarget(env, fold, t, 700, budget);
  const auto elapsed = std::chrono::steady_clock::now() - t0;
  BOOST_CHECK(r == DriveResult::SystemError);
  BOOST_CHECK(t.committed.empty());
  BOOST_CHECK_EQUAL(env.Cov(), 0);
  BOOST_CHECK_MESSAGE(fold.call < 350u,
                      "transient loop bailed on elapsed time, not the count bound (" << fold.call << " folds)");
  BOOST_CHECK_MESSAGE(elapsed < std::chrono::seconds(1), "DriveToTarget returned in bounded wall-clock");
}

BOOST_AUTO_TEST_CASE(same_height_reassembly_does_not_renew_budget) {
  MockEnv env;
  env.target = 1;
  env.reconcile_ok = true;
  MockFold fold;
  fold.rc_script.assign(700, kFoldBundleDecode);
  fold.per_call_delay = std::chrono::milliseconds(2);
  DriveTrace t;
  const auto budget = std::chrono::milliseconds(40);
  const auto t0 = std::chrono::steady_clock::now();
  const DriveResult r = DriveToTarget(env, fold, t, 1000, budget);
  const auto elapsed = std::chrono::steady_clock::now() - t0;
  BOOST_CHECK(r == DriveResult::SystemError);
  BOOST_CHECK(t.committed.empty());
  BOOST_CHECK_EQUAL(env.Cov(), 0);
  BOOST_CHECK_MESSAGE(t.assembled.size() > 1,
                      "the scenario exercised same-height reassembly (" << t.assembled.size() << " assembles)");
  BOOST_CHECK_MESSAGE(fold.call < 350u, "budget held across Reconcile re-assembly (" << fold.call << " folds)");
  BOOST_CHECK_MESSAGE(elapsed < std::chrono::seconds(1), "bounded wall-clock despite repeated reassembly");
}

BOOST_AUTO_TEST_CASE(zero_budget_preserves_count_only_behaviour) {
  MockEnv env;
  env.target = 1;
  MockFold fold;
  fold.always_transient = true;
  DriveTrace t;
  BOOST_CHECK(DriveToTarget(env, fold, t, 8) == DriveResult::SystemError);
  BOOST_CHECK_EQUAL(fold.call, 9u);
  BOOST_CHECK_EQUAL(env.Cov(), 0);
}

BOOST_AUTO_TEST_CASE(missing_prev_agg_never_folds_onto_empty) {
  MockEnv env;
  env.target = 3;
  env.covered = {1};
  env.prev_hole = {3};
  MockFold fold;
  DriveTrace t;
  BOOST_CHECK(DriveToTarget(env, fold, t, 8) == DriveResult::Yielded);
  BOOST_CHECK((t.folded == std::vector<int64_t>{2}));
  BOOST_CHECK((t.committed == std::vector<int64_t>{2}));
}

BOOST_AUTO_TEST_CASE(commit_persistent_failure_is_system_error) {
  MockEnv env;
  env.target = 1;
  env.commit_fail[1] = 1000000;
  MockFold fold;
  DriveTrace t;
  BOOST_CHECK(DriveToTarget(env, fold, t, 8) == DriveResult::SystemError);
  BOOST_CHECK(t.committed.empty());
  BOOST_CHECK_EQUAL(env.Cov(), 0);
}

// The retry deadline is taken before Assemble. A slow Assemble that exhausts it must not stop the
// first FOLD attempt of each height; target 2 checks the guarantee is renewed per height.
BOOST_AUTO_TEST_CASE(slow_assemble_past_the_budget_still_gets_one_fold_per_height) {
  MockEnv env;
  env.target = 2;
  const auto budget = std::chrono::milliseconds(5);
  env.on_assemble = [&](int64_t) { std::this_thread::sleep_for(budget * 4); };
  MockFold fold;
  DriveTrace t;
  BOOST_CHECK(DriveToTarget(env, fold, t, 8, budget) == DriveResult::ReachedTarget);
  BOOST_CHECK((t.folded == std::vector<int64_t>{1, 2}));
  BOOST_CHECK((t.committed == std::vector<int64_t>{1, 2}));
}

// Each height sees max_reissue stale assembles, then max_reissue empty prev_agg replies. Neither
// streak exceeds the bound within a height, so the drive only completes if both reset per height.
BOOST_AUTO_TEST_CASE(stale_and_regress_streaks_reset_across_heights) {
  const int k = 3;
  {
    MockEnv env;
    env.target = 3;
    env.stale_n = {{1, k}, {2, k}, {3, k}};
    MockFold fold;
    DriveTrace t;
    BOOST_CHECK(DriveToTarget(env, fold, t, k) == DriveResult::ReachedTarget);
    BOOST_CHECK((t.committed == std::vector<int64_t>{1, 2, 3}));
  }
  {
    MockEnv env;
    env.target = 3;
    env.hole_n = {{2, k}, {3, k}};
    MockFold fold;
    DriveTrace t;
    BOOST_CHECK(DriveToTarget(env, fold, t, k) == DriveResult::ReachedTarget);
    BOOST_CHECK((t.committed == std::vector<int64_t>{1, 2, 3}));
  }
  {
    MockEnv env;
    env.target = 1;
    env.stale_n = {{1, k + 1}};
    MockFold fold;
    DriveTrace t;
    BOOST_CHECK_MESSAGE(DriveToTarget(env, fold, t, k) == DriveResult::Yielded,
                        "control: k+1 stale assembles at one height exceed the bound");
  }
  {
    MockEnv env;
    env.target = 2;
    env.covered = {1};
    env.hole_n = {{2, k + 1}};
    MockFold fold;
    DriveTrace t;
    BOOST_CHECK_MESSAGE(DriveToTarget(env, fold, t, k) == DriveResult::Yielded,
                        "control: k+1 empty prev_agg replies at one height exceed the bound");
  }
}

namespace {
struct Row {
  const char* name;
  std::function<void(MockEnv&, MockFold&)> setup;
  DriveResult expect;
  int64_t expect_cov;
  std::vector<int64_t> expect_committed;
  int max_reissue = 1000;
};
bool Contains(const std::vector<int64_t>& v, int64_t x) {
  return std::find(v.begin(), v.end(), x) != v.end();
}
bool Subset(const std::vector<int64_t>& a, const std::vector<int64_t>& b) {
  for (int64_t x : a)
    if (!Contains(b, x))
      return false;
  return true;
}
}

BOOST_AUTO_TEST_CASE(transition_x_input_availability_matrix) {
  const std::vector<Row> rows = {
      {"reach/clean", [](MockEnv& e, MockFold&) { e.target = 3; }, DriveResult::ReachedTarget, 3, {1, 2, 3}},
      {"reach/adopt-tail",
       [](MockEnv& e, MockFold&) {
         e.target = 4;
         e.covered = {3, 4};
       },
       DriveResult::ReachedTarget,
       4,
       {1, 2}},
      {"reach/transient-then-success",
       [](MockEnv& e, MockFold& f) {
         e.target = 1;
         f.rc_script = {kFoldTransient, kFoldSuccess};
       },
       DriveResult::ReachedTarget,
       1,
       {1}},
      {"reach/transient-mid-chain",
       [](MockEnv& e, MockFold& f) {
         e.target = 2;
         f.rc_script = {kFoldSuccess, kFoldTransient, kFoldSuccess};
       },
       DriveResult::ReachedTarget,
       2,
       {1, 2}},
      {"reach/bundledecode-reconcile-ok",
       [](MockEnv& e, MockFold& f) {
         e.target = 1;
         f.rc_script = {kFoldBundleDecode, kFoldSuccess};
       },
       DriveResult::ReachedTarget,
       1,
       {1}},
      {"reach/stale-once-then-success",
       [](MockEnv& e, MockFold&) {
         e.target = 1;
         e.stale_once = {1};
       },
       DriveResult::ReachedTarget,
       1,
       {1}},
      {"reach/stale+transient-same-H",
       [](MockEnv& e, MockFold& f) {
         e.target = 1;
         e.stale_once = {1};
         f.rc_script = {kFoldTransient, kFoldSuccess};
       },
       DriveResult::ReachedTarget,
       1,
       {1}},
      {"reach/commit-retry-recovers",
       [](MockEnv& e, MockFold&) {
         e.target = 1;
         e.commit_fail[1] = 2;
       },
       DriveResult::ReachedTarget,
       1,
       {1}},

      {"halt/permanent-1",
       [](MockEnv& e, MockFold& f) {
         e.target = 1;
         f.rc_script = {5};
       },
       DriveResult::Halted,
       0,
       {}},
      {"halt/permanent-mid-chain",
       [](MockEnv& e, MockFold& f) {
         e.target = 2;
         f.rc_script = {kFoldSuccess, 5};
       },
       DriveResult::Halted,
       1,
       {1}},

      {"stall/reconcile-fail-1",
       [](MockEnv& e, MockFold& f) {
         e.target = 1;
         e.reconcile_ok = false;
         f.rc_script = {kFoldBundleDecode};
       },
       DriveResult::Stalled,
       0,
       {}},
      {"stall/reconcile-fail-mid-chain",
       [](MockEnv& e, MockFold& f) {
         e.target = 2;
         e.reconcile_ok = false;
         f.rc_script = {kFoldSuccess, kFoldBundleDecode};
       },
       DriveResult::Stalled,
       1,
       {1}},

      {"yield/stale-persistent-1",
       [](MockEnv& e, MockFold&) {
         e.target = 1;
         e.stale_always = true;
       },
       DriveResult::Yielded,
       0,
       {},
       8},
      {"yield/stale-persistent-mid-chain",
       [](MockEnv& e, MockFold&) {
         e.target = 2;
         e.stale_forever = {2};
       },
       DriveResult::Yielded,
       1,
       {1},
       8},
      {"yield/prev-agg-hole-at-target",
       [](MockEnv& e, MockFold&) {
         e.target = 2;
         e.covered = {1};
         e.prev_hole = {2};
       },
       DriveResult::Yielded,
       1,
       {},
       8},

      {"syserr/commit-persistent-1",
       [](MockEnv& e, MockFold&) {
         e.target = 1;
         e.commit_fail[1] = 1000000;
       },
       DriveResult::SystemError,
       0,
       {},
       8},
      {"syserr/commit-persistent-mid",
       [](MockEnv& e, MockFold&) {
         e.target = 2;
         e.commit_fail[2] = 1000000;
       },
       DriveResult::SystemError,
       1,
       {1},
       8},
      {"syserr/transient-persistent",
       [](MockEnv& e, MockFold& f) {
         e.target = 1;
         f.rc_script = std::vector<int32_t>(50, kFoldTransient);
       },
       DriveResult::SystemError,
       0,
       {},
       8},
  };

  std::set<DriveResult> seen;
  for (const auto& r : rows) {
    MockEnv env;
    MockFold fold;
    DriveTrace t;
    r.setup(env, fold);
    const DriveResult got = DriveToTarget(env, fold, t, r.max_reissue);
    seen.insert(got);

    BOOST_CHECK_MESSAGE(got == r.expect, r.name << ": DriveResult mismatch");
    BOOST_CHECK_MESSAGE(env.Cov() == r.expect_cov,
                        r.name << ": cov mismatch (" << env.Cov() << " != " << r.expect_cov << ")");
    BOOST_CHECK_MESSAGE(t.committed == r.expect_committed, r.name << ": committed set mismatch");

    BOOST_CHECK_MESSAGE(Subset(t.committed, t.folded), r.name << ": committed a height that was never folded");
    BOOST_CHECK_MESSAGE(Subset(t.folded, t.assembled), r.name << ": folded a height that was never assembled (7b)");
    for (int64_t H : env.prev_hole)
      BOOST_CHECK_MESSAGE(!(H > 1 && Contains(t.folded, H)), r.name << ": folded a prev_agg-hole height onto empty");
  }

  BOOST_CHECK(seen.count(DriveResult::ReachedTarget));
  BOOST_CHECK(seen.count(DriveResult::Halted));
  BOOST_CHECK(seen.count(DriveResult::Stalled));
  BOOST_CHECK(seen.count(DriveResult::Yielded));
  BOOST_CHECK(seen.count(DriveResult::SystemError));
}

BOOST_AUTO_TEST_SUITE_END()
