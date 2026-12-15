// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the off-cs_main history drive worker (node/history_worker.hpp) over a real HistoryService
// and HistoryService::Drive. No producer thread runs, so the worker also stands in for a validator
// without -prove, which drives on its own.
// It covers convergence through recover, connect and reorg, coalescing of rapid targets including
// reorgs, retry after failure or storage exception, interruptible backoff on Stop, the persistent-
// fault cooldown, and shutdown while work is pending.

#include <node/history_worker.hpp>
#include <node/history_service.hpp>
#include <consensus/history_w24.hpp>

#include <boost/test/unit_test.hpp>

#include <array>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <memory>
#include <stdexcept>
#include <mutex>
#include <thread>
#include <vector>

using specie::node::HistoryWorker;
using specie::node::HistoryService;
using specie::node::HistoryAncestry;
using specie::node::DriveResult;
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
  uint64_t Count() const override { return ids.size(); }
  bool IdAt(uint64_t h, uint8_t out[32]) const override {
    if (h >= ids.size())
      return false;
    std::memcpy(out, ids[static_cast<size_t>(h)].data(), 32);
    return true;
  }
};
std::shared_ptr<VecAncestry> Branch(uint64_t branch, uint64_t n) {
  auto a = std::make_shared<VecAncestry>();
  for (uint64_t h = 0; h < n; ++h)
    a->ids.push_back(MkId(branch, h));
  return a;
}
std::shared_ptr<VecAncestry> Reorg(const VecAncestry& base, uint64_t fork, uint64_t branch, uint64_t n) {
  auto a = std::make_shared<VecAncestry>();
  for (uint64_t h = 0; h < fork; ++h)
    a->ids.push_back(base.ids[static_cast<size_t>(h)]);
  for (uint64_t h = fork; h < n; ++h)
    a->ids.push_back(MkId(branch, h));
  return a;
}
W12 FrontierRoot(const std::vector<std::array<uint8_t, 32>>& ids, uint64_t count) {
  HistFrontier f;
  for (uint64_t h = 0; h < count; ++h) {
    W12 leaf{};
    specie_core::hist_leaf(ids[h].data(), leaf.data());
    f.append(leaf.data());
  }
  return f.root();
}
sfs::path FreshDir(const char* name) {
  const sfs::path d = sfs::temp_directory_path() / name;
  sfs::remove_all(d);
  return d;
}

struct NodeSim {
  HistoryService& svc;
  std::mutex mu;
  std::shared_ptr<const VecAncestry> latest;
  void Capture(std::shared_ptr<const VecAncestry> a) {
    std::lock_guard<std::mutex> lk(mu);
    latest = std::move(a);
  }
  DriveResult DriveOnce() {
    std::shared_ptr<const VecAncestry> a;
    {
      std::lock_guard<std::mutex> lk(mu);
      a = latest;
    }
    if (!a)
      return DriveResult::Applied;
    if (svc.Drive(*a))
      return DriveResult::Applied;
    return svc.Degraded() ? DriveResult::RecoveryFault : DriveResult::Transient;
  }
};

struct BlockingAncestry : HistoryAncestry {
  std::vector<std::array<uint8_t, 32>> ids;
  uint64_t block_at = 0;
  std::atomic<bool> reached{false};
  mutable std::atomic<uint64_t> reads{0};
  mutable std::mutex mu;
  mutable std::condition_variable cv;
  mutable bool released = false;
  uint64_t Count() const override { return ids.size(); }
  bool IdAt(uint64_t h, uint8_t out[32]) const override {
    reads.fetch_add(1);
    if (h == block_at) {
      const_cast<BlockingAncestry*>(this)->reached.store(true);
      std::unique_lock<std::mutex> lk(mu);
      cv.wait(lk, [this] { return released; });
    }
    if (h >= ids.size())
      return false;
    std::memcpy(out, ids[static_cast<size_t>(h)].data(), 32);
    return true;
  }
  void Release() {
    {
      std::lock_guard<std::mutex> lk(mu);
      released = true;
    }
    cv.notify_all();
  }
};

template <typename Pred> bool WaitUntil(Pred p, std::chrono::milliseconds timeout = std::chrono::milliseconds(5000)) {
  const auto deadline = std::chrono::steady_clock::now() + timeout;
  while (std::chrono::steady_clock::now() < deadline) {
    if (p())
      return true;
    std::this_thread::sleep_for(std::chrono::milliseconds(1));
  }
  return p();
}

}

BOOST_AUTO_TEST_SUITE(history_worker)

BOOST_AUTO_TEST_CASE(worker_converges_recover_connect_reorg_on_a_validator) {
  const sfs::path dir = FreshDir("specie-histwk-validator");
  HistoryService svc(dir);
  NodeSim node{svc, {}, {}};
  HistoryWorker wk([&](const std::atomic<bool>&) { return node.DriveOnce(); });
  wk.Start();

  auto a5 = Branch(1, 5);
  node.Capture(a5);
  wk.Notify();
  BOOST_REQUIRE(WaitUntil([&] { return svc.Count() == 5 && !svc.Degraded(); }));
  BOOST_CHECK(svc.ServeProof(0)->tip_id == a5->ids[4]);

  auto a8 = Branch(1, 8);
  node.Capture(a8);
  wk.Notify();
  BOOST_REQUIRE(WaitUntil([&] { return svc.Count() == 8; }));
  BOOST_CHECK(svc.ServeProof(0)->hist_root == FrontierRoot(a8->ids, 8));

  auto b9 = Reorg(*a8, 6, 2, 9);
  node.Capture(b9);
  wk.Notify();
  BOOST_REQUIRE(WaitUntil([&] { return svc.Count() == 9; }));
  const auto p = svc.ServeProof(3);
  BOOST_REQUIRE(p);
  BOOST_CHECK(p->tip_id == b9->ids[8]);
  BOOST_CHECK(p->hist_root == FrontierRoot(b9->ids, 9));

  wk.Stop();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(worker_coalesces_rapid_targets_including_reorgs) {
  const sfs::path dir = FreshDir("specie-histwk-coalesce");
  HistoryService svc(dir);
  NodeSim node{svc, {}, {}};
  HistoryWorker wk([&](const std::atomic<bool>&) { return node.DriveOnce(); });
  wk.Start();

  node.Capture(Branch(1, 4));
  wk.Notify();
  node.Capture(Branch(1, 20));
  wk.Notify();
  auto rb = Reorg(*Branch(1, 20), 10, 3, 14);
  node.Capture(Branch(1, 25));
  wk.Notify();
  node.Capture(rb);
  wk.Notify();
  const auto final_root = FrontierRoot(rb->ids, rb->ids.size());

  BOOST_REQUIRE(WaitUntil([&] { return svc.Count() == rb->ids.size() && !svc.Degraded(); }));
  const auto p = svc.ServeProof(0);
  BOOST_REQUIRE(p);
  BOOST_CHECK_EQUAL(p->count, rb->ids.size());
  BOOST_CHECK(p->tip_id == rb->ids.back());
  BOOST_CHECK(p->hist_root == final_root);
  BOOST_CHECK_LT(wk.DrivesSucceeded(), 4u);
  wk.Stop();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(worker_retries_failure_and_exception_then_converges) {
  const sfs::path dir = FreshDir("specie-histwk-retry");
  HistoryService svc(dir);
  NodeSim node{svc, {}, {}};
  HistoryWorker wk([&](const std::atomic<bool>&) { return node.DriveOnce(); },
                   std::chrono::milliseconds(5),
                   std::chrono::milliseconds(40),
                   std::chrono::milliseconds(5),
                   std::chrono::milliseconds(40));
  wk.Start();

  node.Capture(Branch(1, 5));
  wk.Notify();
  BOOST_REQUIRE(WaitUntil([&] { return svc.Count() == 5; }));

  svc.StoreForTest().SetFailNextAppendForTest(true);
  node.Capture(Branch(1, 7));
  wk.Notify();
  BOOST_REQUIRE(WaitUntil([&] { return svc.Count() == 7 && !svc.Degraded(); }));
  BOOST_CHECK(svc.ServeProof(0)->hist_root == FrontierRoot(Branch(1, 7)->ids, 7));

  svc.StoreForTest().SetThrowNextAppendForTest(true);
  node.Capture(Branch(1, 9));
  wk.Notify();
  BOOST_REQUIRE(WaitUntil([&] { return svc.Count() == 9 && !svc.Degraded(); }));
  wk.Stop();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(worker_backoff_is_interruptible_on_stop) {
  std::atomic<uint64_t> attempts{0};
  HistoryWorker wk(
      [&](const std::atomic<bool>&) {
        attempts.fetch_add(1);
        return DriveResult::Transient;
      },
      std::chrono::milliseconds(20),
      std::chrono::milliseconds(200));
  wk.Start();
  wk.Notify();
  BOOST_REQUIRE(WaitUntil([&] { return attempts.load() >= 1; }, std::chrono::milliseconds(1000)));
  const auto t0 = std::chrono::steady_clock::now();
  wk.Stop();
  const auto elapsed = std::chrono::steady_clock::now() - t0;
  BOOST_CHECK(elapsed < std::chrono::milliseconds(500));
  BOOST_CHECK_LT(attempts.load(), 100u);
}

BOOST_AUTO_TEST_CASE(worker_stop_while_pending_joins) {
  const sfs::path dir = FreshDir("specie-histwk-shutdown");
  HistoryService svc(dir);
  NodeSim node{svc, {}, {}};
  HistoryWorker wk([&](const std::atomic<bool>&) { return node.DriveOnce(); });
  wk.Start();
  auto a50 = Branch(1, 50);
  node.Capture(a50);
  wk.Notify();
  wk.Stop();
  const uint64_t attempted = wk.DrivesAttempted();
  BOOST_CHECK_LE(attempted, 1u);
  BOOST_CHECK_LE(wk.DrivesSucceeded(), attempted);

  wk.Stop();
  wk.Notify();
  std::this_thread::sleep_for(std::chrono::milliseconds(20));
  BOOST_CHECK_MESSAGE(wk.DrivesAttempted() == attempted, "a stopped worker does not drive on a later Notify");

  const uint64_t count = svc.Count();
  BOOST_CHECK(count == 0u || count == 50u);
  if (count == 50u)
    BOOST_CHECK(svc.ServeProof(0)->hist_root == FrontierRoot(a50->ids, 50));
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_restarted_worker_keeps_serving_notifications) {
  const sfs::path dir = FreshDir("specie-histwk-restart");
  HistoryService svc(dir);
  NodeSim node{svc, {}, {}};
  HistoryWorker wk([&](const std::atomic<bool>&) { return node.DriveOnce(); });
  wk.Start();
  node.Capture(Branch(1, 4));
  wk.Notify();
  BOOST_REQUIRE(WaitUntil([&] { return svc.Count() == 4 && wk.DrivesSucceeded() == 1; }));
  wk.Stop();

  wk.Start();
  node.Capture(Branch(1, 6));
  wk.Notify();
  BOOST_REQUIRE(WaitUntil([&] { return svc.Count() == 6; }));
  BOOST_CHECK(WaitUntil([&] { return wk.DrivesSucceeded() == 2; }, std::chrono::milliseconds(1000)));
  auto a9 = Branch(1, 9);
  node.Capture(a9);
  wk.Notify();
  BOOST_CHECK_MESSAGE(WaitUntil([&] { return svc.Count() == 9; }),
                      "the restarted worker handles a second notification, not just the first");
  BOOST_CHECK(svc.ServeProof(0)->hist_root == FrontierRoot(a9->ids, 9));
  wk.Stop();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_throwing_drive_is_a_persistent_fault_and_capacity_is_reported) {
  for (const bool throwing : {true, false}) {
    std::atomic<int> fail_remaining{2};
    std::atomic<uint64_t> onsets{0};
    std::atomic<int> onset_kind{-1};
    std::atomic<uint64_t> recoveries{0};
    HistoryWorker wk(
        [&](const std::atomic<bool>&) -> DriveResult {
          if (fail_remaining.fetch_sub(1) > 0) {
            if (throwing)
              throw std::runtime_error("drive fault");
            return DriveResult::CapacityExceeded;
          }
          return DriveResult::Applied;
        },
        std::chrono::milliseconds(1),
        std::chrono::milliseconds(1),
        std::chrono::milliseconds(2),
        std::chrono::milliseconds(4),
        [&](bool rec, uint64_t, DriveResult last) {
          if (rec) {
            recoveries.fetch_add(1);
          } else {
            onsets.fetch_add(1);
            onset_kind.store(static_cast<int>(last));
          }
        });
    wk.Start();
    wk.Notify();
    BOOST_REQUIRE(WaitUntil([&] { return recoveries.load() == 1; }));
    wk.Stop();
    BOOST_CHECK_EQUAL(onsets.load(), 1u);
    const DriveResult want = throwing ? DriveResult::RecoveryFault : DriveResult::CapacityExceeded;
    BOOST_CHECK_MESSAGE(onset_kind.load() == static_cast<int>(want),
                        (throwing ? "a throw" : "capacity") << " is reported as its own persistent fault kind");
    BOOST_CHECK_EQUAL(wk.DrivesAttempted(), 3u);
    BOOST_CHECK_EQUAL(wk.DrivesSucceeded(), 1u);
    BOOST_CHECK_EQUAL(wk.ConsecutiveFaults(), 0u);
  }
}

BOOST_AUTO_TEST_CASE(stop_cancels_an_in_flight_drive_without_publishing) {
  const sfs::path dir = FreshDir("specie-histwk-inflight-stop");
  HistoryService svc(dir);
  BlockingAncestry anc;
  for (uint64_t h = 0; h < 64; ++h)
    anc.ids.push_back(MkId(1, h));
  anc.block_at = 1;

  std::atomic<const std::atomic<bool>*> cancel_ref{nullptr};
  HistoryWorker wk([&](const std::atomic<bool>& cancel) {
    cancel_ref.store(&cancel);
    return svc.Drive(anc, &cancel) ? DriveResult::Applied : DriveResult::RecoveryFault;
  });
  wk.Start();
  wk.Notify();

  const bool reached = WaitUntil([&] { return anc.reached.load(); });

  bool cancel_observed = false;
  {
    std::thread stopper([&] { wk.Stop(); });
    cancel_observed = WaitUntil([&] {
      const auto* c = cancel_ref.load();
      return c && c->load();
    });
    anc.Release();
    stopper.join();
  }
  const uint64_t reads_at_cut = anc.reads.load();

  BOOST_REQUIRE_MESSAGE(reached, "the drive must reach the pause point (be genuinely in flight) before we Stop()");
  BOOST_CHECK_MESSAGE(cancel_observed, "Stop() must raise the cancel flag the drive holds");
  BOOST_CHECK_EQUAL(svc.Count(), 0u);
  BOOST_CHECK(svc.Degraded());
  BOOST_CHECK_EQUAL(wk.DrivesSucceeded(), 0u);
  BOOST_CHECK_MESSAGE(reads_at_cut < 64u,
                      "the in-scan cancel poll must cut the recovery short, not let it read every id; read "
                          << reads_at_cut);
}

BOOST_AUTO_TEST_CASE(persistent_fault_cooldown_is_not_bypassed_by_notifications) {
  std::atomic<uint64_t> attempts{0};
  HistoryWorker wk(
      [&](const std::atomic<bool>&) {
        attempts.fetch_add(1);
        return DriveResult::RecoveryFault;
      },
      std::chrono::milliseconds(1),
      std::chrono::milliseconds(1),
      std::chrono::milliseconds(50),
      std::chrono::milliseconds(50));
  wk.Start();

  const auto t0 = std::chrono::steady_clock::now();
  uint64_t notifies = 0;
  while (std::chrono::steady_clock::now() - t0 < std::chrono::milliseconds(250)) {
    wk.Notify();
    ++notifies;
    std::this_thread::sleep_for(std::chrono::milliseconds(1));
  }
  wk.Stop();

  BOOST_CHECK_GT(notifies, 50u);
  BOOST_CHECK_MESSAGE(attempts.load() <= 10u,
                      "notifications must not shorten the persistent-fault cooldown; attempts="
                          << attempts.load() << " over " << notifies << " notifies");
  BOOST_CHECK_GE(attempts.load(), 2u);
}

BOOST_AUTO_TEST_CASE(success_resets_the_cooldown_and_the_observer_reports_onset_and_recovery) {
  std::atomic<int> fail_remaining{3};
  std::atomic<uint64_t> onset{0}, recovered{0}, onset_consec{0}, recovered_consec{0};
  HistoryWorker wk(
      [&](const std::atomic<bool>&) {
        return (fail_remaining.fetch_sub(1) > 0) ? DriveResult::RecoveryFault : DriveResult::Applied;
      },
      std::chrono::milliseconds(1),
      std::chrono::milliseconds(1),
      std::chrono::milliseconds(2),
      std::chrono::milliseconds(8),
      [&](bool rec, uint64_t consec, DriveResult) {
        if (rec) {
          recovered.fetch_add(1);
          recovered_consec.store(consec);
        } else {
          onset.fetch_add(1);
          onset_consec.store(consec);
        }
      });
  wk.Start();
  wk.Notify();
  BOOST_REQUIRE(WaitUntil([&] { return recovered.load() == 1; }));
  wk.Stop();

  BOOST_CHECK_EQUAL(onset.load(), 1u);
  BOOST_CHECK_EQUAL(onset_consec.load(), 1u);
  BOOST_CHECK_EQUAL(recovered.load(), 1u);
  BOOST_CHECK_EQUAL(recovered_consec.load(), 3u);
  BOOST_CHECK_EQUAL(wk.ConsecutiveFaults(), 0u);
}

BOOST_AUTO_TEST_CASE(cooldown_returns_to_base_after_a_success) {
  const auto base = std::chrono::milliseconds(20);
  const auto cap = std::chrono::milliseconds(400);

  std::atomic<int> phase{0};
  std::atomic<uint64_t> ep1_faults{0};
  std::atomic<bool> first_success{false};
  std::mutex tmu;
  std::vector<std::chrono::steady_clock::time_point> ep2;

  HistoryWorker wk(
      [&](const std::atomic<bool>&) -> DriveResult {
        if (phase.load() == 0) {
          if (ep1_faults.fetch_add(1) + 1 < 5)
            return DriveResult::RecoveryFault;
          first_success.store(true);
          return DriveResult::Applied;
        }
        if (phase.load() == 2) {
          size_t n;
          {
            std::lock_guard<std::mutex> lk(tmu);
            ep2.push_back(std::chrono::steady_clock::now());
            n = ep2.size();
          }
          return n < 2 ? DriveResult::RecoveryFault : DriveResult::Applied;
        }
        return DriveResult::Applied;
      },
      std::chrono::milliseconds(1),
      std::chrono::milliseconds(1),
      base,
      cap);
  wk.Start();
  wk.Notify();
  BOOST_REQUIRE(WaitUntil([&] { return first_success.load(); }));
  phase.store(2);
  wk.Notify();
  BOOST_REQUIRE(WaitUntil([&] {
    std::lock_guard<std::mutex> lk(tmu);
    return ep2.size() >= 2;
  }));
  wk.Stop();

  long gap_ms;
  {
    std::lock_guard<std::mutex> lk(tmu);
    gap_ms = std::chrono::duration_cast<std::chrono::milliseconds>(ep2[1] - ep2[0]).count();
  }
  BOOST_CHECK_MESSAGE(gap_ms < 200,
                      "episode-2 cooldown must restart at base, not the escalated delay; gap=" << gap_ms << "ms");
}

BOOST_AUTO_TEST_CASE(stop_is_immediate_during_the_persistent_fault_cooldown) {
  std::atomic<uint64_t> attempts{0};
  HistoryWorker wk(
      [&](const std::atomic<bool>&) {
        attempts.fetch_add(1);
        return DriveResult::RecoveryFault;
      },
      std::chrono::milliseconds(1),
      std::chrono::milliseconds(1),
      std::chrono::seconds(10),
      std::chrono::seconds(10));
  wk.Start();
  wk.Notify();
  BOOST_REQUIRE(WaitUntil([&] { return attempts.load() >= 1; }, std::chrono::milliseconds(1000)));
  const auto t0 = std::chrono::steady_clock::now();
  wk.Stop();
  const auto elapsed = std::chrono::steady_clock::now() - t0;
  BOOST_CHECK(elapsed < std::chrono::milliseconds(500));
  BOOST_CHECK_LT(attempts.load(), 5u);
}

BOOST_AUTO_TEST_SUITE_END()
