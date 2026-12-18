// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// aggproof_produce_tests: rule:aggproof production cases that use the mock proof path.
//
// Real -prove and -provemock both run the stateless producer machine (ProduceBundleUpTo over
// IStatelessFold). These tests cover the -provemock vertical slice and the no-producer safety stop,
// exercising EnableMockProof and the enforce gate.
//
// Driver invariants live in the stateless suites: reorg_sim_tests (reorg, resume, restart),
// node_producer_env_tests (cursor and coverage contiguity, halt-withhold-then-adopt),
// producer_trailing_tests (rewind, refold, pruned-journal stall) and node_fold_client_tests
// (bundle framing).

#include <node/node_context.hpp>
#include <chainstate/chainparams.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/mock_aggregate.hpp>
#include <consensus/fold/prover_client.hpp>

#include <boost/test/unit_test.hpp>

#include <array>
#include <atomic>
#include <chrono>
#include <cstring>
#include <filesystem>
#include <thread>

namespace {
namespace fs = std::filesystem;
}

BOOST_AUTO_TEST_SUITE(aggproof_produce)

BOOST_AUTO_TEST_CASE(provemock_mines_through_the_gate) {
  const fs::path dir = fs::temp_directory_path() / "specie-provemock";
  fs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  BOOST_REQUIRE(node.EnableMockProof());
  node.SetAggproofEnforce(true);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const int T = LAG + 3;
  BOOST_REQUIRE_MESSAGE(node.MineTo(T), "mock aggregate satisfies the enforce gate → mines through");
  BOOST_CHECK_EQUAL(node.Height(), T);

  node.WaitForProducerIdle();
  BOOST_CHECK_MESSAGE(node.CoverageHeight() >= T - LAG,
                      "provemock production covered the chain to >= T - AGG_LAG (" << (T - LAG) << "); got "
                                                                                   << node.CoverageHeight());

  node.SetAggproofEnforce(false);
  fs::remove_all(dir);
}

// SAFETY: the mock is not a proof, so EnableMockProof must REFUSE off regtest — a mainnet node must run the
BOOST_AUTO_TEST_CASE(provemock_refused_off_regtest) {
  const fs::path dir = fs::temp_directory_path() / "specie-provemock-main";
  fs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateMainNet();
  specie::node::NodeContext node(*params, dir);
  BOOST_CHECK_MESSAGE(!node.EnableMockProof(), "the mock must be refused on mainnet (not a proof path)");
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(no_producer_stops_the_miner_instead_of_hanging) {
  const fs::path dir = fs::temp_directory_path() / "specie-aggproof-noprod";
  fs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  node.SetAggproofEnforce(true);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node.MineTo(LAG));

  BOOST_CHECK_MESSAGE(!node.MineTo(LAG + 1),
                      "with the gate on and no producer, MineTo must stop rather than spin waiting for coverage "
                      "that nothing local can supply");
  BOOST_CHECK_EQUAL(node.Height(), LAG);

  node.SetAggproofEnforce(false);
  fs::remove_all(dir);
}

namespace {
// Returns kFoldTransient for `fail_calls` invocations (exhausting one DriveToTarget pass into
// DriveResult::SystemError), then delegates to MockFoldClient so a timed retry can recover.
class FailTransientThenRecoverFold final : public specie::consensus::fold::IStatelessFold {
public:
  FailTransientThenRecoverFold(std::array<uint8_t, 32> gid, int fail_calls) : m_inner(gid), m_fail_calls(fail_calls) {}

  int32_t Fold(std::span<const uint8_t> prev_agg,
               std::span<const uint8_t> block_wire,
               std::span<const uint8_t> witness_bundle,
               std::vector<uint8_t>& out_agg) override {
    if (m_calls.fetch_add(1, std::memory_order_relaxed) < m_fail_calls)
      return specie::consensus::fold::kFoldTransient;
    return m_inner.Fold(prev_agg, block_wire, witness_bundle, out_agg);
  }

  int calls() const { return m_calls.load(std::memory_order_relaxed); }

private:
  specie::consensus::fold::MockFoldClient m_inner;
  int m_fail_calls;
  std::atomic<int> m_calls{0};
};

// Always returns a permanent halt code (rc 15) and counts invocations.
class AlwaysHaltFold final : public specie::consensus::fold::IStatelessFold {
public:
  int32_t Fold(std::span<const uint8_t>,
               std::span<const uint8_t>,
               std::span<const uint8_t>,
               std::vector<uint8_t>&) override {
    m_calls.fetch_add(1, std::memory_order_relaxed);
    return specie::consensus::fold::kFoldHaltProveFailedDeterministic;
  }

  int calls() const { return m_calls.load(std::memory_order_relaxed); }

private:
  std::atomic<int> m_calls{0};
};
}

BOOST_AUTO_TEST_CASE(producer_timed_retry_recovers_after_transient_error_and_not_halt) {
  BOOST_CHECK_GE(specie::node::NodeContext::kProducerRetryBudgetSecs,
                 static_cast<int64_t>(specie::consensus::fold::kProveTimeoutSecs));

  // Transient failure exhausting one DriveToTarget pass (1001 attempts -> SystemError) must
  // schedule a timed retry and recover height 1 without waiting for a new tip.
  {
    const fs::path dir = fs::temp_directory_path() / "specie-aggproof-timed-retry-transient";
    fs::remove_all(dir);
    auto params = specie::chainstate::ChainParams::CreateRegTest();
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    BOOST_REQUIRE(node.EnableMockProof());

    std::array<uint8_t, 32> gid{};
    const uint256 gh = params->GenesisBlock().GetHash();
    std::memcpy(gid.data(), gh.begin(), 32);
    constexpr int kOnePassAttempts = 1001;
    auto flaky = std::make_unique<FailTransientThenRecoverFold>(gid, kOnePassAttempts);
    const FailTransientThenRecoverFold* flaky_ptr = flaky.get();
    node.SetProducerErrorRetryBaseForTest(std::chrono::milliseconds(50));
    node.SetFoldClient(std::move(flaky));

    BOOST_REQUIRE(node.MineTo(1));
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(5);
    while (node.ProducerCursorHeightForTest() < 1 && std::chrono::steady_clock::now() < deadline)
      std::this_thread::sleep_for(std::chrono::milliseconds(10));

    BOOST_CHECK_MESSAGE(node.ProducerCursorHeightForTest() >= 1,
                        "timed retry must recover after transient SystemError without a new tip");
    BOOST_CHECK_GE(flaky_ptr->calls(), kOnePassAttempts + 1);
    BOOST_CHECK_EQUAL(node.ProducerFailedHeightForTest(), -1);

    fs::remove_all(dir);
  }

  // Permanent fold failure (rc 15 -> DriveResult::Halted) must NOT schedule an auto-retry.
  {
    const fs::path dir = fs::temp_directory_path() / "specie-aggproof-no-retry-on-halt";
    fs::remove_all(dir);
    auto params = specie::chainstate::ChainParams::CreateRegTest();
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    BOOST_REQUIRE(node.EnableMockProof());

    auto halting = std::make_unique<AlwaysHaltFold>();
    const AlwaysHaltFold* halting_ptr = halting.get();
    node.SetProducerErrorRetryBaseForTest(std::chrono::milliseconds(50));
    node.SetFoldClient(std::move(halting));

    BOOST_REQUIRE(node.MineTo(1));
    node.WaitForProducerIdle(5000);
    BOOST_REQUIRE_EQUAL(halting_ptr->calls(), 1);
    BOOST_CHECK_EQUAL(node.ProducerFailedHeightForTest(), 1);

    // Wait several retry intervals; Halted must not re-wake the producer.
    std::this_thread::sleep_for(std::chrono::milliseconds(250));
    BOOST_CHECK_EQUAL(halting_ptr->calls(), 1);
    BOOST_CHECK_EQUAL(node.ProducerFailedHeightForTest(), 1);

    fs::remove_all(dir);
  }
}

BOOST_AUTO_TEST_SUITE_END()
