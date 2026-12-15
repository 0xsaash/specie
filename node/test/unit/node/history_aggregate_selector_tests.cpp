// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for NodeContext::LatestAggregateTip, the default tip for gethistoryproof.
// It must pick the newest aggregate held on the active chain that also verifies, so it follows
// reorgs and finds locally produced aggregates. It must not trust the cached active-aggregate
// cursor, which goes stale across reorgs, nor unverified bytes. Cases: a held aggregate with no
// adopted cursor is selected after verifying, a non-verifying one is refused, selection
// follows the active chain across a rollback, the newest of several verifying aggregates wins
// (including one at the tip), and the walk covers exactly 256 blocks from the tip.

#include <node/node_context.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/aggregate_store.hpp>
#include <consensus/fold/aggregate_verifier.hpp>
#include <consensus/consensus_constants.h>

#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <span>
#include <string>
#include <vector>

namespace {
namespace fs = std::filesystem;

std::vector<uint8_t> FromHex(const std::string& h) {
  std::vector<uint8_t> b(h.size() / 2);
  for (size_t i = 0; i < b.size(); ++i)
    b[i] = static_cast<uint8_t>(std::stoi(h.substr(2 * i, 2), nullptr, 16));
  return b;
}
std::vector<uint8_t> Reversed(std::vector<uint8_t> v) {
  std::reverse(v.begin(), v.end());
  return v;
}
uint256 IdFromDisplayHex(const std::string& disp) {
  const std::vector<uint8_t> in = Reversed(FromHex(disp));
  return uint256(std::span<const unsigned char>(in.data(), in.size()));
}

struct ScriptedVerifier final : specie::consensus::fold::AggregateVerifier {
  int32_t next_rc{0};
  int64_t reject_height{-1};
  int calls{0};
  int32_t Verify(uint32_t,
                 std::span<const uint8_t>,
                 uint64_t h,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>) override {
    ++calls;
    if (reject_height >= 0 && h == static_cast<uint64_t>(reject_height))
      return 9;
    return next_rc;
  }
};

struct Fx {
  fs::path dir;
  std::unique_ptr<specie::chainstate::ChainParams> params;
  std::unique_ptr<specie::node::NodeContext> node;
  ScriptedVerifier mock;
  explicit Fx(const char* name) {
    dir = fs::temp_directory_path() / name;
    fs::remove_all(dir);
    params = specie::chainstate::ChainParams::CreateRegTest();
    node = std::make_unique<specie::node::NodeContext>(*params, dir);
    BOOST_REQUIRE(node->Startup());
    node->SetAggregateVerifier(&mock);
  }
  ~Fx() {
    node->SetAggregateVerifier(nullptr);
    node.reset();
    fs::remove_all(dir);
  }
};

}

BOOST_AUTO_TEST_SUITE(history_aggregate_selector)

BOOST_AUTO_TEST_CASE(selects_a_held_uncursored_aggregate_only_after_it_verifies) {
  Fx fx("specie-histsel-local");
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(fx.node->MineTo(LAG + 5));

  const int Ah = LAG + 3;
  const std::string A_disp = *fx.node->BlockHashAtHeightHex(Ah);
  const uint256 a_id = IdFromDisplayHex(A_disp);
  BOOST_REQUIRE(fx.node->AggStore() && fx.node->AggStore()->Write(a_id, std::vector<uint8_t>(777, 0x5a)));

  BOOST_CHECK_EQUAL(fx.node->AggActiveHeightForTest(), -1);

  fx.mock.next_rc = 7;
  BOOST_CHECK_MESSAGE(!fx.node->LatestAggregateTip(), "an unverifiable held aggregate must not be selected");

  fx.mock.next_rc = 0;
  const auto sel = fx.node->LatestAggregateTip();
  BOOST_REQUIRE_MESSAGE(sel, "a verified held aggregate on the active chain is selected despite no cursor");
  BOOST_CHECK_EQUAL(sel->first, A_disp);
  BOOST_CHECK_EQUAL(sel->second, static_cast<uint64_t>(Ah) + 1);
}

BOOST_AUTO_TEST_CASE(selects_the_newest_VERIFYING_aggregate_not_merely_the_newest) {
  Fx fx("specie-histsel-older");
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(fx.node->MineTo(LAG + 6));
  fx.mock.next_rc = 0;

  const int Hnew = LAG + 5, Hold = LAG + 2;
  const std::string new_disp = *fx.node->BlockHashAtHeightHex(Hnew);
  const std::string old_disp = *fx.node->BlockHashAtHeightHex(Hold);
  BOOST_REQUIRE(fx.node->AggStore()->Write(IdFromDisplayHex(new_disp), std::vector<uint8_t>(500, 0x11)));
  BOOST_REQUIRE(fx.node->AggStore()->Write(IdFromDisplayHex(old_disp), std::vector<uint8_t>(500, 0x22)));

  fx.mock.reject_height = Hnew;
  const auto sel = fx.node->LatestAggregateTip();
  BOOST_REQUIRE_MESSAGE(sel, "an older valid aggregate must not be masked by a bad newest one");
  BOOST_CHECK_EQUAL(sel->first, old_disp);
  BOOST_CHECK_EQUAL(sel->second, static_cast<uint64_t>(Hold) + 1);
}

BOOST_AUTO_TEST_CASE(selection_ignores_a_stale_cursor_after_a_rollback) {
  Fx fx("specie-histsel-stalecursor");
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(fx.node->MineTo(LAG + 6));
  fx.mock.next_rc = 0;

  const int Bh = LAG + 4;
  const std::string B_disp = *fx.node->BlockHashAtHeightHex(Bh);
  BOOST_REQUIRE(fx.node->AggStore()->Write(IdFromDisplayHex(B_disp), std::vector<uint8_t>(400, 0x44)));

  const int Ah = LAG + 6;
  const std::string A_disp = *fx.node->BlockHashAtHeightHex(Ah);
  BOOST_REQUIRE_EQUAL(fx.node->VerifyAndStoreAggregate(IdFromDisplayHex(A_disp), std::vector<uint8_t>(400, 0x33)), 0);
  BOOST_REQUIRE_EQUAL(fx.node->AggActiveHeightForTest(), Ah);

  BOOST_REQUIRE(fx.node->InvalidateBlock(IdFromDisplayHex(A_disp)));
  BOOST_CHECK_LT(fx.node->Height(), Ah);
  BOOST_CHECK_EQUAL(fx.node->AggActiveHeightForTest(), Ah);

  const auto sel = fx.node->LatestAggregateTip();
  BOOST_REQUIRE_MESSAGE(sel, "a verified active-chain aggregate below the stale cursor must be selected");
  BOOST_CHECK_EQUAL(sel->first, B_disp);
  BOOST_CHECK_EQUAL(sel->second, static_cast<uint64_t>(Bh) + 1);
}

BOOST_AUTO_TEST_CASE(selection_follows_the_active_chain_across_a_rollback) {
  Fx fx("specie-histsel-reorg");
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(fx.node->MineTo(LAG + 6));
  fx.mock.next_rc = 0;

  const int Ah = LAG + 5;
  const std::string A_disp = *fx.node->BlockHashAtHeightHex(Ah);
  BOOST_REQUIRE(fx.node->AggStore()->Write(IdFromDisplayHex(A_disp), std::vector<uint8_t>(777, 0x5a)));
  {
    const auto sel = fx.node->LatestAggregateTip();
    BOOST_REQUIRE(sel);
    BOOST_CHECK_EQUAL(sel->first, A_disp);
  }

  BOOST_REQUIRE(fx.node->InvalidateBlock(IdFromDisplayHex(A_disp)));
  BOOST_CHECK_LT(fx.node->Height(), Ah);
  BOOST_CHECK_MESSAGE(!fx.node->LatestAggregateTip(),
                      "an aggregate for an abandoned block must NOT be selected after the chain moves");
}

BOOST_AUTO_TEST_CASE(the_newest_of_two_verifying_aggregates_wins_including_one_at_the_tip) {
  Fx fx("specie-histsel-newest");
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const int Tip = LAG + 6;
  BOOST_REQUIRE(fx.node->MineTo(Tip));
  BOOST_REQUIRE_EQUAL(fx.node->Height(), Tip);
  fx.mock.next_rc = 0;

  const int Hold = LAG + 2;
  const std::string old_disp = *fx.node->BlockHashAtHeightHex(Hold);
  const std::string mid_disp = *fx.node->BlockHashAtHeightHex(Tip - 1);
  const std::string tip_disp = *fx.node->BlockHashAtHeightHex(Tip);
  BOOST_REQUIRE(fx.node->AggStore()->Write(IdFromDisplayHex(old_disp), std::vector<uint8_t>(300, 0x01)));
  BOOST_REQUIRE(fx.node->AggStore()->Write(IdFromDisplayHex(mid_disp), std::vector<uint8_t>(300, 0x02)));
  {
    const auto sel = fx.node->LatestAggregateTip();
    BOOST_REQUIRE(sel);
    BOOST_CHECK_MESSAGE(sel->first == mid_disp, "the newer of two verifying aggregates is selected");
    BOOST_CHECK_EQUAL(sel->second, static_cast<uint64_t>(Tip));
  }
  BOOST_REQUIRE(fx.node->AggStore()->Write(IdFromDisplayHex(tip_disp), std::vector<uint8_t>(300, 0x03)));
  {
    const auto sel = fx.node->LatestAggregateTip();
    BOOST_REQUIRE(sel);
    BOOST_CHECK_MESSAGE(sel->first == tip_disp, "an aggregate for the active tip itself is selected");
    BOOST_CHECK_EQUAL(sel->second, static_cast<uint64_t>(Tip) + 1);
  }
}

BOOST_AUTO_TEST_CASE(selection_walks_exactly_the_serve_window_below_the_tip) {
  Fx fx("specie-histsel-window");
  constexpr int kWalk = 256;
  const int Tip = kWalk + 4;
  BOOST_REQUIRE(fx.node->MineTo(Tip));
  BOOST_REQUIRE_EQUAL(fx.node->Height(), Tip);
  fx.mock.next_rc = 0;

  const int Hout = Tip - kWalk;
  const std::string out_disp = *fx.node->BlockHashAtHeightHex(Hout);
  BOOST_REQUIRE(fx.node->AggStore()->Write(IdFromDisplayHex(out_disp), std::vector<uint8_t>(300, 0x0a)));
  BOOST_CHECK_MESSAGE(!fx.node->LatestAggregateTip(), "an aggregate one block past the serve window is not selected");

  const int Hin = Tip - kWalk + 1;
  const std::string in_disp = *fx.node->BlockHashAtHeightHex(Hin);
  BOOST_REQUIRE(fx.node->AggStore()->Write(IdFromDisplayHex(in_disp), std::vector<uint8_t>(300, 0x0b)));
  const auto sel = fx.node->LatestAggregateTip();
  BOOST_REQUIRE_MESSAGE(sel, "an aggregate at the deepest block of the serve window is selected");
  BOOST_CHECK_EQUAL(sel->first, in_disp);
  BOOST_CHECK_EQUAL(sel->second, static_cast<uint64_t>(Hin) + 1);
}

BOOST_AUTO_TEST_SUITE_END()
