// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests NodeContext::VerifyServedHistoryReceipt, the bounded verification of a served history receipt.
// A mock verifier checks that every input forwarded to CheckHistoryReceipt is assembled correctly
// from one captured tip and its ancestry, using the network's verifying key: the key for the rules
// version and ring depth, the tip header, height, cumulative work and genesis, the held aggregate
// bytes, the claim header and the served path (per-limb little-endian).
// It also checks that the return code passes through, that the id is output only on success, and that
// an unavailable sentinel is reported, and that an explicit tip binds every input to that block.
// Real cryptographic acceptance is covered by a separate test.

#include <node/node_context.hpp>
#include <node/history_service.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/aggregate_store.hpp>
#include <consensus/fold/aggregate_verifier.hpp>
#include <consensus/fold/history_receipt_verifier.hpp>
#include <consensus/fold/fold_vk.hpp>
#include <consensus/fold/cum_work.hpp>
#include <consensus/genesis_roots.h>
#include <consensus/consensus_constants.h>

#include <arith_uint256.h>
#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <span>
#include <string>
#include <thread>
#include <vector>

using specie_core::W12;

namespace {
namespace vfs = std::filesystem;

std::vector<uint8_t> FromHex(const std::string& h) {
  std::vector<uint8_t> b(h.size() / 2);
  for (size_t i = 0; i < b.size(); ++i)
    b[i] = static_cast<uint8_t>(std::stoul(h.substr(2 * i, 2), nullptr, 16));
  return b;
}
uint256 IdFromDisplayHex(const std::string& disp) {
  std::vector<uint8_t> in = FromHex(disp);
  std::reverse(in.begin(), in.end());
  return uint256(std::span<const unsigned char>(in.data(), in.size()));
}
std::array<uint8_t, 32> InternalBytes(const std::string& disp) {
  const uint256 u = IdFromDisplayHex(disp);
  std::array<uint8_t, 32> o{};
  std::memcpy(o.data(), u.begin(), 32);
  return o;
}
struct OkAgg final : specie::consensus::fold::AggregateVerifier {
  int32_t Verify(uint32_t,
                 std::span<const uint8_t>,
                 uint64_t,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>) override {
    return 0;
  }
};
struct HRMock final : specie::consensus::fold::HistoryReceiptVerifier {
  int32_t rc{0};
  std::array<uint8_t, 32> out_to_write{};
  int calls{0};
  std::vector<uint8_t> vk, tip_header, cum_work, groot, gid, agg, claim_header, path_words;
  uint64_t height{0}, claim_height{0};
  size_t path_len{0};
  int32_t Verify(std::span<const uint8_t> vk_,
                 std::span<const uint8_t> tip_,
                 uint64_t h,
                 std::span<const uint8_t> cw,
                 std::span<const uint8_t> gr,
                 std::span<const uint8_t> id,
                 std::span<const uint8_t> a,
                 uint64_t ch,
                 std::span<const uint8_t> claim_,
                 std::span<const uint8_t> pw,
                 size_t pl,
                 uint8_t out_id32[32]) override {
    ++calls;
    vk.assign(vk_.begin(), vk_.end());
    tip_header.assign(tip_.begin(), tip_.end());
    height = h;
    cum_work.assign(cw.begin(), cw.end());
    groot.assign(gr.begin(), gr.end());
    gid.assign(id.begin(), id.end());
    agg.assign(a.begin(), a.end());
    claim_height = ch;
    claim_header.assign(claim_.begin(), claim_.end());
    path_words.assign(pw.begin(), pw.end());
    path_len = pl;
    std::memcpy(out_id32, out_to_write.data(), 32);
    return rc;
  }
};
template <typename P> bool WaitUntil(P p, std::chrono::milliseconds t = std::chrono::milliseconds(8000)) {
  const auto dl = std::chrono::steady_clock::now() + t;
  while (std::chrono::steady_clock::now() < dl) {
    if (p())
      return true;
    std::this_thread::sleep_for(std::chrono::milliseconds(2));
  }
  return p();
}
std::vector<uint8_t> PackPath(const std::vector<W12>& path) {
  std::vector<uint8_t> out(path.size() * 48);
  for (size_t i = 0; i < path.size(); ++i)
    for (int l = 0; l < 12; ++l)
      for (int b = 0; b < 4; ++b)
        out[i * 48 + l * 4 + b] = static_cast<uint8_t>(path[i][l] >> (8 * b));
  return out;
}
}

BOOST_AUTO_TEST_SUITE(history_verify_integration)

BOOST_AUTO_TEST_CASE(forwards_every_assembled_input_and_passes_rc_through) {
  const vfs::path dir = vfs::temp_directory_path() / "specie-hist-verify";
  vfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  node.SetServeHistory(true);
  BOOST_REQUIRE(node.Startup());
  OkAgg okagg;
  node.SetAggregateVerifier(&okagg);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const int N = LAG + 8;
  BOOST_REQUIRE(node.MineTo(N));
  BOOST_REQUIRE(WaitUntil([&] { return node.History()->Count() == static_cast<uint64_t>(N) + 1; }));

  const int La = N - 3;
  const std::string La_disp = *node.BlockHashAtHeightHex(La);
  const std::vector<uint8_t> aggbytes(321, 0x5a);
  BOOST_REQUIRE(node.AggStore()->Write(IdFromDisplayHex(La_disp), aggbytes));

  const uint64_t claim_h = 2;
  const auto served = node.History()->ServeProofAtTip(claim_h, static_cast<uint64_t>(La) + 1, InternalBytes(La_disp));
  BOOST_REQUIRE(served);

  HRMock m;
  m.rc = 0;
  m.out_to_write.fill(0x5e);
  uint8_t out[32];
  std::memset(out, 0x11, 32);
  const int32_t rc = node.VerifyServedHistoryReceipt(m, claim_h, std::nullopt, out);
  BOOST_CHECK_EQUAL(rc, 0);
  BOOST_REQUIRE_EQUAL(m.calls, 1);

  const auto tipinfo = node.GetBlockHeaderInfo(La_disp);
  const auto expvk = specie::consensus::fold::FoldVkFor(static_cast<uint32_t>(tipinfo.rulesversion), node.RingDepth());
  BOOST_REQUIRE(!expvk.empty());
  BOOST_CHECK(m.vk == std::vector<uint8_t>(expvk.begin(), expvk.end()));
  BOOST_CHECK(m.tip_header == FromHex(tipinfo.header_hex));
  BOOST_CHECK_EQUAL(m.height, static_cast<uint64_t>(La));
  {
    const auto gi0 = node.GetBlockHeaderInfo(*node.BlockHashAtHeightHex(0));
    const arith_uint256 a_work = UintToArith256(uint256::FromHex(tipinfo.chainwork).value());
    const arith_uint256 g_work = UintToArith256(uint256::FromHex(gi0.chainwork).value());
    const auto exp_cw = specie::consensus::fold::CumWorkBE(a_work - g_work);
    BOOST_CHECK(m.cum_work == std::vector<uint8_t>(exp_cw.begin(), exp_cw.end()));
  }
  {
    const auto gr = specie::consensus::RGenesisStateRootBytes();
    BOOST_CHECK(m.groot == std::vector<uint8_t>(gr.begin(), gr.end()));
  }
  {
    const auto gi = InternalBytes(*node.BlockHashAtHeightHex(0));
    BOOST_CHECK(m.gid == std::vector<uint8_t>(gi.begin(), gi.end()));
  }
  BOOST_CHECK(m.agg == aggbytes);
  BOOST_CHECK_EQUAL(m.claim_height, claim_h);
  BOOST_CHECK(m.claim_header ==
              FromHex(node.GetBlockHeaderInfo(*node.BlockHashAtHeightHex(static_cast<int>(claim_h))).header_hex));
  BOOST_CHECK_EQUAL(m.path_len, served->path.size());
  BOOST_CHECK(m.path_words == PackPath(served->path));
  for (int i = 0; i < 32; ++i)
    BOOST_CHECK_EQUAL(out[i], 0x5e);

  namespace F = specie::consensus::fold;
  HRMock m2;
  m2.rc = 5;
  m2.out_to_write.fill(0x77);
  uint8_t out2[32];
  std::memset(out2, 0x22, 32);
  BOOST_CHECK_EQUAL(node.VerifyServedHistoryReceipt(m2, claim_h, std::nullopt, out2), 5);
  for (int i = 0; i < 32; ++i)
    BOOST_CHECK_EQUAL(out2[i], 0x22);

  for (int32_t code : {3, 4}) {
    HRMock mc;
    mc.rc = code;
    mc.out_to_write.fill(0xAB);
    uint8_t outc[32];
    std::memset(outc, 0x5c, 32);
    BOOST_CHECK_EQUAL(node.VerifyServedHistoryReceipt(mc, claim_h, std::nullopt, outc), code);
    BOOST_REQUIRE_EQUAL(mc.calls, 1);
    for (int i = 0; i < 32; ++i)
      BOOST_CHECK_EQUAL(outc[i], 0x5c);
  }

  HRMock m5;
  m5.rc = F::HISTORY_ABI_VK_DECODE;
  m5.out_to_write.fill(0x88);
  uint8_t out5[32];
  std::memset(out5, 0x44, 32);
  BOOST_CHECK_EQUAL(node.VerifyServedHistoryReceipt(m5, claim_h, std::nullopt, out5), F::HISTORY_VK_UNAVAILABLE);
  BOOST_REQUIRE_EQUAL(m5.calls, 1);
  for (int i = 0; i < 32; ++i)
    BOOST_CHECK_EQUAL(out5[i], 0x44);

  HRMock m3;
  uint8_t out3[32]{};
  const int32_t rc3 = node.VerifyServedHistoryReceipt(m3, static_cast<uint64_t>(La) + 5, std::nullopt, out3);
  BOOST_CHECK_EQUAL(rc3, F::HISTORY_RECEIPT_UNAVAILABLE);
  BOOST_CHECK_EQUAL(m3.calls, 0);

  HRMock m4;
  m4.rc = F::VERIFIER_UNAVAILABLE;
  m4.out_to_write.fill(0x99);
  uint8_t out4[32];
  std::memset(out4, 0x33, 32);
  BOOST_CHECK_EQUAL(node.VerifyServedHistoryReceipt(m4, claim_h, std::nullopt, out4), F::HISTORY_VERIFIER_UNAVAILABLE);
  BOOST_REQUIRE_EQUAL(m4.calls, 1);
  for (int i = 0; i < 32; ++i)
    BOOST_CHECK_EQUAL(out4[i], 0x33);

  node.SetAggregateVerifier(nullptr);
  vfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(integration_outcome_codes_are_disjoint) {
  namespace F = specie::consensus::fold;
  static_assert(F::HISTORY_RECEIPT_UNAVAILABLE < 0 && F::HISTORY_VERIFIER_UNAVAILABLE < 0 &&
                    F::HISTORY_VK_UNAVAILABLE < 0,
                "every local 'cannot judge' sentinel must be negative, disjoint from the positive ABI rejects");
  static_assert(F::HISTORY_RECEIPT_UNAVAILABLE != F::HISTORY_VERIFIER_UNAVAILABLE &&
                    F::HISTORY_RECEIPT_UNAVAILABLE != F::HISTORY_VK_UNAVAILABLE &&
                    F::HISTORY_VERIFIER_UNAVAILABLE != F::HISTORY_VK_UNAVAILABLE,
                "the three local-fault reasons must be distinguishable");
  BOOST_CHECK_LT(F::HISTORY_RECEIPT_UNAVAILABLE, 0);
  BOOST_CHECK_LT(F::HISTORY_VERIFIER_UNAVAILABLE, 0);
  BOOST_CHECK_LT(F::HISTORY_VK_UNAVAILABLE, 0);
}

BOOST_AUTO_TEST_CASE(an_explicit_tip_binds_the_receipt_to_that_block) {
  const vfs::path dir = vfs::temp_directory_path() / "specie-hist-verify-explicit";
  vfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  node.SetServeHistory(true);
  BOOST_REQUIRE(node.Startup());
  OkAgg okagg;
  node.SetAggregateVerifier(&okagg);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const int N = LAG + 8;
  BOOST_REQUIRE(node.MineTo(N));
  BOOST_REQUIRE(WaitUntil([&] { return node.History()->Count() == static_cast<uint64_t>(N) + 1; }));

  const int Lnew = N - 2, Lold = N - 5;
  const std::string new_disp = *node.BlockHashAtHeightHex(Lnew);
  const std::string old_disp = *node.BlockHashAtHeightHex(Lold);
  const std::vector<uint8_t> agg_new(321, 0x6a), agg_old(321, 0x6b);
  BOOST_REQUIRE(node.AggStore()->Write(IdFromDisplayHex(new_disp), agg_new));
  BOOST_REQUIRE(node.AggStore()->Write(IdFromDisplayHex(old_disp), agg_old));

  const uint64_t claim_h = 3;
  const auto served =
      node.History()->ServeProofAtTip(claim_h, static_cast<uint64_t>(Lold) + 1, InternalBytes(old_disp));
  BOOST_REQUIRE(served);

  HRMock m;
  m.out_to_write.fill(0x41);
  uint8_t out[32]{};
  BOOST_CHECK_EQUAL(node.VerifyServedHistoryReceipt(m, claim_h, old_disp, out), 0);
  BOOST_REQUIRE_EQUAL(m.calls, 1);
  BOOST_CHECK_EQUAL(m.height, static_cast<uint64_t>(Lold));
  BOOST_CHECK(m.tip_header == FromHex(node.GetBlockHeaderInfo(old_disp).header_hex));
  BOOST_CHECK(m.agg == agg_old);
  BOOST_CHECK_EQUAL(m.path_len, served->path.size());
  BOOST_CHECK(m.path_words == PackPath(served->path));

  HRMock d;
  uint8_t outd[32]{};
  BOOST_CHECK_EQUAL(node.VerifyServedHistoryReceipt(d, claim_h, std::nullopt, outd), 0);
  BOOST_REQUIRE_EQUAL(d.calls, 1);
  BOOST_CHECK_MESSAGE(d.height == static_cast<uint64_t>(Lnew), "without an explicit tip the newest aggregate is used");
  BOOST_CHECK(d.agg == agg_new);

  namespace F = specie::consensus::fold;
  HRMock u;
  uint8_t outu[32]{};
  const std::string no_agg_disp = *node.BlockHashAtHeightHex(N - 4);
  BOOST_CHECK_EQUAL(node.VerifyServedHistoryReceipt(u, claim_h, no_agg_disp, outu), F::HISTORY_RECEIPT_UNAVAILABLE);
  BOOST_CHECK_EQUAL(u.calls, 0);
  BOOST_CHECK_EQUAL(node.VerifyServedHistoryReceipt(u, claim_h, std::string(64, 'e'), outu),
                    F::HISTORY_RECEIPT_UNAVAILABLE);
  BOOST_CHECK_EQUAL(node.VerifyServedHistoryReceipt(u, static_cast<uint64_t>(Lold) + 1, old_disp, outu),
                    F::HISTORY_RECEIPT_UNAVAILABLE);
  BOOST_CHECK_EQUAL(u.calls, 0);

  node.SetAggregateVerifier(nullptr);
  vfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_reorg_between_the_serve_and_the_header_read_cannot_mix_the_receipt) {
  const vfs::path dir = vfs::temp_directory_path() / "specie-hist-verify-midreorg";
  vfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  node.SetServeHistory(true);
  BOOST_REQUIRE(node.Startup());
  OkAgg okagg;
  node.SetAggregateVerifier(&okagg);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const int N = LAG + 8;
  BOOST_REQUIRE(node.MineTo(N));
  BOOST_REQUIRE(WaitUntil([&] { return node.History()->Count() == static_cast<uint64_t>(N) + 1; }));

  const int La = N - 3;
  const std::string La_disp = *node.BlockHashAtHeightHex(La);
  const std::vector<uint8_t> La_header = FromHex(node.GetBlockHeaderInfo(La_disp).header_hex);
  const std::vector<uint8_t> aggbytes(321, 0x5a);
  BOOST_REQUIRE(node.AggStore()->Write(IdFromDisplayHex(La_disp), aggbytes));

  const uint64_t claim_h = static_cast<uint64_t>(La) - 1;
  const std::vector<uint8_t> claim_header_on_la_branch =
      FromHex(node.GetBlockHeaderInfo(*node.BlockHashAtHeightHex(static_cast<int>(claim_h))).header_hex);
  const auto served_before =
      node.History()->ServeProofAtTip(claim_h, static_cast<uint64_t>(La) + 1, InternalBytes(La_disp));
  BOOST_REQUIRE(served_before);

  int hook_calls = 0;
  bool hook_invalidated = false, hook_mined = false;
  const int Fk = La - 3;
  const std::string Fk_disp = *node.BlockHashAtHeightHex(Fk);
  node.SetHistoryServeMidHookForTest([&] {
    if (hook_calls++)
      return;
    hook_invalidated = node.InvalidateBlock(uint256::FromHex(Fk_disp).value());
    const auto tipN = node.GetBlockHeaderInfo(*node.BlockHashAtHeightHex(node.Height()));
    node.SetMockTime(static_cast<int64_t>(tipN.time) + 1000);
    hook_mined = node.MineTo(N + 2);
    node.SetMockTime(0);
  });

  HRMock m;
  m.rc = 0;
  m.out_to_write.fill(0x5e);
  uint8_t out[32];
  std::memset(out, 0x11, 32);
  const int32_t rc = node.VerifyServedHistoryReceipt(m, claim_h, std::nullopt, out);

  BOOST_REQUIRE_EQUAL(hook_calls, 1);
  BOOST_REQUIRE_MESSAGE(hook_invalidated, "the mid-serve hook invalidated the fork block");
  BOOST_REQUIRE_MESSAGE(hook_mined, "the mid-serve hook mined the heavier competing branch");
  const std::string active_tip_disp = *node.BlockHashAtHeightHex(node.Height());
  BOOST_REQUIRE_MESSAGE(active_tip_disp != La_disp, "a genuine reorg happened mid-serve (active tip moved off La)");

  const std::vector<uint8_t> claim_header_on_new_branch =
      FromHex(node.GetBlockHeaderInfo(*node.BlockHashAtHeightHex(static_cast<int>(claim_h))).header_hex);
  BOOST_REQUIRE_MESSAGE(claim_header_on_new_branch != claim_header_on_la_branch,
                        "the reorg actually diverged the claim height (else the claim-header check proves nothing)");

  BOOST_CHECK_EQUAL(rc, 0);
  BOOST_REQUIRE_EQUAL(m.calls, 1);
  BOOST_CHECK_MESSAGE(m.tip_header == La_header,
                      "tip header is the SELECTED tip La's, not the new active branch's (no mixed snapshot)");
  BOOST_CHECK_MESSAGE(
      m.tip_header != FromHex(node.GetBlockHeaderInfo(active_tip_disp).header_hex),
      "and it is NOT the post-reorg active tip's header (teeth: a 'read the live tip' regression fails here)");
  BOOST_CHECK_EQUAL(m.height, static_cast<uint64_t>(La));
  BOOST_CHECK_MESSAGE(m.claim_header == claim_header_on_la_branch,
                      "claim header is La's ancestor at claim_h, not the new active branch's block at that height");
  BOOST_CHECK_MESSAGE(m.claim_header != claim_header_on_new_branch,
                      "and it is NOT the post-reorg active branch's claim-height header (teeth)");
  BOOST_CHECK_EQUAL(m.path_len, served_before->path.size());
  BOOST_CHECK(m.path_words == PackPath(served_before->path));
  BOOST_CHECK(m.agg == aggbytes);

  node.SetAggregateVerifier(nullptr);
  vfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
