// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the rule:aggproof observe hook on a live regtest chain using a capturing mock verifier.
// Real aggregates are too slow to produce here, so the mock records what the node passes it. For a
// block at height N above AGG_LAG the node must resolve ancestor A at height N-AGG_LAG and pass A's
// exact header, height, cumulative work (CumWorkBE), the genesis root and id, and the stored
// aggregate bytes. The hook only observes and never rejects a block.

#include <node/node_context.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/aggregate_store.hpp>
#include <consensus/fold/aggregate_verifier.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/genesis_roots.h>
#include <consensus/fold/cum_work.hpp>

#include <arith_uint256.h>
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
    b[i] = (uint8_t)std::stoi(h.substr(2 * i, 2), nullptr, 16);
  return b;
}
std::vector<uint8_t> Reversed(std::vector<uint8_t> v) {
  std::reverse(v.begin(), v.end());
  return v;
}

struct CapturingMock final : specie::consensus::fold::AggregateVerifier {
  int calls{0};
  int32_t next_rc{0};
  uint32_t rules_version{0};
  uint64_t height{0};
  std::vector<uint8_t> header, cum_work_be, genesis_root, genesis_id, agg;
  int32_t Verify(uint32_t rv,
                 std::span<const uint8_t> hdr,
                 uint64_t h,
                 std::span<const uint8_t> cw,
                 std::span<const uint8_t> gr,
                 std::span<const uint8_t> gid,
                 std::span<const uint8_t> a) override {
    ++calls;
    rules_version = rv;
    height = h;
    header.assign(hdr.begin(), hdr.end());
    cum_work_be.assign(cw.begin(), cw.end());
    genesis_root.assign(gr.begin(), gr.end());
    genesis_id.assign(gid.begin(), gid.end());
    agg.assign(a.begin(), a.end());
    return next_rc;
  }
};

uint256 IdFromDisplayHex(const std::string& disp) {
  const std::vector<uint8_t> in = Reversed(FromHex(disp));
  return uint256(std::span<const unsigned char>(in.data(), in.size()));
}
}

BOOST_AUTO_TEST_SUITE(aggproof_observe)

BOOST_AUTO_TEST_CASE(observe_hook_derives_and_binds_on_live_chain) {
  const fs::path dir = fs::temp_directory_path() / "specie-aggproof-observe";
  fs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  CapturingMock mock;
  node.SetAggregateVerifier(&mock);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node.MineTo(LAG));
  BOOST_REQUIRE_EQUAL(node.Height(), LAG);
  BOOST_CHECK_EQUAL(mock.calls, 0);

  const int Ah = 1;
  const std::string A_disp = *node.BlockHashAtHeightHex(Ah);
  const auto Ainfo = node.GetBlockHeaderInfo(A_disp);
  BOOST_REQUIRE(Ainfo.found);
  const uint256 a_id = IdFromDisplayHex(A_disp);
  const std::vector<uint8_t> seeded(1234, 0xa9);
  BOOST_REQUIRE(node.AggStore() && node.AggStore()->Write(a_id, seeded));

  mock.next_rc = 0;
  BOOST_REQUIRE(node.MineTo(LAG + 1));
  BOOST_REQUIRE_EQUAL(node.Height(), LAG + 1);

  BOOST_REQUIRE_EQUAL(mock.calls, 1);
  BOOST_CHECK_EQUAL(mock.height, static_cast<uint64_t>(Ah));
  BOOST_CHECK_EQUAL(mock.rules_version, static_cast<uint32_t>(Ainfo.rulesversion));
  BOOST_CHECK(mock.agg == seeded);
  BOOST_CHECK(mock.header == FromHex(Ainfo.header_hex));

  const arith_uint256 a_work = UintToArith256(uint256::FromHex(Ainfo.chainwork).value());
  const std::string g_disp0 = *node.BlockHashAtHeightHex(0);
  const arith_uint256 g_work = UintToArith256(uint256::FromHex(node.GetBlockHeaderInfo(g_disp0).chainwork).value());
  const auto expect_cw = specie::consensus::fold::CumWorkBE(a_work - g_work);
  BOOST_CHECK(mock.cum_work_be == std::vector<uint8_t>(expect_cw.begin(), expect_cw.end()));

  const auto gr_field = specie::consensus::RGenesisStateRootBytes();
  BOOST_CHECK(mock.genesis_root == std::vector<uint8_t>(gr_field.begin(), gr_field.end()));
  const std::string g_disp = *node.BlockHashAtHeightHex(0);
  BOOST_CHECK(mock.genesis_id == Reversed(FromHex(g_disp)));

  // The next block's floor is height 2, so the aggregate at height 1 is out of its window. Seed one
  // at the floor and have the verifier reject it: the observe hook must consult it, must not erase
  // it, and must not stop the block.
  const int Ah2 = 2;
  const uint256 a2_id = IdFromDisplayHex(*node.BlockHashAtHeightHex(Ah2));
  const std::vector<uint8_t> seeded2(77, 0xb4);
  BOOST_REQUIRE(node.AggStore()->Write(a2_id, seeded2));
  mock.next_rc = 4;
  BOOST_REQUIRE(node.MineTo(LAG + 2));
  BOOST_CHECK_EQUAL(node.Height(), LAG + 2);
  BOOST_REQUIRE_EQUAL(mock.calls, 2);
  BOOST_CHECK_EQUAL(mock.height, static_cast<uint64_t>(Ah2));
  BOOST_CHECK(mock.agg == seeded2);
  BOOST_CHECK_MESSAGE(node.AggStore()->Has(a2_id), "the observe hook only reads; a rejected aggregate stays stored");

  node.SetAggregateVerifier(nullptr);
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
