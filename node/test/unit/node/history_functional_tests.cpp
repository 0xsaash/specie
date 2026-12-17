// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Live test of the gethistoryproof RPC on a running -servehistory regtest node.
// It uses a real mined chain, the asynchronous history worker and a mock aggregate verifier, and it
// calls the actual RPC handler through the RPC table. That exercises the display/internal byte-order
// conversion and header serialization.
// It checks real block-hash and header lookup, that the default tip is the latest verified aggregate
// (behind the header tip), that an explicit tip_id binds the receipt, and that serving stays correct
// after a competing branch takes over. Each served root and path is compared with an archive rebuilt
// from the active chain's block ids.

#include <node/node_context.hpp>
#include <node/history_service.hpp>
#include <node/history_archive.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/aggregate_store.hpp>
#include <chainstate/block.hpp>
#include <consensus/fold/aggregate_verifier.hpp>
#include <consensus/fold/history_receipt_verifier.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/history_w24.hpp>
#include <rpc/node_rpc.hpp>
#include <rpc/server.h>
#include <rpc/request.h>

#include <uint256.h>
#include <univalue.h>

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

namespace {
namespace hfs = std::filesystem;

std::vector<uint8_t> FromHex(const std::string& h) {
  std::vector<uint8_t> b(h.size() / 2);
  for (size_t i = 0; i < b.size(); ++i)
    b[i] = static_cast<uint8_t>(std::stoi(h.substr(2 * i, 2), nullptr, 16));
  return b;
}
uint256 IdFromDisplayHex(const std::string& disp) {
  std::vector<uint8_t> in = FromHex(disp);
  std::reverse(in.begin(), in.end());
  return uint256(std::span<const unsigned char>(in.data(), in.size()));
}
std::string ToHexStr(const std::vector<uint8_t>& b) {
  static const char* k = "0123456789abcdef";
  std::string s;
  s.reserve(b.size() * 2);
  for (uint8_t x : b) {
    s.push_back(k[x >> 4]);
    s.push_back(k[x & 0xf]);
  }
  return s;
}
std::array<uint8_t, 32> InternalIdBytes(const std::string& disp) {
  std::vector<uint8_t> v = FromHex(disp);
  std::reverse(v.begin(), v.end());
  std::array<uint8_t, 32> a{};
  std::copy_n(v.begin(), 32, a.begin());
  return a;
}
specie_core::W12 WordFromBEHex(const std::string& hex) {
  specie_core::W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = static_cast<uint32_t>(std::stoul(hex.substr(8 * i, 8), nullptr, 16));
  return w;
}
int ExpectedPathLen(uint64_t h, uint64_t count) {
  uint64_t start = 0;
  for (int k = specie_core::HIST_PEAKS - 1; k >= 0; --k) {
    if (((count >> k) & 1) == 0)
      continue;
    const uint64_t size = 1ull << k;
    if (h < start + size)
      return k;
    start += size;
  }
  return -1;
}
// Rebuilds the archive from the active chain's block ids and checks the served root and path.
void CheckRootAndPathIndependently(const specie::node::NodeContext& node, const UniValue& r) {
  const uint64_t count = static_cast<uint64_t>(r["count"].getInt<int64_t>());
  const uint64_t height = static_cast<uint64_t>(r["height"].getInt<int64_t>());
  specie::node::HistoryArchive a;
  for (uint64_t h = 0; h < count; ++h) {
    const std::array<uint8_t, 32> id = InternalIdBytes(*node.BlockHashAtHeightHex(static_cast<int>(h)));
    BOOST_REQUIRE(a.Append(id.data()));
  }
  BOOST_CHECK_EQUAL(r["tip_id"].get_str(), *node.BlockHashAtHeightHex(static_cast<int>(count - 1)));
  const auto fr = a.FrontierAt(count);
  BOOST_REQUIRE(fr);
  BOOST_REQUIRE_EQUAL(r["hist_root"].get_str().size(), 96u);
  BOOST_CHECK_MESSAGE(WordFromBEHex(r["hist_root"].get_str()) == fr->root(), "served root equals the rebuilt root");
  const auto rc = a.BuildReceipt(height, count, fr->root());
  BOOST_REQUIRE(rc);
  BOOST_REQUIRE_EQUAL(r["path"].size(), rc->path.size());
  for (size_t i = 0; i < rc->path.size(); ++i)
    BOOST_CHECK_MESSAGE(WordFromBEHex(r["path"][i].get_str()) == rc->path[i], "served sibling " << i);
  BOOST_CHECK_EQUAL(static_cast<int>(rc->path.size()), ExpectedPathLen(height, count));
}

struct OkVerifier final : specie::consensus::fold::AggregateVerifier {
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

template <typename Pred> bool WaitUntil(Pred p, std::chrono::milliseconds timeout = std::chrono::milliseconds(8000)) {
  const auto deadline = std::chrono::steady_clock::now() + timeout;
  while (std::chrono::steady_clock::now() < deadline) {
    if (p())
      return true;
    std::this_thread::sleep_for(std::chrono::milliseconds(2));
  }
  return p();
}

}

BOOST_AUTO_TEST_SUITE(history_functional)

BOOST_AUTO_TEST_CASE(gethistoryproof_live_end_to_end) {
  const hfs::path dir = hfs::temp_directory_path() / "specie-hist-functional";
  hfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  node.SetServeHistory(true);
  BOOST_REQUIRE(node.Startup());
  OkVerifier mock;
  node.SetAggregateVerifier(&mock);
  BOOST_REQUIRE(node.History());

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const int N = LAG + 8;
  BOOST_REQUIRE(node.MineTo(N));
  BOOST_REQUIRE_MESSAGE(WaitUntil([&] { return node.History()->Count() == static_cast<uint64_t>(N) + 1; }),
                        "history worker caught up to the header tip");

  CRPCTable table;
  specie::rpc::RegisterNodeRpc(table);
  if (RPCIsInWarmup(nullptr))
    SetRPCWarmupFinished();
  auto call = [&](const UniValue& params) -> UniValue {
    JSONRPCRequest req;
    req.context = &node;
    req.strMethod = "gethistoryproof";
    req.params = params;
    return table.execute(req);
  };

  const int La = N - 3;
  const std::string La_disp = *node.BlockHashAtHeightHex(La);
  BOOST_REQUIRE(node.AggStore()->Write(IdFromDisplayHex(La_disp), std::vector<uint8_t>(600, 0x5a)));

  {
    UniValue p(UniValue::VARR);
    p.push_back(2);
    const UniValue r = call(p);
    BOOST_CHECK_EQUAL(r["tip_id"].get_str(), La_disp);
    BOOST_CHECK_EQUAL(r["count"].getInt<int64_t>(), static_cast<int64_t>(La) + 1);
    BOOST_CHECK_LT(r["count"].getInt<int64_t>(), static_cast<int64_t>(N) + 1);
    BOOST_CHECK_EQUAL(r["height"].getInt<int64_t>(), 2);
    const auto h2 = node.GetBlockHeaderInfo(*node.BlockHashAtHeightHex(2));
    BOOST_CHECK_EQUAL(r["header_h"].get_str(), h2.header_hex);
    BOOST_REQUIRE(r["path"].isArray());
    CheckRootAndPathIndependently(node, r);
  }

  {
    const int Te = N - 5;
    const std::string Te_disp = *node.BlockHashAtHeightHex(Te);
    UniValue p(UniValue::VARR);
    p.push_back(1);
    p.push_back(Te_disp);
    const UniValue r = call(p);
    BOOST_CHECK_EQUAL(r["tip_id"].get_str(), Te_disp);
    BOOST_CHECK_EQUAL(r["count"].getInt<int64_t>(), static_cast<int64_t>(Te) + 1);
    CheckRootAndPathIndependently(node, r);
  }

  const std::string abandoned_disp = La_disp;
  const int Hdiv = N - 2;
  const std::string old_div_header = node.GetBlockHeaderInfo(*node.BlockHashAtHeightHex(Hdiv)).header_hex;
  const int F = N - 4;
  const std::string F_disp = *node.BlockHashAtHeightHex(F);
  BOOST_REQUIRE(node.InvalidateBlock(IdFromDisplayHex(F_disp)));
  const auto tip9 = node.GetBlockHeaderInfo(*node.BlockHashAtHeightHex(node.Height()));
  node.SetMockTime(static_cast<int64_t>(tip9.time) + 1000);
  BOOST_REQUIRE(node.MineTo(N + 2));
  node.SetMockTime(0);
  BOOST_REQUIRE_MESSAGE(WaitUntil([&] { return node.History()->Count() == static_cast<uint64_t>(N + 2) + 1; }),
                        "history worker reconciled onto the new branch");

  const int Lb = N + 1;
  const std::string Lb_disp = *node.BlockHashAtHeightHex(Lb);
  BOOST_REQUIRE_NE(Lb_disp, abandoned_disp);
  BOOST_REQUIRE(node.AggStore()->Write(IdFromDisplayHex(Lb_disp), std::vector<uint8_t>(600, 0x6b)));
  {
    UniValue p(UniValue::VARR);
    p.push_back(Hdiv);
    const UniValue r = call(p);
    BOOST_CHECK_EQUAL(r["tip_id"].get_str(), Lb_disp);
    BOOST_CHECK_EQUAL(r["count"].getInt<int64_t>(), static_cast<int64_t>(Lb) + 1);
    BOOST_CHECK_EQUAL(r["height"].getInt<int64_t>(), Hdiv);
    const std::string new_div_header = node.GetBlockHeaderInfo(*node.BlockHashAtHeightHex(Hdiv)).header_hex;
    BOOST_CHECK_EQUAL(r["header_h"].get_str(), new_div_header);
    BOOST_CHECK_NE(r["header_h"].get_str(), old_div_header);
    BOOST_REQUIRE(r["path"].isArray());
    CheckRootAndPathIndependently(node, r);
  }
  {
    UniValue p(UniValue::VARR);
    p.push_back(1);
    p.push_back(La_disp);
    bool threw = false;
    try {
      call(p);
    } catch (const UniValue&) {
      threw = true;
    }
    BOOST_CHECK_MESSAGE(threw, "a tip on the abandoned branch must not serve a receipt");
  }

  node.SetAggregateVerifier(nullptr);
  hfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(gethistoryproof_served_response_is_a_verifiable_contract) {
  const hfs::path dir = hfs::temp_directory_path() / "specie-hist-contract";
  hfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  node.SetServeHistory(true);
  BOOST_REQUIRE(node.Startup());
  OkVerifier mock;
  node.SetAggregateVerifier(&mock);
  BOOST_REQUIRE(node.History());

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const int N = LAG + 8;
  BOOST_REQUIRE(node.MineTo(N));
  BOOST_REQUIRE_MESSAGE(WaitUntil([&] { return node.History()->Count() == static_cast<uint64_t>(N) + 1; }),
                        "history worker caught up to the header tip");

  CRPCTable table;
  specie::rpc::RegisterNodeRpc(table);
  if (RPCIsInWarmup(nullptr))
    SetRPCWarmupFinished();
  auto call = [&](const UniValue& params) -> UniValue {
    JSONRPCRequest req;
    req.context = &node;
    req.strMethod = "gethistoryproof";
    req.params = params;
    return table.execute(req);
  };

  auto build_independent = [&](uint64_t count, uint64_t claim_h, const std::array<uint8_t, 32>& claim_id) {
    specie::node::HistoryArchive a;
    for (uint64_t h = 0; h < count; ++h) {
      const std::array<uint8_t, 32> id =
          (h == claim_h) ? claim_id : InternalIdBytes(*node.BlockHashAtHeightHex(static_cast<int>(h)));
      BOOST_REQUIRE(a.Append(id.data()));
    }
    return a;
  };

  auto check_contract = [&](const UniValue& r, uint64_t count, uint64_t height, bool want_agg) {
    BOOST_CHECK(r["tip_id"].isStr());
    BOOST_CHECK(r["count"].isNum());
    BOOST_CHECK(r["hist_root"].isStr());
    BOOST_CHECK(r["height"].isNum());
    BOOST_CHECK(r["header_h"].isStr());
    BOOST_CHECK(r["path"].isArray());
    BOOST_CHECK(r["agg_available"].isBool());
    BOOST_CHECK_EQUAL(r["agg_available"].get_bool(), want_agg);
    BOOST_CHECK_EQUAL(r["count"].getInt<int64_t>(), static_cast<int64_t>(count));
    BOOST_CHECK_EQUAL(r["height"].getInt<int64_t>(), static_cast<int64_t>(height));
    BOOST_REQUIRE_EQUAL(r["hist_root"].get_str().size(), 96u);

    const specie_core::W12 root = WordFromBEHex(r["hist_root"].get_str());
    BOOST_CHECK(specie::consensus::fold::HistWordCanonical(root));
    BOOST_CHECK_EQUAL(specie::rpc::HistWordToHex(root), r["hist_root"].get_str());
    std::vector<specie_core::W12> path;
    for (size_t i = 0; i < r["path"].size(); ++i) {
      const UniValue& e = r["path"][i];
      BOOST_REQUIRE(e.isStr());
      BOOST_REQUIRE_EQUAL(e.get_str().size(), 96u);
      const specie_core::W12 w = WordFromBEHex(e.get_str());
      BOOST_CHECK(specie::consensus::fold::HistWordCanonical(w));
      BOOST_CHECK_EQUAL(specie::rpc::HistWordToHex(w), e.get_str());
      path.push_back(w);
    }

    if (!path.empty()) {
      const std::vector<uint8_t> be_bytes = FromHex(r["path"][0].get_str());
      BOOST_REQUIRE_EQUAL(be_bytes.size(), 48u);
      std::array<uint8_t, 48> le{};
      specie::consensus::fold::HistPackWordLE(path[0], le.data());
      for (int li = 0; li < 12; ++li)
        for (int b = 0; b < 4; ++b)
          BOOST_CHECK_EQUAL(le[li * 4 + b], be_bytes[li * 4 + (3 - b)]);
    }

    BOOST_REQUIRE_EQUAL(r["header_h"].get_str().size(), static_cast<size_t>(specie::consensus::HEADER_BYTES) * 2);
    const std::vector<uint8_t> hdr_bytes = FromHex(r["header_h"].get_str());
    CBlockHeader hdr;
    BOOST_REQUIRE(hdr.Deserialize(hdr_bytes.data(), hdr_bytes.size()));
    const uint256 computed_id = hdr.GetHash();
    const std::string want_disp = *node.BlockHashAtHeightHex(static_cast<int>(height));
    BOOST_CHECK_EQUAL(computed_id.GetHex(), want_disp);
    std::array<uint8_t, 32> claim_id{};
    std::memcpy(claim_id.data(), computed_id.begin(), 32);
    std::vector<uint8_t> claim_disp(claim_id.rbegin(), claim_id.rend());
    BOOST_CHECK_EQUAL(ToHexStr(claim_disp), want_disp);
    BOOST_CHECK_NE(ToHexStr(std::vector<uint8_t>(claim_id.begin(), claim_id.end())), want_disp);

    specie::node::HistoryArchive indep = build_independent(count, height, claim_id);
    const auto fr = indep.FrontierAt(count);
    BOOST_REQUIRE(fr);
    BOOST_CHECK(root == fr->root());
    const auto rc = indep.BuildReceipt(height, count, fr->root());
    BOOST_REQUIRE(rc);
    BOOST_REQUIRE_EQUAL(path.size(), rc->path.size());
    for (size_t i = 0; i < path.size(); ++i)
      BOOST_CHECK(path[i] == rc->path[i]);
    BOOST_CHECK_EQUAL(static_cast<int>(path.size()), ExpectedPathLen(height, count));
  };

  const int Ta = 6;
  const uint64_t countA = static_cast<uint64_t>(Ta) + 1;
  const std::string Ta_disp = *node.BlockHashAtHeightHex(Ta);

  BOOST_REQUIRE(!node.AggregateSizeForBlockHex(Ta_disp).has_value());
  {
    UniValue p(UniValue::VARR);
    p.push_back(2);
    p.push_back(Ta_disp);
    const UniValue r = call(p);
    check_contract(r, countA, 2, false);
    BOOST_CHECK(r["path"].size() > 0u);
    BOOST_CHECK_EQUAL(ExpectedPathLen(2, countA), 2);
  }

  {
    UniValue p(UniValue::VARR);
    p.push_back(static_cast<int>(countA) - 1);
    p.push_back(Ta_disp);
    const UniValue r = call(p);
    check_contract(r, countA, countA - 1, false);
    BOOST_CHECK_EQUAL(r["path"].size(), 0u);
    BOOST_CHECK_EQUAL(ExpectedPathLen(countA - 1, countA), 0);
  }

  {
    BOOST_REQUIRE(node.AggStore()->Write(IdFromDisplayHex(Ta_disp), std::vector<uint8_t>(600, 0x7c)));
    BOOST_REQUIRE(node.AggregateSizeForBlockHex(Ta_disp).has_value());
    UniValue p(UniValue::VARR);
    p.push_back(2);
    p.push_back(Ta_disp);
    const UniValue r = call(p);
    check_contract(r, countA, 2, true);
  }

  node.SetAggregateVerifier(nullptr);
  hfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(gethistoryproof_checks_aggregate_frontier_when_verifier_installed) {
  struct StubHistoryVerifier final : specie::consensus::fold::HistoryReceiptVerifier {
    int32_t rc{0};
    int calls{0};
    uint64_t last_claim_height{0};
    std::vector<uint8_t> last_claim_header;
    std::vector<uint8_t> last_path_words;
    size_t last_path_len{0};
    int32_t Verify(std::span<const uint8_t>,
                   std::span<const uint8_t>,
                   uint64_t,
                   std::span<const uint8_t>,
                   std::span<const uint8_t>,
                   std::span<const uint8_t>,
                   std::span<const uint8_t>,
                   uint64_t claim_height,
                   std::span<const uint8_t> claim_header,
                   std::span<const uint8_t> path_words,
                   size_t path_len,
                   uint8_t out_id32[32]) override {
      ++calls;
      last_claim_height = claim_height;
      last_claim_header.assign(claim_header.begin(), claim_header.end());
      last_path_words.assign(path_words.begin(), path_words.end());
      last_path_len = path_len;
      if (rc == 0 && out_id32)
        std::memset(out_id32, 0x42, 32);
      return rc;
    }
  };

  const hfs::path dir = hfs::temp_directory_path() / "specie-hist-agg-anchor";
  hfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  node.SetServeHistory(true);
  BOOST_REQUIRE(node.Startup());
  OkVerifier mock_agg;
  node.SetAggregateVerifier(&mock_agg);
  StubHistoryVerifier hist_ver;
  node.SetHistoryReceiptVerifier(&hist_ver);

  int mid_hook_calls = 0;
  node.SetHistoryServeMidHookForTest([&] { ++mid_hook_calls; });

  const int N = static_cast<int>(specie::consensus::AGG_LAG) + 5;
  BOOST_REQUIRE(node.MineTo(N));
  BOOST_REQUIRE(WaitUntil([&] { return node.History()->Count() == static_cast<uint64_t>(N) + 1; }));

  const int La = N - 2;
  const std::string La_disp = *node.BlockHashAtHeightHex(La);
  BOOST_REQUIRE(node.AggStore()->Write(IdFromDisplayHex(La_disp), std::vector<uint8_t>(600, 0x5a)));

  CRPCTable table;
  specie::rpc::RegisterNodeRpc(table);
  if (RPCIsInWarmup(nullptr))
    SetRPCWarmupFinished();
  auto call = [&](const UniValue& p) -> UniValue {
    JSONRPCRequest req;
    req.context = &node;
    req.strMethod = "gethistoryproof";
    req.params = p;
    return table.execute(req);
  };

  {
    UniValue p(UniValue::VARR);
    p.push_back(1);
    const UniValue r = call(p);
    BOOST_CHECK_EQUAL(hist_ver.calls, 1);
    BOOST_CHECK_EQUAL(mid_hook_calls, 0);
    BOOST_CHECK_EQUAL(r["tip_id"].get_str(), La_disp);
    BOOST_CHECK_EQUAL(r["agg_available"].get_bool(), true);
    BOOST_CHECK_EQUAL(hist_ver.last_claim_height, static_cast<uint64_t>(r["height"].getInt<int64_t>()));
    BOOST_CHECK_EQUAL(ToHexStr(hist_ver.last_claim_header), r["header_h"].get_str());
    BOOST_CHECK_EQUAL(hist_ver.last_path_len, r["path"].size());
    std::vector<uint8_t> expected_path(r["path"].size() * 48);
    for (size_t i = 0; i < r["path"].size(); ++i)
      specie::consensus::fold::HistPackWordLE(WordFromBEHex(r["path"][i].get_str()), expected_path.data() + 48 * i);
    BOOST_CHECK(hist_ver.last_path_words == expected_path);
  }

  // When the aggregate frontier verifier rejects (e.g. rc 9 PeakMismatch), gethistoryproof refuses to serve.
  hist_ver.rc = 9;
  {
    UniValue p(UniValue::VARR);
    p.push_back(1);
    bool threw = false;
    try {
      call(p);
    } catch (const UniValue& e) {
      threw = true;
      BOOST_CHECK_EQUAL(e.find_value("code").getInt<int>(), RPC_INTERNAL_ERROR);
      BOOST_CHECK(e.find_value("message").get_str().find("rc=9") != std::string::npos);
    }
    BOOST_CHECK_MESSAGE(threw, "gethistoryproof must refuse to serve when aggregate frontier verification fails");
    BOOST_CHECK_EQUAL(hist_ver.calls, 2);
    BOOST_CHECK_EQUAL(mid_hook_calls, 0);
  }

  node.SetHistoryServeMidHookForTest(nullptr);
  node.SetHistoryReceiptVerifier(nullptr);
  node.SetAggregateVerifier(nullptr);
  hfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
