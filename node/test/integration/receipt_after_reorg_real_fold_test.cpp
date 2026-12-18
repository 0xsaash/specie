// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// receipt_after_reorg_real_fold_test: end-to-end check that history receipts served by
// gethistoryproof verify under the real specie_verify_history_receipt, before and after a reorg.
//
// A -servehistory regtest node runs with a real specie-proverd producer at production FRI, so the
// live aggregate matches the pinned network VK. The test verifies a surviving height with rc 0,
// forces a genuine reorg (the history store is rebuilt on the new branch), and verifies it again.
// It also pins two ABI negatives: claim height >= count gives rc 7, and a recent header presented
// at an old height gives rc 9. A deeper membership path with a wrong inner sibling gives rc 9.
// A capturing verifier records the inputs of the valid case; the negatives reuse them with the
// claim mutated and call the export directly. It emits an evidence fragment and a log.
//
// Skips green (exit 77) without a reachable daemon. Set SPECIE_PROVERD and SPECIE_FOLD_CACHE_DIR;
// output goes to $RECEIPT_REORG_OUTDIR (default: the test's temp dir). Not in the default ctest lane.
#include <chainstate/chainparams.hpp>
#include <chainstate/wallet_abi.h>
#include <chainstate/block.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/prover_client.hpp>
#include <consensus/fold/history_receipt_verifier.hpp>
#include <node/node_context.hpp>
#include <node/history_service.hpp>
#include <node/node_fold_client.hpp>

#include <unistd.h>
#include <crypto/sha256.h>
#include <uint256.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <memory>
#include <optional>
#include <span>
#include <sstream>
#include <string>
#include <system_error>
#include <thread>
#include <vector>

namespace sfs = std::filesystem;
using specie::tx::Word;
namespace F = specie::consensus::fold;

namespace {

int g_fail = 0;
std::string g_log;

struct TempDirCleanup {
  sfs::path path;
  ~TempDirCleanup() {
    std::error_code ec;
    sfs::remove_all(path, ec);
  }
};

void Log(const std::string& s) {
  g_log += s;
  g_log += '\n';
  std::printf("%s\n", s.c_str());
  std::fflush(stdout);
}
void Check(bool c, const std::string& what) {
  Log(std::string("  [") + (c ? "PASS" : "FAIL") + "] " + what);
  if (!c)
    ++g_fail;
}

template <typename Pred> bool WaitUntil(Pred p, std::chrono::milliseconds timeout) {
  const auto dl = std::chrono::steady_clock::now() + timeout;
  while (std::chrono::steady_clock::now() < dl) {
    if (p())
      return true;
    std::this_thread::sleep_for(std::chrono::milliseconds(25));
  }
  return p();
}

std::string HexLower(const uint8_t* b, size_t n) {
  static const char* k = "0123456789abcdef";
  std::string s;
  s.reserve(n * 2);
  for (size_t i = 0; i < n; ++i) {
    s.push_back(k[b[i] >> 4]);
    s.push_back(k[b[i] & 0xf]);
  }
  return s;
}
std::string Sha256Hex(const std::string& s) {
  unsigned char h[CSHA256::OUTPUT_SIZE];
  CSHA256().Write(reinterpret_cast<const unsigned char*>(s.data()), s.size()).Finalize(h);
  return HexLower(h, sizeof(h));
}
std::array<uint8_t, 32> InternalId(const std::string& disp) {
  std::vector<uint8_t> v(disp.size() / 2);
  for (size_t i = 0; i < v.size(); ++i)
    v[i] = static_cast<uint8_t>(std::stoul(disp.substr(2 * i, 2), nullptr, 16));
  std::reverse(v.begin(), v.end());
  std::array<uint8_t, 32> o{};
  std::copy_n(v.begin(), 32, o.begin());
  return o;
}
uint256 IdU256(const std::string& disp) {
  return uint256::FromHex(disp).value();
}

struct TeeVerifier final : F::HistoryReceiptVerifier {
  F::HistoryReceiptVerifier* inner;
  std::vector<uint8_t> vk, tip, cum, gr, gid, agg, claim, pw;
  uint64_t height = 0, claim_height = 0;
  size_t path_len = 0;
  std::chrono::microseconds last_verify_time{};
  int calls = 0;
  explicit TeeVerifier(F::HistoryReceiptVerifier* v) : inner(v) {}
  int32_t Verify(std::span<const uint8_t> vk_,
                 std::span<const uint8_t> tip_,
                 uint64_t h,
                 std::span<const uint8_t> cw,
                 std::span<const uint8_t> grr,
                 std::span<const uint8_t> id,
                 std::span<const uint8_t> a,
                 uint64_t ch,
                 std::span<const uint8_t> claim_,
                 std::span<const uint8_t> pwords,
                 size_t pl,
                 uint8_t out_id32[32]) override {
    ++calls;
    vk.assign(vk_.begin(), vk_.end());
    tip.assign(tip_.begin(), tip_.end());
    height = h;
    cum.assign(cw.begin(), cw.end());
    gr.assign(grr.begin(), grr.end());
    gid.assign(id.begin(), id.end());
    agg.assign(a.begin(), a.end());
    claim_height = ch;
    claim.assign(claim_.begin(), claim_.end());
    pw.assign(pwords.begin(), pwords.end());
    path_len = pl;
    const auto start = std::chrono::steady_clock::now();
    const auto rc = inner->Verify(vk_, tip_, h, cw, grr, id, a, ch, claim_, pwords, pl, out_id32);
    last_verify_time = std::chrono::duration_cast<std::chrono::microseconds>(std::chrono::steady_clock::now() - start);
    return rc;
  }
};

bool WireProve(specie::node::NodeContext& node, const Word& owner) {
  auto client = F::MakeProverDaemonClient(node.SigningNetworkId(), 0, node.RingDepth());
  if (!client || !client->ok())
    return false;
  node.SetOwnedAggregateVerifier(F::MakeVerifierClient(client));
  node.BuildProducerEnv();
  node.SetFoldClient(std::make_unique<specie::node::NodeFoldClient>(client));
  node.SetProve(true);
  node.SetAggproofEnforce(true);
  node.SetMiningOwner(owner);
  node.KickProducerToTip();
  return true;
}

std::string VerifyValid(specie::node::NodeContext& node,
                        TeeVerifier& tee,
                        uint64_t h,
                        const char* label,
                        int32_t& rc_out) {
  uint8_t out[32];
  std::memset(out, 0, 32);
  const int calls0 = tee.calls;
  const int32_t rc = node.VerifyServedHistoryReceipt(tee, h, std::nullopt, out);
  rc_out = rc;
  Check(rc == 0, std::string(label) + ": rc 0 (real specie_verify_history_receipt)");
  Check(tee.calls == calls0 + 1, std::string(label) + ": the export was actually called");
  if (rc == 0 && tee.calls == calls0 + 1)
    Log(std::string(label) + ": verify_us=" + std::to_string(tee.last_verify_time.count()));
  const auto bh = node.BlockHashAtHeightHex(static_cast<int>(h));
  if (bh) {
    const auto want = InternalId(*bh);
    bool ok = (rc == 0) && std::equal(want.begin(), want.end(), out);
    Check(ok, std::string(label) + ": out_id == claimed block id (internal order)");
  }
  return HexLower(out, 32);
}

}

int main() {
  std::setvbuf(stdout, nullptr, _IONBF, 0);
  std::signal(SIGPIPE, SIG_IGN);
  Log("receipt_after_reorg_real_fold: gethistoryproof receipts verified rc0 through a REAL reorg (real fold)");

  constexpr int kSkip = 77;
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);

  std::array<uint8_t, 48> seed{};
  for (size_t i = 0; i < seed.size(); ++i)
    seed[i] = static_cast<uint8_t>(0x31 + i);
  Word owner{};
  if (specie_sig_keygen(seed.data(), owner.data()) != 1) {
    std::printf("FAILED: keygen\n");
    return 1;
  }

  std::string dir_template = (sfs::temp_directory_path() / "specie-receipt-reorg-real-fold.XXXXXX").string();
  char* created_dir = ::mkdtemp(dir_template.data());
  if (!created_dir) {
    std::perror("mkdtemp receipt datadir");
    return 1;
  }
  const sfs::path dir(created_dir);
  TempDirCleanup cleanup{dir};

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  // Must precede Startup(), which builds the history service.
  node.SetServeHistory(true);
  if (!node.Startup()) {
    std::printf("FAILED: startup\n");
    return 1;
  }
  if (!node.History()) {
    std::printf("FAILED: history service not live\n");
    return 1;
  }

  if (!WireProve(node, owner)) {
    const char* req = std::getenv("SPECIE_REQUIRE_PROVERD");
    if (req && req[0] == '1') {
      Log("FAILED: SPECIE_REQUIRE_PROVERD=1 set, but no specie-proverd is reachable");
      return 1;
    }
    Log("SKIP: no specie-proverd reachable (set SPECIE_PROVERD=/path/to/specie-proverd; set SPECIE_FOLD_CACHE_DIR "
        "for a baked fri=0/depth-3 regtest key so the bake is a load-hit). This E2E needs a real daemon.");
    return kSkip;
  }
  Log("  real specie-proverd up (fri=0 production, ring_depth=" + std::to_string(node.RingDepth()) + ")");

  auto real = F::MakeFoldHistoryReceiptVerifier();
  TeeVerifier tee(real.get());

  const int N = LAG + 5;
  Check(node.MineTo(N), "phase-1: mine past the AGG_LAG ramp (real producer folds each block)");
  node.WaitForProducerIdle();
  const bool have_agg =
      WaitUntil([&] { return node.LatestAggregateTip().has_value(); }, std::chrono::milliseconds(300000));
  Check(have_agg, "phase-1: a verified aggregate is held (producer produced + the node accepted it)");
  if (!have_agg) {
    Log("receipt_after_reorg_real_fold: FAILED (no aggregate)\n");
    std::printf("%s", "");
    return 1;
  }
  auto sel = node.LatestAggregateTip();
  const uint64_t count_before = sel->second;
  const int La = static_cast<int>(count_before) - 1;
  Check(WaitUntil([&] { return node.History()->Count() >= count_before; }, std::chrono::milliseconds(60000)),
        "phase-1: history archive caught up to the aggregate tip");
  Log("  aggregate tip height=" + std::to_string(La) + " (count=" + std::to_string(count_before) +
      "), header tip=" + std::to_string(node.Height()));

  const uint64_t h_survive = 2;
  const std::string tip_before_id = *node.BlockHashAtHeightHex(La);
  std::ostringstream frag;
  frag << "{\n  \"network\": \"regtest\",\n";
  frag << "  \"tip_before\": { \"height\": " << La << ", \"id\": \"" << tip_before_id << "\" },\n";

  int32_t rc_before = -1;
  const std::string out_before = VerifyValid(node, tee, h_survive, "receipts_before", rc_before);
  frag << "  \"receipts_before\": [ { \"height\": " << h_survive << ", \"rc\": " << rc_before << ", \"out_id\": \""
       << out_before << "\" } ],\n";

  {
    auto span = [](const std::vector<uint8_t>& v) { return std::span<const uint8_t>(v.data(), v.size()); };
    uint64_t h_deep = 0;
    bool found_deep = false;
    for (uint64_t h = 1; h < count_before; ++h) {
      uint8_t scan[32]{};
      const int32_t src = node.VerifyServedHistoryReceipt(tee, h, std::nullopt, scan);
      if (src == 0 && tee.path_len >= 2) {
        h_deep = h;
        found_deep = true;
        break;
      }
    }
    Check(found_deep, "deeper_path: a claim height with a >= 2-word membership path exists on the frontier");
    if (found_deep) {
      Check(tee.path_len >= 2, "deeper_path: the served path is >= 2 sibling words");
      uint8_t od[32]{};
      const int32_t rc_deep = real->Verify(span(tee.vk),
                                           span(tee.tip),
                                           tee.height,
                                           span(tee.cum),
                                           span(tee.gr),
                                           span(tee.gid),
                                           span(tee.agg),
                                           h_deep,
                                           span(tee.claim),
                                           span(tee.pw),
                                           tee.path_len,
                                           od);
      Check(rc_deep == 0, "deeper_path: the unmutated >= 2-word receipt verifies rc 0 (real export)");
      std::vector<uint8_t> bad = tee.pw;
      bad[48 * 1 + 0] ^= 0x01;
      uint8_t ob[32]{};
      const int32_t rc_bad = real->Verify(span(tee.vk),
                                          span(tee.tip),
                                          tee.height,
                                          span(tee.cum),
                                          span(tee.gr),
                                          span(tee.gid),
                                          span(tee.agg),
                                          h_deep,
                                          span(tee.claim),
                                          span(bad),
                                          tee.path_len,
                                          ob);
      Check(rc_bad == 9, "deeper_path: a wrong INNER sibling is refused (rc 9 claim-position / membership break)");
      Log("  deeper_path: claim_height=" + std::to_string(h_deep) + " path_len=" + std::to_string(tee.path_len) +
          " rc_unmutated=" + std::to_string(rc_deep) + " rc_inner_mutation=" + std::to_string(rc_bad));
    }
  }

  const int old_active = node.Height();
  const int Fk = La;
  const std::string Fk_disp = *node.BlockHashAtHeightHex(Fk);
  const int depth = old_active - (Fk - 1);
  Check(node.InvalidateBlock(IdU256(Fk_disp)), "phase-2: invalidateblock at the aggregate tip");
  const auto tipN = node.GetBlockHeaderInfo(*node.BlockHashAtHeightHex(node.Height()));
  node.SetMockTime(static_cast<int64_t>(tipN.time) + 1000);
  node.KickProducerToTip();
  Check(node.MineTo(N + 2), "phase-2: mine a heavier competing branch past the old tip (real producer)");
  node.SetMockTime(0);
  node.WaitForProducerIdle();
  const bool have_agg2 = WaitUntil(
      [&] {
        auto s = node.LatestAggregateTip();
        return s && s->first != tip_before_id;
      },
      std::chrono::milliseconds(300000));
  Check(have_agg2, "phase-2: a NEW verified aggregate on the reorged branch (old tip abandoned)");
  auto sel2 = node.LatestAggregateTip();
  const uint64_t count_after = sel2 ? sel2->second : 0;
  const int Lb = static_cast<int>(count_after) - 1;
  Check(sel2 && WaitUntil([&] { return node.History()->Count() >= count_after; }, std::chrono::milliseconds(60000)),
        "phase-2: history archive reconciled onto the new branch");
  Log("  reorg depth=" + std::to_string(depth) + ", new aggregate tip height=" + std::to_string(Lb));
  frag << "  \"reorg\": { \"depth\": " << depth << ", \"new_tip\": { \"height\": " << Lb << ", \"id\": \""
       << (sel2 ? sel2->first : std::string()) << "\" } },\n";

  int32_t rc_after = -1;
  const std::string out_after = VerifyValid(node, tee, h_survive, "receipts_after", rc_after);
  const bool after_ok = (tee.calls > 0 && !tee.agg.empty());
  frag << "  \"receipts_after\": [ { \"height\": " << h_survive << ", \"rc\": " << rc_after << ", \"out_id\": \""
       << out_after << "\" } ],\n";

  int32_t rc_hge = -1, rc_wrong = -1;
  if (after_ok) {
    auto span = [](const std::vector<uint8_t>& v) { return std::span<const uint8_t>(v.data(), v.size()); };
    uint8_t o1[32]{}, o2[32]{};
    rc_hge = real->Verify(span(tee.vk),
                          span(tee.tip),
                          tee.height,
                          span(tee.cum),
                          span(tee.gr),
                          span(tee.gid),
                          span(tee.agg),
                          count_after,
                          span(tee.tip),
                          std::span<const uint8_t>(),
                          0,
                          o1);
    Check(rc_hge == 7, "negative height_ge_count: rc 7");
    rc_wrong = real->Verify(span(tee.vk),
                            span(tee.tip),
                            tee.height,
                            span(tee.cum),
                            span(tee.gr),
                            span(tee.gid),
                            span(tee.agg),
                            h_survive,
                            span(tee.tip),
                            span(tee.pw),
                            tee.path_len,
                            o2);
    Check(rc_wrong == 9, "negative recent_header_old_height: rc 9");
  } else {
    Check(false, "negatives: the after-capture inputs are available");
  }
  frag << "  \"negatives\": [ { \"case\": \"height_ge_count\", \"rc\": " << rc_hge
       << " }, { \"case\": \"recent_header_old_height\", \"rc\": " << rc_wrong << " } ],\n";

  const std::string outdir = [&dir]() -> std::string {
    if (const char* e = std::getenv("RECEIPT_REORG_OUTDIR"); e && *e)
      return e;
    return dir.string() + "-out";
  }();
  sfs::create_directories(outdir);
  const std::string logpath = outdir + "/receipt_after_reorg.log";
  {
    std::ofstream f(logpath, std::ios::binary);
    f << g_log;
  }
  frag << "  \"log_sha256\": \"" << Sha256Hex(g_log) << "\"\n}\n";
  const std::string jsonpath = outdir + "/receipt_after_reorg.json";
  {
    std::ofstream f(jsonpath, std::ios::binary);
    f << frag.str();
  }
  std::printf("  wrote %s\n  wrote %s\n", jsonpath.c_str(), logpath.c_str());

  node.WaitForProducerIdle();
  std::printf(g_fail ? "receipt_after_reorg_real_fold FAILED (%d)\n" : "receipt_after_reorg_real_fold OK\n", g_fail);
  return g_fail ? 1 : 0;
}
