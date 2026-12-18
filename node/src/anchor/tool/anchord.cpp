// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// specie-anchord: the Bitcoin-anchoring sidecar daemon (spec §12 item 6).
// Tracks Bitcoin's header chain through a Bitcoin RPC node, validating proof of work and the retarget
// itself (the RPC is trusted for delivery, never validity), and scans for Specie SPCA anchors. Each
// anchor must be Merkle-included in a self-validated header and buried at least D deep on the
// most-work chain. Verified candidates go to the Specie node's `submitanchor` RPC, which re-verifies.
// The sidecar is trusted for liveness and depth only.
// Usage: specie-anchord <btc_host> <btc_port> <btc_user:pass> <specie_host> <specie_port>
//   <specie_user:pass> <checkpoint_height> <checkpoint_header_80B_hex> [<confs=6>
//   [<interval_secs=30>]]
// checkpoint_height must be a Bitcoin retarget-boundary height (a multiple of 2016); the header is
// that block's raw 80 bytes as 160 hex characters. It is the weak-subjectivity root, so pick a
// deeply buried block.
// Anchors are published to Bitcoin mainnet, so the header powLimit is Bitcoin mainnet's.
// Its Bitcoin and Specie RPC I/O is checked against live daemons, not in the unit suite.

#include "anchor/anchor_feed.h"
#include "anchor/anchor_sync.h"
#include "anchor/bitcoin_rpc.h"
#include "anchor/bitcoin_spv.h"
#include "anchor/credential.h"
#include "anchor/curl_fetch.h"
#include "anchor/esplora_source.h"
#include "anchor/rpc_source.h"
#include "anchor/spv_chain.h"

#include <fstream>
#include <iterator>
#include <stdexcept>
#include <util/strencodings.h>

#include <memory>

#include <atomic>
#include <chrono>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <exception>
#include <span>
#include <algorithm>
#include <unistd.h>
#include <sys/wait.h>
#include <cerrno>
#include <string>
#include <thread>
#include <vector>

using namespace specie::anchor;
using namespace specie::spv;

namespace {
std::atomic<bool> g_stop{false};
void OnSignal(int) {
  g_stop.store(true);
}

std::string RawHex(const uint256& u) {
  return HexStr(std::vector<unsigned char>(u.begin(), u.end()));
}

}

int main(int argc, char** argv) {
  std::string spv_state_path;
  std::vector<std::string> pos_args;
  for (int i = 1; i < argc; ++i) {
    if (std::string(argv[i]) == "--spv-state" && i + 1 < argc) {
      spv_state_path = argv[++i];
      continue;
    }
    pos_args.emplace_back(argv[i]);
  }
  const int pargc = static_cast<int>(pos_args.size()) + 1;
  auto parg = [&](int idx) -> const char* {
    return idx == 0 ? argv[0] : pos_args[static_cast<size_t>(idx - 1)].c_str();
  };

  const bool esplora = (pargc >= 2 && std::string(parg(1)) == "--esplora");
  const int base = esplora ? 3 : 4;
  if ((esplora && pargc < 8) || (!esplora && pargc < 9)) {
    std::fprintf(
        stderr,
        "usage: %s [--spv-state <path>] <btc_host> <btc_port> <btc_user:pass> <specie_host> <specie_port> <specie_user:pass>\n"
        "          <checkpoint_height> <checkpoint_header_80B_hex> [<confs=6> [<interval_secs=30> [<btc_powlimit_32B_hex>]]]\n"
        "   or: %s [--spv-state <path>] --esplora <base_url> <specie_host> <specie_port> <specie_user:pass>\n"
        "          <checkpoint_height> <checkpoint_header_80B_hex> [<confs=6> [<interval_secs=30> [<btc_powlimit_32B_hex>]]]\n"
        "  --spv-state <path> persists and reloads the tracked Bitcoin SPV header chain across restarts.\n"
        "  --esplora tracks a public Esplora REST node (e.g. https://blockstream.info/api) via curl.\n"
        "  checkpoint_height must be a Bitcoin retarget-boundary height (multiple of 2016).\n"
        "  btc_powlimit: raw internal-byte-order hex of the Bitcoin powLimit; omit for Bitcoin MAINNET.\n"
        "  Either <user:pass> may be given as @<path> to read the credential from a FILE instead of the\n"
        "  command line — use @<datadir>/.cookie for the Specie node. argv is world-readable (ps,\n"
        "  /proc/<pid>/cmdline), so a literal credential is visible to every local user.\n",
        argv[0],
        argv[0]);
    return 2;
  }

  BitcoinRpcConfig btc;
  std::string esplora_url;
  if (esplora) {
    esplora_url = parg(2);
  } else {
    btc.host = parg(1);
    btc.port = static_cast<uint16_t>(std::atoi(parg(2)));
  }

  BitcoinRpcConfig spc;
  spc.host = parg(base);
  spc.port = static_cast<uint16_t>(std::atoi(parg(base + 1)));
  try {
    if (!esplora)
      btc.credential = ResolveCredential(parg(3));
    spc.credential = ResolveCredential(parg(base + 2));
  } catch (const std::exception& e) {
    std::fprintf(stderr, "FATAL: %s\n", e.what());
    return 1;
  }
  const int64_t cp_height = std::atoll(parg(base + 3));
  const std::string cp_hex = parg(base + 4);
  const int confs = (pargc >= base + 6) ? std::atoi(parg(base + 5)) : 6;
  const int interval = (pargc >= base + 7) ? std::atoi(parg(base + 6)) : 30;

  SpvChainParams spv_params;
  if (pargc >= base + 8) {
    const auto pb = ParseHex(parg(base + 7));
    if (pb.size() != 32) {
      std::fprintf(stderr, "ERROR: btc_powlimit must be 32 bytes (64 hex)\n");
      return 2;
    }
    std::memcpy(spv_params.pow_limit.begin(), pb.data(), 32);
  }

  const auto cpb = ParseHex(cp_hex);
  const auto cp = BtcHeaderFromBytes(std::span<const uint8_t>(cpb.data(), cpb.size()));
  if (!cp) {
    std::fprintf(stderr, "ERROR: checkpoint header must be exactly 80 bytes (160 hex)\n");
    return 2;
  }

  std::signal(SIGINT, OnSignal);
  std::signal(SIGTERM, OnSignal);

  try {
    SpvHeaderChain chain(*cp, cp_height, spv_params);
    if (!spv_state_path.empty()) {
      const size_t restored = LoadSpvChainFromFile(chain, spv_state_path);
      if (restored > 0) {
        std::fprintf(stderr,
                     "specie-anchord: restored %zu persisted SPV header(s) from %s (tip=%lld)\n",
                     restored,
                     spv_state_path.c_str(),
                     (long long)chain.TipHeight());
      }
    }
    AnchorSyncer syncer(chain, confs, esplora ? 50 : 0);
    BitcoinRpc spc_rpc(spc);

    AnchorMagic expected_magic = ANCHOR_MAGIC_MAINNET;
    std::string specie_chain;
    try {
      const UniValue bci = spc_rpc.Call("getblockchaininfo");
      if (bci.isObject() && bci["chain"].isStr()) {
        specie_chain = bci["chain"].get_str();
        const auto m = AnchorMagicForNetwork(specie_chain);
        if (!m) {
          std::fprintf(stderr,
                       "specie-anchord: unrecognized Specie chain '%s' from getblockchaininfo\n",
                       specie_chain.c_str());
          return 1;
        }
        expected_magic = *m;
      }
    } catch (const std::exception& e) {
      std::fprintf(stderr,
                   "specie-anchord: warning: getblockchaininfo failed (%s); defaulting to SPCA magic\n",
                   e.what());
    }
    if (specie_chain != "regtest" && confs < 6) {
      std::fprintf(stderr,
                   "FATAL: confs=%d is below the minimum 6 confirmations required on %s\n",
                   confs,
                   specie_chain.empty() ? "non-regtest" : specie_chain.c_str());
      return 2;
    }
    try {
      const UniValue fi = spc_rpc.Call("getfinalityinfo");
      if (fi.isObject() && fi["btc_anchoring_configured"].isTrue()) {
        const int64_t node_cp_h =
            fi["btc_spv_checkpoint_height"].isNum() ? fi["btc_spv_checkpoint_height"].getInt<int64_t>() : -1;
        const std::string node_cp_hash =
            fi["btc_spv_checkpoint_hash"].isStr() ? fi["btc_spv_checkpoint_hash"].get_str() : "";
        const std::string our_cp_hash = cp->Hash().GetHex();
        if (node_cp_h != cp_height || (!node_cp_hash.empty() && node_cp_hash != our_cp_hash)) {
          std::fprintf(stderr,
                       "FATAL: Bitcoin checkpoint mismatch with specied (sidecar height=%lld hash=%s vs node "
                       "height=%lld hash=%s)\n",
                       (long long)cp_height,
                       our_cp_hash.c_str(),
                       (long long)node_cp_h,
                       node_cp_hash.c_str());
          return 2;
        }
      }
    } catch (const std::exception& e) {
      std::fprintf(stderr, "specie-anchord: warning: checkpoint check via getfinalityinfo skipped (%s)\n", e.what());
    }

    std::unique_ptr<BitcoinRpc> btc_rpc;
    std::unique_ptr<BitcoinSource> source;
    if (esplora) {
      const std::string url = esplora_url;
      source = std::make_unique<EsploraSource>([url](const std::string& path) { return CurlGet(url + path); },
                                               EsploraSource::kMaxBlockTxScan,
                                               expected_magic);
    } else {
      btc_rpc = std::make_unique<BitcoinRpc>(btc);
      source = std::make_unique<RpcBitcoinSource>(*btc_rpc, expected_magic);
    }

    std::fprintf(stderr,
                 "specie-anchord: tracking Bitcoin via %s from checkpoint height %lld; D=%d confs; "
                 "polling every %ds; submitting to Specie %s:%u\n",
                 esplora ? ("Esplora " + esplora_url).c_str() : "bitcoind RPC",
                 (long long)cp_height,
                 confs,
                 interval,
                 spc.host.c_str(),
                 spc.port);

    std::vector<specie::anchor::SurfacedAnchor> retry;
    constexpr size_t kMaxRetry = 256;
    int64_t node_btc_tip = cp_height;
    uint256 node_btc_tip_hash = chain.ActiveHashAt(cp_height).value_or(uint256());
    constexpr int64_t kBaseOverlap = 6;
    int64_t reorg_overlap = kBaseOverlap;
    while (!g_stop.load()) {
      try {
        auto surfaced = syncer.Poll(*source);
        if (!spv_state_path.empty() && !SaveSpvChainToFile(chain, spv_state_path)) {
          std::fprintf(stderr, "specie-anchord: warning: failed to save SPV state to %s\n", spv_state_path.c_str());
        }
        if (!retry.empty()) {
          surfaced.insert(surfaced.begin(), retry.begin(), retry.end());
          retry.clear();
        }
        constexpr int64_t kFeedChunk = 2000;
        specie::anchor::FeedNodeHeaders(
            chain.TipHeight(),
            cp_height,
            node_btc_tip,
            node_btc_tip_hash,
            reorg_overlap,
            kBaseOverlap,
            kFeedChunk,
            [&](int64_t h) { return chain.ActiveHashAt(h); },
            [&](int64_t h) -> std::optional<std::vector<uint8_t>> {
              const auto hh = chain.ActiveHashAt(h);
              if (!hh)
                return std::nullopt;
              const auto hdr = chain.GetHeader(*hh);
              if (!hdr)
                return std::nullopt;
              return BtcHeaderToBytes(*hdr);
            },
            [] { return g_stop.load(); },
            [&](const std::vector<std::vector<uint8_t>>& chunk) -> std::optional<specie::anchor::FeedChunkResult> {
              UniValue hs(UniValue::VARR);
              for (const auto& hb : chunk)
                hs.push_back(HexStr(hb));
              UniValue fp(UniValue::VARR);
              fp.push_back(hs);
              try {
                const UniValue fres = spc_rpc.Call("submitbtcheaders", fp);
                specie::anchor::FeedChunkResult r;
                r.accepted = fres["accepted"].isNum() ? fres["accepted"].getInt<int64_t>() : 0;
                r.tip_height = fres["tip_height"].isNum() ? fres["tip_height"].getInt<int64_t>() : node_btc_tip;
                r.tip_hash = fres["tip_hash"].isStr()
                                 ? uint256::FromHex(fres["tip_hash"].get_str()).value_or(node_btc_tip_hash)
                                 : node_btc_tip_hash;
                return r;
              } catch (const std::exception&) {
                return std::nullopt;
              }
            });
        auto submit = [&](const specie::anchor::SurfacedAnchor& s) -> specie::anchor::SubmitOutcome {
          try {
            UniValue p(UniValue::VARR);
            p.push_back(HexStr(BtcHeaderToBytes(s.btc_header)));
            p.push_back(HexStr(s.raw_tx));
            UniValue branch(UniValue::VARR);
            for (const auto& sib : s.merkle_branch)
              branch.push_back(RawHex(sib));
            p.push_back(branch);
            p.push_back(static_cast<int>(s.merkle_position));
            p.push_back(confs);
            const UniValue res = spc_rpc.Call("submitanchor", p);
            specie::anchor::SubmitOutcome o;
            o.status = res["status"].isStr() ? res["status"].get_str() : "";
            o.advanced = res["advanced"].isBool() && res["advanced"].get_bool();
            if (specie::anchor::IsAnchorSubmitTerminal(o.status, o.advanced))
              std::printf("submitted anchor H=%llu id=%s -> status=%s advanced=%s floor=%s\n",
                          (unsigned long long)s.verified.anchor.height,
                          HexStr(s.verified.anchor.id).c_str(),
                          o.status.empty() ? "?" : o.status.c_str(),
                          o.advanced ? "yes" : "no",
                          res["finality_floor"].isNum() ? res["finality_floor"].getValStr().c_str() : "?");
            else
              std::fprintf(stderr,
                           "anchor H=%llu not final yet (status=%s) -> retry next poll\n",
                           (unsigned long long)s.verified.anchor.height,
                           o.status.empty() ? "?" : o.status.c_str());
            return o;
          } catch (const std::exception& e) {
            std::fprintf(stderr,
                         "submit failed for H=%llu (retry next poll): %s\n",
                         (unsigned long long)s.verified.anchor.height,
                         e.what());
            return specie::anchor::SubmitOutcome{"", false, true};
          }
        };
        std::vector<specie::anchor::SurfacedAnchor> retry_dropped;
        retry = specie::anchor::SubmitBatch(surfaced, kMaxRetry, submit, &retry_dropped);
        if (!retry_dropped.empty()) {
          std::fprintf(stderr,
                       "anchor retry backlog full (cap %zu): %zu anchor(s) dropped from the fast "
                       "path this poll and requeued for re-ingest (recoverable)\n",
                       kMaxRetry,
                       retry_dropped.size());
          for (const auto& d : retry_dropped)
            syncer.RequestReingest(d.verified.btc_block_hash, d.verified.btc_txid);
        }
        const int64_t bad_h = syncer.LastBadHeaderHeight();
        char fetch_note[320] = {0};
        if (syncer.LastPollFetchFailures() > 0) {
          std::snprintf(fetch_note,
                        sizeof fetch_note,
                        " (first @%lld: %.200s)",
                        (long long)syncer.LastPollFetchHeight(),
                        syncer.LastPollFetchReason().c_str());
        }
        char guard_note[160] = {0};
        if (syncer.LastPollRejectedInclusion() > 0 || syncer.LastPollDroppedForBudget() > 0)
          std::snprintf(guard_note,
                        sizeof guard_note,
                        " rejected=%zu budget_drop=%zu pending_bytes=%zu",
                        syncer.LastPollRejectedInclusion(),
                        syncer.LastPollDroppedForBudget(),
                        syncer.PendingBytes());
        std::fprintf(stderr,
                     "poll: btc_tracked_tip=%lld pending=%zu retry=%zu fetch_fail=%zu%s%s%s\n",
                     (long long)chain.TipHeight(),
                     syncer.PendingCount(),
                     retry.size(),
                     syncer.LastPollFetchFailures(),
                     fetch_note,
                     guard_note,
                     bad_h >= 0 && bad_h >= chain.TipHeight()
                         ? "  [STALLED: the source served an INVALID header at the tip — no progress "
                           "until it serves a valid one; the finality floor is frozen]"
                         : "");
      } catch (const std::exception& e) {
        std::fprintf(stderr, "poll error (will retry): %s\n", e.what());
      }
      for (int slept = 0; slept < interval && !g_stop.load(); ++slept)
        std::this_thread::sleep_for(std::chrono::seconds(1));
    }
    std::fprintf(stderr, "specie-anchord: stopped.\n");
    return 0;
  } catch (const std::exception& e) {
    std::fprintf(stderr, "FATAL: %s\n", e.what());
    return 1;
  }
}
