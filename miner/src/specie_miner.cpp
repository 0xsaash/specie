// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Standalone multi-threaded CPU miner for Specie over JSON-RPC.
// Polls getaggproofinfo, getblocktemplate, getbestblockhash and submitblock, rolls extraNonce with
// the Word 0..3 Poseidon2 midstate, rotates XMSS owners by block height, and retries failed submits.

#include <bitcoin-build-config.h>  // IWYU pragma: keep

#include <chainparamsbase.h>
#include <chainstate/blake3_pow.hpp>
#include <chainstate/block.hpp>
#include <clientversion.h>
#include <common/args.h>
#include <common/system.h>
#include <miner_core.hpp>
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <tinyformat.h>
#include <univalue.h>
#include <util/chaintype.h>
#include <util/http_client.h>
#include <util/specie_networks.h>
#include <util/specie_rpc_port.h>
#include <util/strencodings.h>
#include <util/string.h>
#include <util/translation.h>

#include <algorithm>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <csignal>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <iostream>
#include <mutex>
#include <optional>
#include <random>
#include <string>
#include <thread>
#include <utility>
#include <vector>

const TranslateFn G_TRANSLATION_FUN{nullptr};

namespace {

constexpr const char* kDefaultRpcConnect = "127.0.0.1";
constexpr int kDefaultHttpTimeoutSec = 30;
constexpr int kTipPollTimeoutSec = 3;
constexpr int64_t kDefaultPollMs = 2000;
constexpr int64_t kDefaultRefreshSec = 15;
constexpr uint64_t kWorkChunkSize = 4096;

std::atomic<bool> g_shutdown{false};

void HandleSignal(int) {
  g_shutdown.store(true, std::memory_order_relaxed);
}

void SetupMinerArgs(ArgsManager& args) {
  SetupHelpOptions(args);
  SetupChainParamsBaseOptions(args);
  args.AddArg("-version", "Print version and exit", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
  args.AddArg("-datadir=<dir>",
              "Specify data directory for cookie/config lookup (default: ./specie-data)",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::OPTIONS);
  args.AddArg("-conf=<file>",
              "Specify configuration file (default: specie.conf)",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::OPTIONS);
  args.AddArg("-rpcconnect=<ip>",
              strprintf("Send RPC commands to node running on <ip> (default: %s)", kDefaultRpcConnect),
              ArgsManager::ALLOW_ANY,
              OptionsCategory::CONNECTION);
  args.AddArg("-rpcport=<port>",
              "Connect to JSON-RPC on <port> (default: 9591 mainnet, 19591 testnet, 29591 regtest)",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::CONNECTION);
  args.AddArg("-rpcuser=<user>",
              "Username for JSON-RPC connections",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::CONNECTION);
  args.AddArg("-rpcpassword=<pw>",
              "Password for JSON-RPC connections (if omitted, cookie authentication is used)",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::CONNECTION);
  args.AddArg("-rpccookiefile=<loc>",
              "Location of the auth cookie (default: data dir/.cookie)",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::CONNECTION);
  args.AddArg("-rpcclienttimeout=<n>",
              strprintf("HTTP timeout in seconds (default: %d)", kDefaultHttpTimeoutSec),
              ArgsManager::ALLOW_ANY,
              OptionsCategory::CONNECTION);
  args.AddArg("-owner=<96-hex>",
              "Canonical 48-byte (96 hex) coinbase owner Word; repeatable or comma-separated for XMSS rotation",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::OPTIONS);
  args.AddArg("-ownerfile=<path>",
              "File with one canonical 96-hex owner Word per line ('#' comments allowed)",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::OPTIONS);
  args.AddArg("-rotateblocks=<n>",
              strprintf("Rotate to the next owner address every <n> block heights (default: %u; XMSS H=16 cap is %u)",
                        static_cast<unsigned>(specie::miner::kDefaultRotateBlocks),
                        static_cast<unsigned>(specie::miner::kXmssLeavesPerOwner)),
              ArgsManager::ALLOW_ANY,
              OptionsCategory::OPTIONS);
  args.AddArg("-split-owner=<96-hex>",
              "Optional canonical 48-byte (96 hex) secondary coinbase owner Word for a two-output reward split",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::OPTIONS);
  args.AddArg("-split-pct=<1..99>",
              "Whole-percent share of the block reward paid to -split-owner (mutually exclusive with -split-bps)",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::OPTIONS);
  args.AddArg("-split-bps=<1..9999>",
              "Basis-points share of the block reward paid to -split-owner (e.g. 250 = 2.5%; mutually exclusive with "
              "-split-pct)",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::OPTIONS);
  args.AddArg("-threads=<n>",
              "Number of worker threads (default: hardware concurrency)",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::OPTIONS);
  args.AddArg("-pollms=<n>",
              strprintf("Tip-check and backoff poll interval in milliseconds (default: %d, min: 100)",
                        static_cast<int>(kDefaultPollMs)),
              ArgsManager::ALLOW_ANY,
              OptionsCategory::OPTIONS);
  args.AddArg("-refreshsec=<n>",
              strprintf("Template refresh interval in seconds when tip has not moved (default: %d)",
                        static_cast<int>(kDefaultRefreshSec)),
              ArgsManager::ALLOW_ANY,
              OptionsCategory::OPTIONS);
  args.AddArg("-maxblocks=<n>",
              "Stop cleanly after mining <n> accepted blocks (default: 0 = unlimited)",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::OPTIONS);
  args.AddArg("-benchmark",
              "Run a 5-second local multi-threaded PoW benchmark (no node required) and exit",
              ArgsManager::ALLOW_ANY,
              OptionsCategory::OPTIONS);
}

struct RpcConfig {
  std::string host;
  uint16_t port{specie::RPC_PORT_MAIN};
  std::string user;
  std::string password;
  std::chrono::seconds timeout{kDefaultHttpTimeoutSec};
};

struct RpcOutcome {
  bool ok{false};
  bool auth_error{false};
  bool transport_error{false};
  int rpc_code{0};
  std::string error;
  UniValue result;
};

RpcOutcome RpcCall(const RpcConfig& cfg, const std::string& method, const UniValue& params) {
  RpcOutcome out;
  std::string creds;
  if (cfg.password.empty()) {
    const AuthCookieResult res = GetAuthCookie(creds);
    if (res != AuthCookieResult::Ok) {
      out.auth_error = true;
      out.error = "failed to read RPC auth cookie (pass -datadir, -rpccookiefile, or -rpcuser/-rpcpassword)";
      return out;
    }
  } else {
    creds = cfg.user + ":" + cfg.password;
  }

  const std::pair<std::string, std::string> headers[]{
      {"Content-Type", "application/json"},
      {"Authorization", "Basic " + EncodeBase64(creds)},
  };
  const std::string body = JSONRPCRequestObj(method, params, "1").write() + "\n";

  specie::http::HTTPResponse resp;
  try {
    specie::http::HTTPClient client{specie::http::HTTPClient::Connect(cfg.host, cfg.port, cfg.timeout)};
    resp = client.Post("/", headers, body);
  } catch (const specie::http::CConnectionFailed& e) {
    out.transport_error = true;
    out.error = e.what();
    return out;
  } catch (const std::exception& e) {
    out.transport_error = true;
    out.error = e.what();
    return out;
  }

  if (resp.status == HTTP_UNAUTHORIZED) {
    out.auth_error = true;
    out.error = "RPC authorization failed (HTTP 401)";
    return out;
  }
  if (resp.body.empty()) {
    out.transport_error = true;
    out.error = strprintf("empty RPC response (HTTP %d)", resp.status);
    return out;
  }

  UniValue reply;
  if (!reply.read(resp.body) || !reply.isObject()) {
    out.error = "malformed JSON-RPC reply";
    return out;
  }
  const UniValue& err = reply.find_value("error");
  if (!err.isNull()) {
    if (err.isObject()) {
      const UniValue& code = err.find_value("code");
      const UniValue& msg = err.find_value("message");
      if (code.isNum())
        out.rpc_code = code.getInt<int>();
      out.error = msg.isStr() ? msg.get_str() : err.write();
    } else {
      out.error = err.write();
    }
    return out;
  }
  out.ok = true;
  out.result = reply.find_value("result");
  return out;
}

std::string FormatHashrate(double hps) {
  if (hps >= 1e6)
    return strprintf("%.2f MH/s", hps / 1e6);
  if (hps >= 1e3)
    return strprintf("%.2f kH/s", hps / 1e3);
  return strprintf("%.0f H/s", hps);
}

void SleepInterruptible(std::chrono::milliseconds total) {
  const auto deadline = std::chrono::steady_clock::now() + total;
  while (!g_shutdown.load(std::memory_order_relaxed)) {
    const auto now = std::chrono::steady_clock::now();
    if (now >= deadline)
      break;
    const auto rem = std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now);
    std::this_thread::sleep_for(std::min<std::chrono::milliseconds>(rem, std::chrono::milliseconds(50)));
  }
}

struct RoundWake {
  std::mutex mu;
  std::condition_variable cv;
  bool found{false};
  bool tip_changed{false};
  uint64_t winning_xn{0};
  uint256 winning_hash;
};

struct TipWatcher {
  RpcConfig tip_rpc;
  std::chrono::milliseconds poll_interval;
  RoundWake* wake{nullptr};

  std::mutex mu;
  std::condition_variable cv;
  bool stop{false};
  bool watching{false};
  uint64_t gen{0};
  std::string expected_prev_hash;
  std::thread worker;

  TipWatcher(const RpcConfig& base_rpc, int64_t poll_ms, RoundWake* round_wake)
      : tip_rpc(base_rpc), poll_interval(poll_ms), wake(round_wake) {
    tip_rpc.timeout = std::min(tip_rpc.timeout, std::chrono::seconds(kTipPollTimeoutSec));
    worker = std::thread([this]() { Run(); });
  }

  ~TipWatcher() { Stop(); }

  void StartRound(const std::string& prev_hash) {
    {
      std::lock_guard<std::mutex> lk(mu);
      watching = true;
      ++gen;
      expected_prev_hash = prev_hash;
    }
    cv.notify_one();
  }

  void EndRound() {
    std::lock_guard<std::mutex> lk(mu);
    watching = false;
    ++gen;
  }

  void Stop() {
    {
      std::lock_guard<std::mutex> lk(mu);
      if (stop)
        return;
      stop = true;
      watching = false;
      ++gen;
    }
    cv.notify_all();
    if (worker.joinable())
      worker.join();
  }

private:
  void Run() {
    std::unique_lock<std::mutex> lk(mu);
    while (!stop && !g_shutdown.load(std::memory_order_relaxed)) {
      if (!watching) {
        cv.wait_for(lk, std::chrono::milliseconds(50), [&]() {
          return stop || watching || g_shutdown.load(std::memory_order_relaxed);
        });
        continue;
      }
      const uint64_t round_gen = gen;
      const std::string expected = expected_prev_hash;
      const bool interrupted = cv.wait_for(lk, poll_interval, [&]() {
        return stop || !watching || gen != round_gen || g_shutdown.load(std::memory_order_relaxed);
      });
      if (interrupted || stop || !watching || gen != round_gen || g_shutdown.load(std::memory_order_relaxed))
        continue;

      lk.unlock();
      const RpcOutcome tip = RpcCall(tip_rpc, "getbestblockhash", UniValue(UniValue::VARR));
      lk.lock();

      if (stop || !watching || gen != round_gen)
        continue;
      if (tip.ok && tip.result.isStr() && tip.result.get_str() != expected) {
        watching = false;
        lk.unlock();
        {
          std::lock_guard<std::mutex> wlk(wake->mu);
          wake->tip_changed = true;
        }
        wake->cv.notify_all();
        lk.lock();
      }
    }
  }
};

int RunBenchmark(unsigned threads) {
  CBlockHeader hdr;
  hdr.SetNull();
  hdr.nVersion = 1;
  hdr.nBits = 0x1e010000;
  hdr.nTime = 1893456000;
  hdr.rulesVersion = 1;
  std::memset(hdr.stateRoot.begin(), 0x11, 48);
  std::memset(hdr.ringRoot.begin(), 0x22, 48);
  std::memset(hdr.executionRoot.begin(), 0x33, 48);
  std::memset(hdr.bridgeRoot.begin(), 0x44, 48);

  const auto ms = specie::crypto::PrepareExtraNonceMidstate(hdr);
  if (!ms) {
    std::fprintf(stderr, "specie-miner: failed to prepare benchmark midstate\n");
    return EXIT_FAILURE;
  }

  std::printf("specie-miner benchmark: %u thread(s), 5s (Word 0..3 Poseidon2 midstate, extraNonce roll)...\n", threads);
  std::fflush(stdout);

  std::atomic<bool> stop{false};
  std::atomic<uint64_t> attempts{0};
  const arith_uint256 impossible_target(0);

  std::vector<std::thread> workers;
  workers.reserve(threads);
  const auto t0 = std::chrono::steady_clock::now();
  for (unsigned t = 0; t < threads; ++t) {
    workers.emplace_back([&, t]() {
      uint64_t xn = (static_cast<uint64_t>(t) + 1u) << 40u;
      uint64_t found_xn = 0;
      uint256 found_hash;
      while (!stop.load(std::memory_order_relaxed) && !g_shutdown.load(std::memory_order_relaxed)) {
        specie::miner::MineRange(*ms, impossible_target, xn, kWorkChunkSize, stop, found_xn, found_hash, attempts);
        xn += kWorkChunkSize;
      }
    });
  }

  SleepInterruptible(std::chrono::seconds(5));
  stop.store(true, std::memory_order_relaxed);
  for (auto& w : workers)
    w.join();
  const auto t1 = std::chrono::steady_clock::now();
  const double secs = std::chrono::duration<double>(t1 - t0).count();
  const uint64_t total = attempts.load(std::memory_order_relaxed);
  const double hps = secs > 0.0 ? static_cast<double>(total) / secs : 0.0;
  std::printf("specie-miner benchmark: %llu hashes in %.2fs -> %s (%.0f H/s per thread)\n",
              static_cast<unsigned long long>(total),
              secs,
              FormatHashrate(hps).c_str(),
              hps / static_cast<double>(threads));
  return EXIT_SUCCESS;
}

}

int main(int argc, char* argv[]) {
  std::signal(SIGINT, HandleSignal);
  std::signal(SIGTERM, HandleSignal);

  SetupMinerArgs(gArgs);
  std::string error;
  if (!gArgs.ParseParameters(argc, argv, error)) {
    std::fprintf(stderr, "specie-miner: error parsing command line: %s\n", error.c_str());
    return EXIT_FAILURE;
  }

  if (gArgs.GetBoolArg("-version", false)) {
    std::printf("specie-miner %d.%d.%d\n", CLIENT_VERSION_MAJOR, CLIENT_VERSION_MINOR, CLIENT_VERSION_BUILD);
    return EXIT_SUCCESS;
  }
  if (HelpRequested(gArgs)) {
    std::printf("specie-miner %d.%d.%d - standalone multi-threaded CPU miner for Specie\n\n"
                "Usage: specie-miner [options] -owner=<96-hex>\n"
                "or:    specie-miner [options] -ownerfile=<path>\n"
                "or:    specie-miner -benchmark [-threads=<n>]\n\n%s",
                CLIENT_VERSION_MAJOR,
                CLIENT_VERSION_MINOR,
                CLIENT_VERSION_BUILD,
                gArgs.GetHelpMessage().c_str());
    return EXIT_SUCCESS;
  }

  const unsigned hw = std::max(1u, std::thread::hardware_concurrency());
  const int64_t threads_arg = gArgs.GetIntArg("-threads", static_cast<int64_t>(hw));
  if (threads_arg < 1 || threads_arg > 1024) {
    std::fprintf(stderr, "specie-miner: -threads must be between 1 and 1024\n");
    return EXIT_FAILURE;
  }
  const unsigned threads = static_cast<unsigned>(threads_arg);

  if (gArgs.GetBoolArg("-benchmark", false))
    return RunBenchmark(threads);

  const bool datadir_explicit = gArgs.IsArgSet("-datadir");
  gArgs.SoftSetArg("-datadir", "./specie-data");
  if (datadir_explicit && !CheckDataDirOption(gArgs)) {
    std::fprintf(stderr,
                 "specie-miner: specified data directory \"%s\" does not exist\n",
                 gArgs.GetArg("-datadir", "").c_str());
    return EXIT_FAILURE;
  }
  const bool conf_explicit = gArgs.IsArgSet("-conf");
  if (!conf_explicit)
    gArgs.SoftSetArg("-conf", "specie.conf");
  if (CheckDataDirOption(gArgs) || fs::PathFromString(gArgs.GetArg("-conf", "")).is_absolute()) {
    if (!gArgs.ReadConfigFiles(error, true)) {
      if (conf_explicit || fs::exists(gArgs.GetConfigFilePath())) {
        std::fprintf(stderr, "specie-miner: error reading configuration file: %s\n", error.c_str());
        return EXIT_FAILURE;
      }
    }
  }

  try {
    if (!specie::IsSpecieNetwork(gArgs.GetChainType())) {
      std::fprintf(stderr, "specie-miner: %s\n", specie::kUnsupportedNetworkError);
      return EXIT_FAILURE;
    }
    SelectBaseParams(gArgs.GetChainType());
  } catch (const std::exception& e) {
    std::fprintf(stderr, "specie-miner: %s\n", e.what());
    return EXIT_FAILURE;
  }

  std::vector<std::string> owners;
  for (const std::string& raw_arg : gArgs.GetArgs("-owner")) {
    size_t start = 0;
    while (start <= raw_arg.size()) {
      const size_t comma = raw_arg.find(',', start);
      const std::string token =
          util::TrimString(comma == std::string::npos ? raw_arg.substr(start) : raw_arg.substr(start, comma - start));
      if (!token.empty()) {
        std::string verr;
        if (!specie::miner::ValidateOwnerHex(token, verr)) {
          std::fprintf(stderr, "specie-miner: invalid -owner: %s\n", verr.c_str());
          return EXIT_FAILURE;
        }
        owners.push_back(token);
      }
      if (comma == std::string::npos)
        break;
      start = comma + 1;
    }
  }
  if (gArgs.IsArgSet("-ownerfile")) {
    std::string ferr;
    if (!specie::miner::LoadOwnerFile(gArgs.GetPathArg("-ownerfile"), owners, ferr)) {
      std::fprintf(stderr, "specie-miner: %s\n", ferr.c_str());
      return EXIT_FAILURE;
    }
  }
  if (owners.empty()) {
    std::fprintf(stderr, "specie-miner: at least one -owner=<96-hex> or -ownerfile=<path> is required\n");
    return EXIT_FAILURE;
  }

  const int64_t rotate_arg =
      gArgs.GetIntArg("-rotateblocks", static_cast<int64_t>(specie::miner::kDefaultRotateBlocks));
  if (rotate_arg < 1) {
    std::fprintf(stderr, "specie-miner: -rotateblocks must be >= 1\n");
    return EXIT_FAILURE;
  }
  const uint64_t rotate_blocks = static_cast<uint64_t>(rotate_arg);
  if (rotate_blocks > specie::miner::kXmssLeavesPerOwner) {
    std::fprintf(stderr,
                 "specie-miner: WARNING: -rotateblocks=%llu exceeds the XMSS H=16 per-address cap of %llu leaves\n",
                 static_cast<unsigned long long>(rotate_blocks),
                 static_cast<unsigned long long>(specie::miner::kXmssLeavesPerOwner));
  }
  if (owners.size() == 1) {
    std::fprintf(stderr,
                 "specie-miner: note: mining to a single owner address (XMSS H=16 cap is %llu signatures; "
                 "provide multiple addresses via -ownerfile for long-running rotation)\n",
                 static_cast<unsigned long long>(specie::miner::kXmssLeavesPerOwner));
  }
  specie::miner::OwnerRotator rotator(std::move(owners), rotate_blocks);

  std::string split_owner;
  uint32_t split_bps = 0;
  const bool has_split_owner = gArgs.IsArgSet("-split-owner");
  const bool has_split_pct = gArgs.IsArgSet("-split-pct");
  const bool has_split_bps = gArgs.IsArgSet("-split-bps");
  if (has_split_pct && has_split_bps) {
    std::fprintf(stderr, "specie-miner: -split-pct and -split-bps are mutually exclusive\n");
    return EXIT_FAILURE;
  }
  if (has_split_owner != (has_split_pct || has_split_bps)) {
    std::fprintf(stderr, "specie-miner: -split-owner must be paired with -split-pct=<1..99> or -split-bps=<1..9999>\n");
    return EXIT_FAILURE;
  }
  if (has_split_owner) {
    split_owner = util::TrimString(gArgs.GetArg("-split-owner", ""));
    std::string verr;
    if (!specie::miner::ValidateOwnerHex(split_owner, verr)) {
      std::fprintf(stderr, "specie-miner: invalid -split-owner: %s\n", verr.c_str());
      return EXIT_FAILURE;
    }
    if (has_split_pct) {
      const auto pct = ToIntegral<int64_t>(util::TrimString(gArgs.GetArg("-split-pct", "")));
      if (!pct || *pct < 1 || *pct > 99) {
        std::fprintf(stderr, "specie-miner: -split-pct must be an integer between 1 and 99\n");
        return EXIT_FAILURE;
      }
      split_bps = static_cast<uint32_t>(*pct * 100);
    } else {
      const auto bps = ToIntegral<int64_t>(util::TrimString(gArgs.GetArg("-split-bps", "")));
      if (!bps || *bps < 1 || *bps > 9999) {
        std::fprintf(stderr, "specie-miner: -split-bps must be an integer between 1 and 9999\n");
        return EXIT_FAILURE;
      }
      split_bps = static_cast<uint32_t>(*bps);
    }
  }

  const int64_t poll_ms = std::clamp<int64_t>(gArgs.GetIntArg("-pollms", kDefaultPollMs), 100, 60000);
  const int64_t refresh_sec = std::clamp<int64_t>(gArgs.GetIntArg("-refreshsec", kDefaultRefreshSec), 1, 3600);
  const int64_t max_blocks_arg = gArgs.GetIntArg("-maxblocks", 0);
  if (max_blocks_arg < 0) {
    std::fprintf(stderr, "specie-miner: -maxblocks must be >= 0\n");
    return EXIT_FAILURE;
  }
  const uint64_t max_blocks = static_cast<uint64_t>(max_blocks_arg);

  RpcConfig rpc;
  const std::string rpcconnect_str = gArgs.GetArg("-rpcconnect", kDefaultRpcConnect);
  rpc.port = specie::SpecieDefaultRpcPort(gArgs.GetChainType());
  {
    uint16_t connect_port = 0;
    if (!SplitHostPort(rpcconnect_str, connect_port, rpc.host)) {
      std::fprintf(stderr, "specie-miner: invalid -rpcconnect: %s\n", rpcconnect_str.c_str());
      return EXIT_FAILURE;
    }
    if (connect_port != 0)
      rpc.port = connect_port;
  }
  if (const auto port_str = gArgs.GetArg("-rpcport")) {
    const uint16_t p = ToIntegral<uint16_t>(*port_str).value_or(0);
    if (p == 0) {
      std::fprintf(stderr, "specie-miner: invalid -rpcport: %s\n", port_str->c_str());
      return EXIT_FAILURE;
    }
    rpc.port = p;
  }
  rpc.user = gArgs.GetArg("-rpcuser", "");
  rpc.password = gArgs.GetArg("-rpcpassword", "");
  const int64_t timeout_sec = std::max<int64_t>(1, gArgs.GetIntArg("-rpcclienttimeout", kDefaultHttpTimeoutSec));
  rpc.timeout = std::chrono::seconds(timeout_sec);

  RpcConfig short_rpc = rpc;
  short_rpc.timeout = std::min(rpc.timeout, std::chrono::seconds(kTipPollTimeoutSec));

  std::printf("specie-miner %d.%d.%d starting: rpc=%s:%u chain=%s threads=%u owners=%zu rotate=%llu%s\n",
              CLIENT_VERSION_MAJOR,
              CLIENT_VERSION_MINOR,
              CLIENT_VERSION_BUILD,
              rpc.host.c_str(),
              static_cast<unsigned>(rpc.port),
              ChainTypeToString(gArgs.GetChainType()).c_str(),
              threads,
              rotator.Size(),
              static_cast<unsigned long long>(rotator.RotateEvery()),
              split_bps > 0 ? strprintf(" split=%ubps", static_cast<unsigned>(split_bps)).c_str() : "");
  std::fflush(stdout);

  std::random_device rd;
  std::mt19937_64 rng((static_cast<uint64_t>(rd()) << 32u) ^ static_cast<uint64_t>(rd()));

  RoundWake wake;
  TipWatcher tip_watcher(rpc, poll_ms, &wake);

  uint64_t accepted_blocks = 0;
  uint64_t inconclusive_blocks = 0;
  uint64_t rejected_blocks = 0;
  uint64_t stale_templates = 0;
  bool has_connected = false;
  bool warned_wrap = false;
  int64_t last_split_warn_height = -1;
  std::string last_pause_reason;

  auto log_pause = [&](const std::string& reason) {
    if (reason != last_pause_reason) {
      std::printf("specie-miner: paused: %s\n", reason.c_str());
      std::fflush(stdout);
      last_pause_reason = reason;
    }
  };

  while (!g_shutdown.load(std::memory_order_relaxed)) {
    if (max_blocks > 0 && accepted_blocks >= max_blocks)
      break;

    const RpcOutcome agg = RpcCall(rpc, "getaggproofinfo", UniValue(UniValue::VARR));
    if (!agg.ok) {
      if (agg.auth_error && !has_connected) {
        std::fprintf(stderr, "specie-miner: %s\n", agg.error.c_str());
        tip_watcher.Stop();
        return EXIT_FAILURE;
      }
      log_pause(agg.auth_error ? "RPC auth unavailable (node restarting?): " + agg.error
                               : "RPC getaggproofinfo failed: " + agg.error);
      SleepInterruptible(std::chrono::milliseconds(poll_ms));
      continue;
    }
    has_connected = true;

    uint64_t next_height = 1;
    if (agg.result.isObject()) {
      const UniValue& ibd = agg.result.find_value("initialblockdownload");
      const UniValue& tip_h = agg.result.find_value("tip_height");
      const UniValue& best_h = agg.result.find_value("best_header_height");
      if (tip_h.isNum() && tip_h.getInt<int64_t>() >= 0)
        next_height = static_cast<uint64_t>(tip_h.getInt<int64_t>()) + 1;
      if (ibd.isBool() && ibd.get_bool() && tip_h.isNum() && best_h.isNum() &&
          best_h.getInt<int64_t>() > tip_h.getInt<int64_t>()) {
        log_pause(strprintf("node is syncing blocks (tip_height %lld < best_header_height %lld)",
                            static_cast<long long>(tip_h.getInt<int64_t>()),
                            static_cast<long long>(best_h.getInt<int64_t>())));
        SleepInterruptible(std::chrono::milliseconds(poll_ms));
        continue;
      }
      const UniValue& enforce = agg.result.find_value("enforce");
      const UniValue& max_h = agg.result.find_value("max_connectable_height");
      if (enforce.isBool() && enforce.get_bool() && tip_h.isNum() && max_h.isNum()) {
        const int64_t max_conn = max_h.getInt<int64_t>();
        if (static_cast<int64_t>(next_height) > max_conn) {
          log_pause(strprintf("waiting for aggregate proof coverage (next height %llu > max_connectable_height %lld)",
                              static_cast<unsigned long long>(next_height),
                              static_cast<long long>(max_conn)));
          SleepInterruptible(std::chrono::milliseconds(poll_ms));
          continue;
        }
      }
    }

    if (!warned_wrap && rotator.HasWrappedForHeight(next_height)) {
      std::fprintf(stderr,
                   "specie-miner: WARNING: owner rotation wrapped at height %llu; add fresh XMSS addresses "
                   "to avoid exhausting the 65,536-leaf cap\n",
                   static_cast<unsigned long long>(next_height));
      warned_wrap = true;
    }
    const std::string& owner = rotator.CurrentForHeight(next_height);

    UniValue gbt_params(UniValue::VARR);
    gbt_params.push_back(owner);
    if (split_bps > 0) {
      gbt_params.push_back(split_owner);
      gbt_params.push_back(static_cast<int64_t>(split_bps));
    }
    const RpcOutcome gbt = RpcCall(rpc, "getblocktemplate", gbt_params);
    if (!gbt.ok) {
      if (gbt.auth_error && !has_connected) {
        std::fprintf(stderr, "specie-miner: %s\n", gbt.error.c_str());
        tip_watcher.Stop();
        return EXIT_FAILURE;
      }
      log_pause(gbt.auth_error ? "RPC auth unavailable (node restarting?): " + gbt.error
                               : "RPC getblocktemplate failed: " + gbt.error);
      SleepInterruptible(std::chrono::milliseconds(poll_ms));
      continue;
    }

    specie::miner::ParsedTemplate tmpl;
    std::string perr;
    if (!specie::miner::ParseBlockTemplate(gbt.result, tmpl, perr)) {
      log_pause("invalid template: " + perr);
      SleepInterruptible(std::chrono::milliseconds(poll_ms));
      continue;
    }
    last_pause_reason.clear();
    if (split_bps > 0 && !tmpl.split_applied && tmpl.height != last_split_warn_height) {
      std::fprintf(stderr,
                   "specie-miner: WARNING: height %lld: coinbase split (%u bps) was not applied; "
                   "full reward goes to primary owner\n",
                   static_cast<long long>(tmpl.height),
                   static_cast<unsigned>(split_bps));
      last_split_warn_height = tmpl.height;
    }

    const uint64_t base_xn = rng();
    std::atomic<uint64_t> next_chunk{0};
    std::atomic<uint64_t> attempts{0};
    std::atomic<bool> stop_round{false};

    {
      std::lock_guard<std::mutex> lk(wake.mu);
      wake.found = false;
      wake.tip_changed = false;
      wake.winning_xn = 0;
      wake.winning_hash.SetNull();
    }
    tip_watcher.StartRound(tmpl.prev_hash_hex);

    const auto round_start = std::chrono::steady_clock::now();
    std::vector<std::thread> workers;
    workers.reserve(threads);
    for (unsigned t = 0; t < threads; ++t) {
      workers.emplace_back([&]() {
        while (!stop_round.load(std::memory_order_relaxed) && !g_shutdown.load(std::memory_order_relaxed)) {
          const uint64_t chunk_id = next_chunk.fetch_add(1, std::memory_order_relaxed);
          const uint64_t start_xn = base_xn + chunk_id * kWorkChunkSize;
          uint64_t hit_xn = 0;
          uint256 hit_hash;
          if (specie::miner::MineRange(tmpl.midstate,
                                       tmpl.target,
                                       start_xn,
                                       kWorkChunkSize,
                                       stop_round,
                                       hit_xn,
                                       hit_hash,
                                       attempts)) {
            {
              std::lock_guard<std::mutex> lk(wake.mu);
              if (!wake.found) {
                wake.winning_xn = hit_xn;
                wake.winning_hash = hit_hash;
                wake.found = true;
                stop_round.store(true, std::memory_order_relaxed);
              }
            }
            wake.cv.notify_all();
            return;
          }
        }
      });
    }

    const auto refresh_deadline = round_start + std::chrono::seconds(refresh_sec);
    auto last_status = round_start;
    bool round_found = false;
    uint64_t winning_xn = 0;
    uint256 winning_hash;
    {
      std::unique_lock<std::mutex> lk(wake.mu);
      while (!wake.found && !wake.tip_changed && !g_shutdown.load(std::memory_order_relaxed)) {
        const auto now = std::chrono::steady_clock::now();
        if (now >= refresh_deadline)
          break;
        if (now - last_status >= std::chrono::seconds(10)) {
          last_status = now;
          const double secs = std::chrono::duration<double>(now - round_start).count();
          const double hps = secs > 0.0 ? static_cast<double>(attempts.load(std::memory_order_relaxed)) / secs : 0.0;
          std::printf("specie-miner: height=%lld bits=%08x txs=%zu hashrate=%s "
                      "accepted=%llu inconclusive=%llu rejected=%llu stale=%llu\n",
                      static_cast<long long>(tmpl.height),
                      tmpl.bits,
                      tmpl.tx_count,
                      FormatHashrate(hps).c_str(),
                      static_cast<unsigned long long>(accepted_blocks),
                      static_cast<unsigned long long>(inconclusive_blocks),
                      static_cast<unsigned long long>(rejected_blocks),
                      static_cast<unsigned long long>(stale_templates));
          std::fflush(stdout);
        }
        const auto step = std::min(now + std::chrono::milliseconds(50), refresh_deadline);
        wake.cv.wait_until(lk, step, [&]() {
          return wake.found || wake.tip_changed || g_shutdown.load(std::memory_order_relaxed);
        });
      }
      round_found = wake.found;
      if (round_found) {
        winning_xn = wake.winning_xn;
        winning_hash = wake.winning_hash;
      } else if (wake.tip_changed) {
        ++stale_templates;
      }
    }

    tip_watcher.EndRound();
    stop_round.store(true, std::memory_order_relaxed);
    for (auto& w : workers)
      w.join();

    if (g_shutdown.load(std::memory_order_relaxed))
      break;

    if (round_found) {
      const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - round_start).count();
      const uint64_t tried = attempts.load(std::memory_order_relaxed);
      const double hps = secs > 0.0 ? static_cast<double>(tried) / secs : 0.0;
      const std::string block_hex = HexStr(specie::miner::AssembleSolvedBlock(tmpl, winning_xn));
      const std::string win_hash_hex = winning_hash.ToString();

      UniValue submit_params(UniValue::VARR);
      submit_params.push_back(block_hex);

      while (!g_shutdown.load(std::memory_order_relaxed)) {
        const RpcOutcome sub = RpcCall(rpc, "submitblock", submit_params);
        if (sub.ok) {
          has_connected = true;
          if (sub.result.isNull()) {
            ++accepted_blocks;
            std::printf("specie-miner: ACCEPTED height=%lld hash=%s extraNonce=%016llx txs=%zu "
                        "elapsed=%.2fs hashrate=%s (accepted=%llu)\n",
                        static_cast<long long>(tmpl.height),
                        win_hash_hex.c_str(),
                        static_cast<unsigned long long>(winning_xn),
                        tmpl.tx_count,
                        secs,
                        FormatHashrate(hps).c_str(),
                        static_cast<unsigned long long>(accepted_blocks));
            std::fflush(stdout);
            break;
          }
          const std::string reason = sub.result.isStr() ? sub.result.get_str() : sub.result.write();
          if (reason == "duplicate") {
            ++accepted_blocks;
            std::printf("specie-miner: ACCEPTED (duplicate) height=%lld hash=%s extraNonce=%016llx "
                        "(accepted=%llu)\n",
                        static_cast<long long>(tmpl.height),
                        win_hash_hex.c_str(),
                        static_cast<unsigned long long>(winning_xn),
                        static_cast<unsigned long long>(accepted_blocks));
            std::fflush(stdout);
            break;
          }
          if (reason == "inconclusive") {
            ++inconclusive_blocks;
            std::printf("specie-miner: INCONCLUSIVE height=%lld hash=%s (block may be stored or awaiting coverage)\n",
                        static_cast<long long>(tmpl.height),
                        win_hash_hex.c_str());
            std::fflush(stdout);
            SleepInterruptible(std::chrono::milliseconds(poll_ms));
            break;
          }
          ++rejected_blocks;
          std::fprintf(stderr,
                       "specie-miner: REJECTED height=%lld hash=%s reason=%s\n",
                       static_cast<long long>(tmpl.height),
                       win_hash_hex.c_str(),
                       reason.c_str());
          break;
        }

        std::fprintf(stderr,
                     "specie-miner: submitblock failed at height=%lld (%s); retrying until accepted or tip moves\n",
                     static_cast<long long>(tmpl.height),
                     sub.error.c_str());
        SleepInterruptible(std::chrono::milliseconds(std::min<int64_t>(poll_ms, 1000)));
        if (g_shutdown.load(std::memory_order_relaxed))
          break;

        const RpcOutcome tip = RpcCall(short_rpc, "getbestblockhash", UniValue(UniValue::VARR));
        if (tip.ok && tip.result.isStr()) {
          has_connected = true;
          const std::string best = tip.result.get_str();
          if (best == win_hash_hex) {
            ++accepted_blocks;
            std::printf("specie-miner: ACCEPTED (confirmed on tip) height=%lld hash=%s (accepted=%llu)\n",
                        static_cast<long long>(tmpl.height),
                        win_hash_hex.c_str(),
                        static_cast<unsigned long long>(accepted_blocks));
            std::fflush(stdout);
            break;
          }
          if (best != tmpl.prev_hash_hex) {
            ++stale_templates;
            std::printf("specie-miner: STALE height=%lld hash=%s (tip moved to %s before submit completed)\n",
                        static_cast<long long>(tmpl.height),
                        win_hash_hex.c_str(),
                        best.c_str());
            std::fflush(stdout);
            break;
          }
        }
      }
    }
  }

  tip_watcher.Stop();
  std::printf("specie-miner: stopped (accepted=%llu inconclusive=%llu rejected=%llu stale=%llu)\n",
              static_cast<unsigned long long>(accepted_blocks),
              static_cast<unsigned long long>(inconclusive_blocks),
              static_cast<unsigned long long>(rejected_blocks),
              static_cast<unsigned long long>(stale_templates));
  return EXIT_SUCCESS;
}
