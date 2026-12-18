// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test of the wallet daemon's periodic sync tick (wallet_sync_tick).
// The signing gate refuses with WALLET_SYNCING while the body scan lags the node tip, and the scan
// advances in chunks; the tick, called from the daemon's main loop, is what drives each next chunk.
// Checks that:
//   1. with no RPC traffic at all, the tick alone carries a large gap to the node tip, in chunks;
//   2. it honours its interval (a second tick inside the interval makes no node call);
//   3. an unreachable node neither throws nor busy-loops (one call, then back-off);
//   4. getinfo (through the real dispatch) reports scanned_height and syncing: true while behind,
//      false once caught up.
// No key generation is needed: the scan runs locked (watched roots), so the test is fast.

#include "wallet_rpc.hpp"

#include "specie/wallet/coin_tracker.h"

#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <univalue.h>

#include <any>
#include <chrono>
#include <cstdio>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

using namespace specie::wallet;
using specie::walletd::WalletContext;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

struct FakeChain : public ChainClient {
  uint64_t count = 50'000;
  int count_calls = 0;
  bool down = false;
  NodeStatus posture{};
  NodeStatus node_status() override { return posture; }
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t get_block_count() override {
    ++count_calls;
    if (down)
      throw std::runtime_error("node down");
    return count;
  }
  Hash get_best_block_hash() override {
    Hash h{};
    h[0] = 0x13;
    return h;
  }
  WBlock get_block(uint64_t h) override {
    WBlock b;
    b.height = h;
    return b;
  }
  CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
  Hash broadcast(const std::vector<uint8_t>&) override { return Hash{}; }
  std::vector<WTx> get_mempool() override { return {}; }
};
struct Rpc {
  CRPCTable table;
  Rpc() {
    specie::walletd::RegisterWalletRpc(table);
    SetRPCWarmupFinished();
  }
  UniValue call(WalletContext& ctx, const char* method, std::string& err) {
    JSONRPCRequest req;
    req.strMethod = method;
    req.params = UniValue(UniValue::VARR);
    req.context = std::any(static_cast<WalletContext*>(&ctx));
    err.clear();
    try {
      return table.execute(req);
    } catch (const UniValue& e) {
      err = e["message"].isStr() ? e["message"].get_str() : e.write();
    } catch (const std::exception& e) {
      err = std::string("std::exception: ") + e.what();
    }
    return UniValue();
  }
};

int main() {
  FakeChain chain;
  CoinTracker tracker;
  WalletContext ctx;
  ctx.net = Network::Regtest;
  ctx.chain = &chain;
  ctx.tracker = &tracker;
  Rpc rpc;

  std::printf("\n[4a] getinfo before any sync\n");
  {
    std::string e;
    const UniValue r = rpc.call(ctx, "getinfo", e);
    Check(e.empty() && r.isObject() && r["scanned_height"].getInt<int64_t>() == 0 && r["syncing"].get_bool() == true,
          "getinfo reports scanned_height=0 and syncing=true while the scan lags the tip");
  }

  std::printf("\n[1] the tick ALONE converges a 50 000-block gap (no RPC traffic)\n");
  {
    int ran = 0, ticks = 0;
    while (ctx.highwater.last_scanned_height < chain.count - 1 && ticks < 20) {
      ++ticks;
      if (specie::walletd::wallet_sync_tick(ctx, 0))
        ++ran;
    }
    std::printf("      chunks run: %d (ticks %d), scanned_height=%llu\n",
                ran,
                ticks,
                (unsigned long long)ctx.highwater.last_scanned_height);
    Check(ctx.highwater.last_scanned_height == chain.count - 1,
          "scanned_height reached the node tip with no client poll");
    Check(ran >= 3 && ran <= 20, "... in several bounded chunks (>= 3 for 50 000 blocks at 20 000/chunk)");
  }

  std::printf("\n[4b] getinfo after convergence\n");
  {
    std::string e;
    const UniValue r = rpc.call(ctx, "getinfo", e);
    Check(e.empty() && r.isObject() && r["scanned_height"].getInt<int64_t>() == int64_t(chain.count - 1) &&
              r["syncing"].get_bool() == false,
          "getinfo reports scanned_height == tip and syncing=false once caught up");
  }

  std::printf("\n[5] pacing: a capped chunk is re-eligible after the short gap, a caught-up tick waits the interval\n");
  {
    FakeChain c2;
    c2.count = 50'000;
    CoinTracker t2;
    WalletContext w2;
    w2.net = Network::Regtest;
    w2.chain = &c2;
    w2.tracker = &t2;
    Check(specie::walletd::wallet_sync_tick(w2, 3'600'000), "first chunk runs (1 h interval requested)");
    Check(w2.highwater.last_scanned_height < c2.count - 1, "precondition: the chunk was CAPPED (still behind)");
    Check(!specie::walletd::wallet_sync_tick(w2, 3'600'000), "not eligible within the short gap");
    std::this_thread::sleep_for(std::chrono::milliseconds(specie::walletd::SYNC_TICK_CATCHUP_GAP_MS + 100));
    Check(specie::walletd::wallet_sync_tick(w2, 3'600'000),
          "eligible again after the short gap while BEHIND (the 1 h interval is not applied)");
    for (int i = 0; i < 10 && w2.highwater.last_scanned_height < c2.count - 1; ++i) {
      std::this_thread::sleep_for(std::chrono::milliseconds(specie::walletd::SYNC_TICK_CATCHUP_GAP_MS + 100));
      specie::walletd::wallet_sync_tick(w2, 3'600'000);
    }
    Check(w2.highwater.last_scanned_height == c2.count - 1,
          "the catch-up finishes within a bounded number of gap-paced ticks");
    std::this_thread::sleep_for(std::chrono::milliseconds(specie::walletd::SYNC_TICK_CATCHUP_GAP_MS + 100));
    Check(!specie::walletd::wallet_sync_tick(w2, 3'600'000),
          "once CAUGHT UP the full interval applies (not eligible after the short gap)");
  }

  std::printf("\n[2] the interval is honoured\n");
  {
    ctx.sync_tick_next = {};
    const int before = chain.count_calls;
    const bool a = specie::walletd::wallet_sync_tick(ctx, 3'600'000);
    const bool b = specie::walletd::wallet_sync_tick(ctx, 3'600'000);
    Check(a && !b, "the first tick runs, the second inside the interval does not");
    Check(chain.count_calls == before + 1, "... and made exactly one node call (a routine tick is one cheap call)");
  }

  std::printf("\n[3] an unreachable node: no throw, one call, then back-off\n");
  {
    ctx.sync_tick_next = {};
    chain.down = true;
    const int before = chain.count_calls;
    bool threw = false;
    bool ran = false;
    try {
      ran = specie::walletd::wallet_sync_tick(ctx, 0);
    } catch (...) {
      threw = true;
    }
    Check(!threw && ran, "a node error is swallowed by the tick (never escapes the main loop)");
    const bool again = specie::walletd::wallet_sync_tick(ctx, 0);
    Check(!again && chain.count_calls == before + 1,
          "... and the tick backs off (no second call immediately after the error)");
    chain.down = false;
    ctx.sync_tick_next = {};
    Check(specie::walletd::wallet_sync_tick(ctx, 0), "once eligible again it resumes");
  }

  std::printf("\ngetinfo.node: posture + trust note\n");
  {
    ctx.node_endpoint = "127.0.0.1:18443";
    ctx.min_peers = 3;
    std::string e;
    UniValue r = rpc.call(ctx, "getinfo", e);
    Check(e.empty() && r["node"].isObject() && r["node"]["known"].get_bool() == false &&
              r["node"]["network_synced"].get_bool() == false,
          "an UNKNOWN posture (node not interrogable) reports known=false, network_synced=false");
    Check(r["node"]["trust"].isStr() && r["node"]["trust"].get_str() == std::string(specie::walletd::NODE_TRUST_NOTE) &&
              r["node"]["trust"].get_str().find("verifies no proof-of-work") != std::string::npos,
          "the trust sentence is present, verbatim, and names the premise (no proof-of-work verified)");
    Check(r["node"]["endpoint"].get_str() == "127.0.0.1:18443" && r["node"]["loopback"].get_bool() == true &&
              r["node"]["min_peers"].getInt<int64_t>() == 3,
          "endpoint, loopback and the min_peers floor are reported");
    chain.posture = NodeStatus{true, false, 49999, 49999, 1};
    r = rpc.call(ctx, "getinfo", e);
    Check(e.empty() && r["node"]["known"].get_bool() && r["node"]["connections"].getInt<int64_t>() == 1 &&
              r["node"]["network_synced"].get_bool() == false,
          "an under-peered node (1 < min_peers 3) reports network_synced=false — the sign gate's verdict");
    chain.posture = NodeStatus{true, true, 40000, 49999, 8};
    r = rpc.call(ctx, "getinfo", e);
    Check(e.empty() && r["node"]["ibd"].get_bool() && r["node"]["network_synced"].get_bool() == false,
          "a node in initial download reports network_synced=false");
    chain.posture = NodeStatus{true, false, 49999, 49999, 8};
    r = rpc.call(ctx, "getinfo", e);
    Check(e.empty() && r["node"]["network_synced"].get_bool() == true &&
              r["node"]["connections"].getInt<int64_t>() == 8,
          "a synced, well-peered node reports network_synced=true");
    ctx.node_endpoint = "10.0.0.5:18443";
    r = rpc.call(ctx, "getinfo", e);
    Check(e.empty() && r["node"]["loopback"].get_bool() == false, "a remote endpoint reports loopback=false");
    ctx.node_endpoint = "127.0.0.2:18443";
    r = rpc.call(ctx, "getinfo", e);
    Check(e.empty() && r["node"]["loopback"].get_bool() == true,
          "127.0.0.2 reports loopback=true (the boot parser's 127/8 rule, reused)");
  }

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
