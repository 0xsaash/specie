// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test: walletd handlers are serialized by the wallet mutex.
// Every handler holds the wallet mutex for its whole body (via RpcTrace), which makes the spend
// pipeline one critical section and the idle relock race-free. The test fires overlapping
// requests over the real cookie-auth HTTP stack with several worker threads, so the queue cannot
// serialize them, and observes the second request wait behind the first:
//   1. A = minetowallet over a chain mock whose mine_to_owner sleeps while the lock is held;
//   2. B = getinfo fired 300 ms later must return only after A releases the lock;
//   3. control: once A is done, getinfo returns promptly.
// Dropping RpcTrace from getinfo makes B return while A still holds the lock.

#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"
#include "wallet_server.hpp"
#include "node_tx.hpp"

#include "specie/wallet/at_rest.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/salt_source.h"

#include <event2/buffer.h>
#include <event2/event.h>
#include <event2/http.h>

#include <unistd.h>

#include <array>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <string>
#include <thread>
#include <vector>

namespace fs = std::filesystem;
using namespace specie::wallet;
using specie::walletd::WalletContext;
using namespace std::chrono;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}
static bool Has(const std::string& s, const std::string& sub) {
  return s.find(sub) != std::string::npos;
}
static std::string Base64(const std::string& in) {
  static const char* T = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  std::string out;
  int val = 0, bits = -6;
  for (unsigned char c : in) {
    val = (val << 8) + c;
    bits += 8;
    while (bits >= 0) {
      out.push_back(T[(val >> bits) & 0x3f]);
      bits -= 6;
    }
  }
  if (bits > -6)
    out.push_back(T[((val << 8) >> (bits + 8)) & 0x3f]);
  while (out.size() % 4)
    out.push_back('=');
  return out;
}
static std::string ReadCookie(const fs::path& p) {
  std::ifstream f(p, std::ios::binary);
  return std::string((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}
struct Resp {
  int code = 0;
  std::string body;
};
static void OnResp(evhttp_request* req, void* arg) {
  auto* r = static_cast<Resp*>(arg);
  if (!req) {
    r->code = -1;
    return;
  }
  r->code = evhttp_request_get_response_code(req);
  evbuffer* buf = evhttp_request_get_input_buffer(req);
  const size_t n = evbuffer_get_length(buf);
  r->body.resize(n);
  if (n)
    evbuffer_remove(buf, r->body.data(), n);
}
static Resp HttpPost(int port, const std::string& auth, const std::string& body) {
  Resp r;
  event_base* base = event_base_new();
  evhttp_connection* conn = evhttp_connection_base_new(base, nullptr, "127.0.0.1", static_cast<uint16_t>(port));
  evhttp_connection_set_timeout(conn, 180);
  evhttp_request* req = evhttp_request_new(OnResp, &r);
  auto* oh = evhttp_request_get_output_headers(req);
  evhttp_add_header(oh, "Host", "127.0.0.1");
  evhttp_add_header(oh, "Authorization", ("Basic " + auth).c_str());
  evhttp_add_header(oh, "Content-Type", "application/json");
  evhttp_add_header(oh, "Connection", "close");
  evbuffer_add(evhttp_request_get_output_buffer(req), body.data(), body.size());
  evhttp_make_request(conn, req, EVHTTP_REQ_POST, "/");
  event_base_dispatch(base);
  evhttp_connection_free(conn);
  event_base_free(base);
  return r;
}
static Salt mksalt(uint8_t tag) {
  Salt s{};
  for (int b = 0; b < 48; ++b)
    s[b] = (b % 4 == 3) ? 0 : uint8_t((tag * 7 + b * 3 + 1) % 251);
  return s;
}
class CounterSalt : public SaltSource {
public:
  Salt next() override { return mksalt(uint8_t(0x40 + ctr_++)); }
  uint32_t ctr_ = 0;
};

struct HoldingChain : public specie::wallet::test::RegtestChainClient {
  std::atomic<int> hold_ms{0};
  std::atomic<bool> in_mine{false};
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t get_block_count() override { return 20; }
  Hash get_best_block_hash() override { return Hash{}; }
  WBlock get_block(uint64_t h) override {
    WBlock b;
    b.height = h;
    return b;
  }
  CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
  Hash broadcast(const std::vector<uint8_t>&) override { return Hash{}; }
  MineResult mine_to_owner(const std::string&, int nblocks) override {
    in_mine = true;
    std::this_thread::sleep_for(milliseconds(hold_ms.load()));
    in_mine = false;
    MineResult mr;
    mr.height = 21;
    for (int i = 0; i < nblocks; i++)
      mr.block_hashes.push_back("aa");
    return mr;
  }
};

int main() {
  const fs::path dir = fs::temp_directory_path() / ("specie-rpc-serial-" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir / "keys");
  const std::string PASS = "correct horse";
  {
    std::array<uint8_t, 64> seed{};
    seed.fill(0x56);
    std::vector<uint8_t> payload{'S'};
    payload.insert(payload.end(), seed.begin(), seed.end());
    at_rest_write((dir / "seed.enc").string(), PASS, payload);
  }
  HoldingChain chain;
  CoinTracker tracker;
  CounterSalt salts;
  WalletContext ctx;
  ctx.net = Network::Regtest;
  ctx.seed_path = (dir / "seed.enc").string();
  ctx.keys_dir = (dir / "keys").string();
  ctx.binding_path = (dir / "bindings.dat").string();
  ctx.used_path = (dir / "used.dat").string();
  ctx.vault_path = (dir / "vault.bin").string();
  ctx.vault_location_path = (dir / "vault.location").string();
  ctx.vault_synced_path = (dir / "vault.synced").string();
  ctx.account = 0;
  ctx.chain = &chain;
  ctx.tracker = &tracker;
  ctx.salts = &salts;
  ctx.digest = specie::walletd::node_digest;
  ctx.serialize_signed = specie::walletd::node_serialize;
  std::string err;
  Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km, "wallet_unlock (keygen)");
  if (!ctx.km) {
    std::printf("FATAL: %s\n", err.c_str());
    return 1;
  }

  const int port = 20000 + static_cast<int>((::getpid() + 29) % 20000);
  specie::walletd::WalletServerOptions opts;
  opts.datadir = dir.string();
  opts.chaintype = "regtest";
  opts.port = port;
  opts.rpc_threads = 4;
  Check(specie::walletd::StartWalletRpcServer(ctx, opts), "walletd RPC listening (4 worker threads)");
  std::string cookie;
  for (int i = 0; i < 40 && cookie.empty(); ++i) {
    cookie = ReadCookie(dir / ".cookie");
    if (cookie.empty())
      std::this_thread::sleep_for(milliseconds(50));
  }
  const std::string auth = Base64(cookie);
  auto call = [&](const std::string& m, const std::string& p) {
    return HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":")" + m + R"(","params":)" + p + "}");
  };

  chain.hold_ms = 0;
  Check(Has(call("minetowallet", "[1]").body, "\"height\""), "warm-up: minetowallet works over the holding chain");
  Check(Has(call("getinfo", "[]").body, "\"tip\""), "warm-up: getinfo works");

  std::printf("\n[1] two overlapping requests: B (getinfo) must WAIT behind A's (minetowallet) lock\n");
  chain.hold_ms = 2000;
  std::atomic<long> a_done_ms{-1};
  const auto t0 = steady_clock::now();
  std::thread ta([&] {
    (void)call("minetowallet", "[1]");
    a_done_ms = duration_cast<milliseconds>(steady_clock::now() - t0).count();
  });
  for (int i = 0; i < 100 && !chain.in_mine.load(); ++i)
    std::this_thread::sleep_for(milliseconds(10));
  Check(chain.in_mine.load(), "precondition: A is inside minetowallet (holding g_wallet_mtx)");
  const auto t1 = steady_clock::now();
  const Resp b = call("getinfo", "[]");
  const long b_ms = duration_cast<milliseconds>(steady_clock::now() - t1).count();
  ta.join();
  std::printf("      B (getinfo) took %ld ms while A held the lock for 2000 ms; A finished at %ld ms\n",
              b_ms,
              a_done_ms.load());
  Check(b.code == 200 && Has(b.body, "\"tip\""), "B completed");
  Check(b_ms >= 1200, "B WAITED behind A's lock (>= 1.2 s of A's 2 s hold; a lost RpcTrace would return in ms)");
  Check(!chain.in_mine.load(), "... and B returned only after A had left the handler");

  std::printf("\n[2] control: with no lock holder, getinfo is prompt\n");
  {
    const auto t2 = steady_clock::now();
    (void)call("getinfo", "[]");
    const long c_ms = duration_cast<milliseconds>(steady_clock::now() - t2).count();
    std::printf("      getinfo alone: %ld ms\n", c_ms);
    Check(c_ms < 500, "control: getinfo alone returns promptly (the wait above was the lock, not the transport)");
  }

  specie::walletd::StopWalletRpcServer();
  specie::walletd::wallet_lock(ctx);
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
