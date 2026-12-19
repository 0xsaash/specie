// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Regression test: spend and consolidate do not force-expand same-owner coins.
// An owner is an XMSS root over 2^16 leaves and each tx signs a fresh leaf, so sibling coins of
// one address are never stranded and several same-owner txs are independently safe. Selecting one
// coin must not pull in its siblings, and a reused address with more than MAX_INPUTS coins must
// stay spendable.
// The test funds one static receive address with 2*MAX_INPUTS+2 coins and checks that:
//   A. an auto-select send previews with exactly 1 input;
//   B. coin control selecting one coin previews with exactly 1 input;
//   C. consolidate drains all same-owner coins in one call.
// Uses an unlocked walletd over HTTP (real KeyManager and BindOnceSigner) and a FakeChain that
// reports a tip and accepts broadcasts. Keygen-bearing, so it runs in the slow tier.

#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"
#include "wallet_server.hpp"
#include "node_tx.hpp"

#include "specie/wallet/abi.h"
#include "specie/wallet/address.h"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/salt_source.h"

#include <event2/buffer.h>
#include <event2/event.h>
#include <event2/http.h>

#include <unistd.h>

#include <array>
#include <chrono>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <string>
#include <thread>
#include <vector>

namespace fs = std::filesystem;
using namespace specie::wallet;
using specie::walletd::WalletContext;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}
static bool Has(const std::string& s, const std::string& sub) {
  return s.find(sub) != std::string::npos;
}
static int CountOcc(const std::string& s, const std::string& sub) {
  int n = 0;
  for (size_t p = s.find(sub); p != std::string::npos; p = s.find(sub, p + sub.size()))
    ++n;
  return n;
}
static std::string HexLower(const Hash& h) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (uint8_t b : h) {
    s += d[b >> 4];
    s += d[b & 15];
  }
  return s;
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
static std::string ReadFile(const fs::path& p) {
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
  evhttp_add_header(evhttp_request_get_output_headers(req), "Host", "127.0.0.1");
  evhttp_add_header(evhttp_request_get_output_headers(req), "Authorization", ("Basic " + auth).c_str());
  evhttp_add_header(evhttp_request_get_output_headers(req), "Content-Type", "application/json");
  evbuffer_add(evhttp_request_get_output_buffer(req), body.data(), body.size());
  evhttp_make_request(conn, req, EVHTTP_REQ_POST, "/");
  event_base_dispatch(base);
  evhttp_connection_free(conn);
  event_base_free(base);
  return r;
}

struct FakeChain : public specie::wallet::test::RegtestChainClient {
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
  Hash broadcast(const std::vector<uint8_t>&) override {
    Hash h{};
    h[0] = ++n_;
    return h;
  }
  uint64_t get_base_fee() override { return 0; }
  uint8_t n_ = 0;
};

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

int main() {
  setvbuf(stdout, nullptr, _IONBF, 0);
  const fs::path dir = fs::temp_directory_path() / ("specie-owner-expand-" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir / "keys");
  const std::string PASS = "correct horse";

  std::array<uint8_t, 64> bip{};
  bip.fill(0x24);
  {
    std::vector<uint8_t> payload{'S'};
    payload.insert(payload.end(), bip.begin(), bip.end());
    at_rest_write((dir / "seed.enc").string(), PASS, payload);
  }

  FakeChain chain;
  CoinTracker tracker;
  CounterSalt salts;

  WalletContext ctx;
  ctx.net = Network::Regtest;
  ctx.seed_path = (dir / "seed.enc").string();
  ctx.keys_dir = (dir / "keys").string();
  ctx.origin_fresh_path = (dir / "keys" / "origin.fresh").string();
  ctx.binding_path = (dir / "bindings.dat").string();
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
  {
    std::string ce;
    Check(specie::walletd::declare_wallet_creation(ctx, bip, ce),
          "declare the wallet's creation before its first unlock");
  }
  Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km && ctx.signer,
        "wallet_unlock -> real KeyManager + BindOnceSigner");
  if (!ctx.km) {
    std::printf("FATAL: unlock failed: %s\n", err.c_str());
    return 1;
  }

  const OwnerRoot R = ctx.km->active_receive_address();
  tracker.watch_owner(R);
  const int N = 2 * int(MAX_INPUTS) + 2;
  {
    WBlock b;
    b.height = 5;
    WTx t;
    t.coinbase = false;
    for (int i = 0; i < N; ++i)
      t.outputs.push_back({50'000'000, R, mksalt(uint8_t(1 + i)), uint32_t(i)});
    b.txs = {t};
    tracker.process_block(b);
  }
  Check(int(tracker.spendable(19).size()) == N, "2*MAX_INPUTS+2 spendable coins at the single reused receive address");

  const std::string cid = HexLower(tracker.coins().front().commitment);

  const int port = 20000 + static_cast<int>(::getpid() % 20000);
  specie::walletd::WalletServerOptions opts;
  opts.datadir = dir.string();
  opts.chaintype = "regtest";
  opts.port = port;
  const bool rpc_up = specie::walletd::StartWalletRpcServer(ctx, opts);
  Check(rpc_up, "walletd RPC server listening");
  if (!rpc_up) {
    std::printf("FATAL: wallet RPC bind 127.0.0.1:%d failed\n", port);
    return 1;
  }

  std::string cookie;
  for (int i = 0; i < 40 && cookie.empty(); ++i) {
    const std::string c = ReadFile(dir / ".cookie");
    if (!c.empty())
      cookie = c;
    else
      std::this_thread::sleep_for(std::chrono::milliseconds(50));
  }
  const std::string auth = Base64(cookie);
  auto call = [&](const std::string& method, const std::string& params) {
    return HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":")" + method + R"(","params":)" + params + "}")
        .body;
  };

  OwnerRoot dest{};
  dest[0] = 0x99;
  dest[1] = 0x11;
  const std::string to = encode_address(Network::Regtest, dest);

  const std::string autob = call("buildtx", R"([")" + to + R"(",1000000])");
  Check(CountOcc(autob, "\"coinId\"") == 1 && !Has(autob, "consolidate"),
        "auto-select buildtx previews exactly 1 input (was: 33>MAX_INPUTS -> 'consolidate first')");

  const std::string cc = call("buildtx", R"([")" + to + R"(",1000000,[")" + cid + R"("]])");
  Check(CountOcc(cc, "\"coinId\"") == 1 && Has(cc, cid) && !Has(cc, "consolidate"),
        "coin-control buildtx spends EXACTLY the selected coin, not its same-owner siblings");

  const std::string cons = call("consolidate", "[]");
  Check(Has(cons, "\"coin_count\":0"),
        "consolidate drains ALL same-owner coins in one call (was: MAX_INPUTS/call, signed_owners skip)");

  specie::walletd::StopWalletRpcServer();
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
