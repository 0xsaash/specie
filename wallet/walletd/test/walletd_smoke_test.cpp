// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Acceptance smoke test for the walletd RPC server: starts the HTTP JSON-RPC server
// (httpserver, httprpc, cookie auth) over a WalletContext and drives it as a client would
// (cookie, HTTP Basic, POST JSON-RPC). Shows the wallet method set is served by the same
// framework and UniValue as the node.
// The backend is an inline fake chain (count 0) so the test links the real ABI without duplicate
// mock-ABI symbols. Keygen (about 5 s tree fold) is not exercised; getaddress is checked on its
// no-root path instead.

#include "regtest_chain_client.hpp"
#include "node_tx.hpp"
#include "wallet_rpc.hpp"
#include "wallet_server.hpp"

#include "specie/wallet/chain_client.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/key_manager.h"
#include "specie/wallet/salt_source.h"

#include <event2/buffer.h>
#include <event2/event.h>
#include <event2/http.h>

#include <stdexcept>
#include <unistd.h>

#include <chrono>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <string>
#include <thread>
#include <vector>

namespace fs = std::filesystem;
using namespace specie::wallet;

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
  evhttp_connection_set_timeout(conn, 10);
  evhttp_request* req = evhttp_request_new(OnResp, &r);
  auto* oh = evhttp_request_get_output_headers(req);
  evhttp_add_header(oh, "Host", "127.0.0.1");
  evhttp_add_header(oh, "Authorization", ("Basic " + auth).c_str());
  evhttp_add_header(oh, "Content-Type", "application/json");
  evhttp_add_header(oh, "Connection", "close");
  evbuffer* ob = evhttp_request_get_output_buffer(req);
  evbuffer_add(ob, body.data(), body.size());
  evhttp_make_request(conn, req, EVHTTP_REQ_POST, "/");
  event_base_dispatch(base);
  evhttp_connection_free(conn);
  event_base_free(base);
  return r;
}

struct FakeChain : public specie::wallet::test::RegtestChainClient {
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t get_block_count() override { return 0; }
  Hash get_best_block_hash() override { return Hash{}; }
  WBlock get_block(uint64_t) override { throw std::runtime_error("no blocks"); }
  CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
};

int main() {
  const fs::path dir = fs::temp_directory_path() / "specie-walletd-smoke";
  fs::remove_all(dir);
  fs::create_directories(dir / "keys");
  const int port = 20000 + static_cast<int>(::getpid() % 20000);

  Bip39Seed seed{};
  seed[0] = 0x42;
  KeyManager km = KeyManager::open((dir / "keys").string(), seed, 0);
  FakeChain chain;
  CoinTracker tracker;
  UrandomSalt salts;

  specie::walletd::WalletContext ctx;
  ctx.net = Network::Regtest;
  ctx.km = &km;
  ctx.tracker = &tracker;
  ctx.chain = &chain;
  ctx.salts = &salts;
  ctx.digest = specie::walletd::node_digest;
  ctx.serialize_signed = specie::walletd::node_serialize;

  specie::walletd::WalletServerOptions opts;
  opts.datadir = dir.string();
  opts.chaintype = "regtest";
  opts.port = port;
  opts.observer_cookie = true;
  const bool rpc_up = specie::walletd::StartWalletRpcServer(ctx, opts);
  Check(rpc_up, "walletd HTTP RPC server listening");
  if (!rpc_up) {
    std::printf("FATAL: wallet RPC server failed to bind 127.0.0.1:%d (busy?) — clean fail\n", port);
    return 1;
  }

  std::string cookie;
  for (int i = 0; i < 40 && cookie.empty(); ++i) {
    cookie = ReadFile(dir / ".cookie");
    if (cookie.empty())
      std::this_thread::sleep_for(std::chrono::milliseconds(50));
  }
  Check(Has(cookie, "__cookie__:"), "auth cookie written");
  const std::string auth = Base64(cookie);

  {
    const Resp r = HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":"getinfo","params":[]})");
    Check(r.code == 200, "getinfo HTTP 200");
    Check(Has(r.body, "\"network\":\"rspc\"") && Has(r.body, "\"backend\":\"walletd\""),
          "getinfo body (network+backend)");
  }
  {
    const Resp r = HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":"getbalance","params":[]})");
    Check(r.code == 200, "getbalance HTTP 200");
    Check(Has(r.body, "\"confirmed_units\":0"), "getbalance == 0 on empty chain");
  }
  {
    const Resp r = HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":"getaddress","params":[]})");
    Check(Has(r.body, "no active address"), "getaddress errors with no root (no keygen)");
  }
  {
    const Resp r = HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":"help","params":[]})");
    Check(Has(r.body, "getbalance") && Has(r.body, "createinvoice") && Has(r.body, "send") &&
              Has(r.body, "rotateaddress"),
          "help lists wallet methods");
  }
  {
    const Resp r = HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":"exportwatchonly","params":[]})");
    Check(r.code == 200, "exportwatchonly HTTP 200");
    Check(Has(r.body, "\"manifest_hex\"") && Has(r.body, "\"active_index\":0"), "exportwatchonly returns the manifest");
  }
  {
    const Resp r = HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":"estimatefee","params":[2,2]})");
    Check(r.code == 200, "estimatefee HTTP 200");
    Check(Has(r.body, "\"vsize\":14827") && Has(r.body, "\"fee\":\"14827\""),
          "estimatefee size-based (2-in/2-out -> 14827)");
  }
  {
    const Resp r = HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":"listcoins","params":[]})");
    Check(r.code == 200 && Has(r.body, "\"result\":["), "listcoins ungated -> array");
  }
  {
    const Resp r =
        HttpPost(port, Base64("__cookie__:deadbeef"), R"({"jsonrpc":"2.0","id":1,"method":"getinfo","params":[]})");
    Check(r.code == 401, "bad cookie -> 401");
  }

  const auto observer = Base64(ReadFile(dir / ".observer.cookie"));
  const auto info = R"({"jsonrpc":"2.0","id":1,"method":"getinfo","params":[]})";
  Check(HttpPost(port, observer, info).code == 200, "observer can read from the first instance");
  specie::walletd::StopWalletRpcServer();
  opts.observer_cookie = false;
  if (specie::walletd::StartWalletRpcServer(ctx, opts)) {
    const auto current = Base64(ReadFile(dir / ".cookie"));
    Check(HttpPost(port, auth, info).code == 401 && HttpPost(port, observer, info).code == 401 &&
              HttpPost(port, current, info).code == 200 && !fs::exists(dir / ".observer.cookie"),
          "in-process restart retires both former credentials and accepts the fresh operator cookie");
    specie::walletd::StopWalletRpcServer();
  } else {
    Check(false, "second server instance starts in the same process");
  }
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
