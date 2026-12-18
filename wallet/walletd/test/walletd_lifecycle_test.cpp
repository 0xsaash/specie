// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Regression test for the walletd key lifecycle: locked boot, walletunlock/walletlock gating,
// idle auto-relock, wrong-passphrase handling and the seed-at-rest file.
// It avoids the slow real key generation. Part A drives the unlock, lock and idle-lock functions
// and their failure paths directly. Part B starts a locked RPC server and checks the error codes
// over HTTP, the owner-only cookie permissions, and the passphrase-attempt rate limit.
// Successful key generation is covered by other tests.

#include "regtest_chain_client.hpp"
#include "node_tx.hpp"
#include "wallet_rpc.hpp"
#include "wallet_server.hpp"

#include "specie/wallet/at_rest.h"
#include "specie/wallet/chain_client.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/key_manager.h"
#include "specie/wallet/salt_source.h"

#include <event2/buffer.h>
#include <event2/event.h>
#include <event2/http.h>

#include <stdexcept>
#include <sys/stat.h>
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
  evhttp_connection_set_timeout(conn, 60);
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
  ::umask(0022);
  const fs::path dir = fs::temp_directory_path() / "specie-walletd-lifecycle";
  fs::remove_all(dir);
  fs::create_directories(dir / "keys");
  const std::string seed_path = (dir / "seed.enc").string();
  const std::string keys_dir = (dir / "keys").string();

  {
    Bip39Seed seed{};
    seed[0] = 0x42;
    std::vector<uint8_t> payload{'S'};
    payload.insert(payload.end(), seed.begin(), seed.end());
    at_rest_write(seed_path, "right", payload);
  }
  Check(fs::exists(seed_path), "seed.enc sealed (at-rest)");

  FakeChain chain;
  CoinTracker tracker;
  UrandomSalt salts;

  {
    specie::walletd::WalletContext ctx;
    ctx.net = Network::Regtest;
    ctx.chain = &chain;
    ctx.tracker = &tracker;
    ctx.salts = &salts;
    ctx.keys_dir = keys_dir;
    ctx.account = 0;
    ctx.seed_path = seed_path;

    std::string err;
    Check(!specie::walletd::wallet_unlock(ctx, "wrong", err) && ctx.km == nullptr,
          "wallet_unlock(wrong passphrase) -> false, stays locked (no keygen)");

    ctx.seed_path = "";
    err.clear();
    Check(!specie::walletd::wallet_unlock(ctx, "right", err) && Has(err, "no seed"),
          "wallet_unlock with no seed-at-rest -> false ('no seed')");
    ctx.seed_path = seed_path;

    KeyManager km = KeyManager::open(
        keys_dir,
        [] {
          Bip39Seed s{};
          s[0] = 0x42;
          return s;
        }(),
        0);
    ctx.km = &km;
    specie::walletd::wallet_lock(ctx);
    Check(ctx.km == nullptr, "wallet_lock drops km");

    ctx.km = &km;
    specie::walletd::wallet_idle_lock_tick(ctx, 0);
    Check(ctx.km == nullptr, "wallet_idle_lock_tick(idle) auto-locks the wallet");
    specie::walletd::wallet_idle_lock_tick(ctx, 0);
    Check(ctx.km == nullptr, "idle tick on an already-locked wallet is a safe no-op");
  }

  {
    specie::walletd::WalletContext ctx;
    ctx.net = Network::Regtest;
    ctx.chain = &chain;
    ctx.tracker = &tracker;
    ctx.salts = &salts;
    ctx.digest = specie::walletd::node_digest;
    ctx.serialize_signed = specie::walletd::node_serialize;
    ctx.keys_dir = keys_dir;
    ctx.account = 0;
    ctx.seed_path = seed_path;
    ctx.km = nullptr;

    const int port = 20000 + static_cast<int>(::getpid() % 20000);
    specie::walletd::WalletServerOptions opts;
    opts.datadir = dir.string();
    opts.chaintype = "regtest";
    opts.port = port;
    const bool rpc_up = specie::walletd::StartWalletRpcServer(ctx, opts);
    Check(rpc_up, "locked walletd RPC server listening");
    if (!rpc_up) {
      std::printf("FATAL: wallet RPC server failed to bind 127.0.0.1:%d (busy?) — clean fail\n", port);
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
    {
      struct ::stat cst{};
      const bool ok = ::stat((dir / ".cookie").string().c_str(), &cst) == 0;
      Check(ok && (cst.st_mode & 0777) == 0600, ".cookie is 0600 (owner-only, not world-readable)");
    }

    const std::string auth = Base64(cookie);
    auto call = [&](const std::string& method, const std::string& params) {
      return HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":")" + method + R"(","params":)" + params + "}");
    };

    Check(Has(call("getinfo", "[]").body, "\"locked\":true"), "getinfo reports locked:true on a locked wallet");
    Check(Has(call("getaddress", "[]").body, "\"code\":-13"), "getaddress while locked -> -13 (unlock needed)");
    Check(Has(call("send", R"(["rspc1xxx",1000000])").body, "\"code\":-13"), "send while locked -> -13");
    Check(Has(call("walletreconcile", "[]").body, "\"code\":-13"), "walletreconcile while locked -> -13");
    Check(Has(call("walletunlock", R"(["wrong"])").body, "\"code\":-14"),
          "walletunlock(wrong) -> -14 (bad passphrase)");
    Check(Has(call("walletunlock", R"(["wrong"])").body, "\"code\":-14"), "walletunlock(wrong #2) -> -14");
    Check(Has(call("walletunlock", R"(["wrong"])").body, "\"code\":-14"),
          "walletunlock(wrong #3) -> -14 (arms the cooldown)");
    Check(Has(call("walletunlock", R"(["wrong"])").body, "too many failed"),
          "walletunlock after 3 failures is RATE-LIMITED (cooldown, no further Argon2 attempt)");
    std::this_thread::sleep_for(std::chrono::milliseconds(3200));
    const Resp unlock_after_cooldown = call("walletunlock", R"(["right"])");
    const bool unlocked = unlock_after_cooldown.code == 200 && Has(unlock_after_cooldown.body, "\"unlocked\":true");
    if (!unlocked)
      std::fprintf(stderr,
                   "walletunlock after cooldown: HTTP %d, body: %s\n",
                   unlock_after_cooldown.code,
                   unlock_after_cooldown.body.c_str());
    Check(unlocked, "a clean unlock after the cooldown resets the limiter");
    for (int i = 1; i <= 3; ++i)
      Check(Has(call("exportmnemonic", R"(["wrong"])").body, "\"code\":-14"),
            "exportmnemonic(wrong) -> -14 (a COUNTED miss)");
    Check(Has(call("exportmnemonic", R"(["wrong"])").body, "too many failed"),
          "the 4th exportmnemonic miss is RATE-LIMITED (the shared limiter, no Argon2 attempt)");
    Check(call("walletlock", "[]").code == 200, "walletlock");
    Check(Has(call("walletunlock", R"(["wrong"])").body, "too many failed"),
          "... and the export misses ARMED the cooldown for walletunlock too (one shared limiter)");
    std::this_thread::sleep_for(std::chrono::milliseconds(3200));

    specie::walletd::StopWalletRpcServer();
  }

  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
