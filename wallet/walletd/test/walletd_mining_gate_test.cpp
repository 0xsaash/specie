// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks that the demo mining RPCs (minetowallet, generatetoaddress) are refused outside regtest
// by the wallet itself, not only by the node.
// A wallet daemon that relied on the node alone would become an unauthenticated miner-control
// endpoint if any node build allowed block generation on another network.
// The test drives a chain that mines happily, so only the wallet-side gate can stop a mainnet
// call, and confirms that regtest still mines so the gate is not over-broad.
// It also checks the per-call block cap on generatetoaddress.

#include "wallet_rpc.hpp"
#include "wallet_server.hpp"
#include "node_tx.hpp"

#include "specie/wallet/address.h"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/coin_tracker.h"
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
#include <iterator>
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
  evbuffer* ob = evhttp_request_get_output_buffer(req);
  evbuffer_add(ob, body.data(), body.size());
  evhttp_make_request(conn, req, EVHTTP_REQ_POST, "/");
  event_base_dispatch(base);
  evhttp_connection_free(conn);
  event_base_free(base);
  return r;
}

struct MiningChain : public ChainClient {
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
  Hash broadcast(const std::vector<uint8_t>&) override {
    Hash h{};
    h[0] = ++n_;
    return h;
  }
  MineResult mine_to_owner(const std::string&, int nblocks) override {
    MineResult mr;
    mr.height = 20 + (++mined_);
    for (int i = 0; i < nblocks; i++)
      mr.block_hashes.push_back("aa");
    return mr;
  }
  uint8_t n_ = 0;
  uint32_t mined_ = 0;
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
  const fs::path dir = fs::temp_directory_path() / ("specie-mine-gate-" + std::to_string(::getpid()));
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

  MiningChain chain;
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
  ctx.watchonly_path = (dir / "watchonly.dat").string();
  ctx.account = 0;
  ctx.chain = &chain;
  ctx.tracker = &tracker;
  ctx.salts = &salts;
  ctx.digest = specie::walletd::node_digest;
  ctx.serialize_signed = specie::walletd::node_serialize;

  std::string err;
  Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km, "wallet_unlock");
  if (!ctx.km) {
    std::printf("FATAL: unlock failed: %s\n", err.c_str());
    return 1;
  }

  const int port = 20000 + static_cast<int>(::getpid() % 20000);
  specie::walletd::WalletServerOptions opts;
  opts.datadir = dir.string();
  opts.chaintype = "regtest";
  opts.port = port;
  Check(specie::walletd::StartWalletRpcServer(ctx, opts), "walletd RPC listening");

  std::string cookie;
  for (int i = 0; i < 40 && cookie.empty(); ++i) {
    const std::string c = ReadCookie(dir / ".cookie");
    if (!c.empty())
      cookie = c;
    else
      std::this_thread::sleep_for(std::chrono::milliseconds(50));
  }
  const std::string auth = Base64(cookie);
  auto call = [&](const std::string& m, const std::string& p) {
    return HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":")" + m + R"(","params":)" + p + "}");
  };

  ctx.net = Network::Regtest;
  const std::string reg = call("minetowallet", "[1]").body;
  Check(Has(reg, "\"height\"") && !Has(reg, "REGTEST-only"), "regtest: minetowallet mines (gate is not over-broad)");
  const std::string rga =
      call("generatetoaddress", R"([")" + encode_address(Network::Regtest, OwnerRoot{}) + R"(",1])").body;
  Check(Has(rga, "\"height\""), "regtest: generatetoaddress mines");
  const std::string addr = encode_address(Network::Regtest, OwnerRoot{});
  Check(Has(call("generatetoaddress", "[\"" + addr + "\", 501]").body, "out of range"),
        "generatetoaddress nblocks=501 is REFUSED (per-call cap)");
  Check(Has(call("generatetoaddress", "[\"" + addr + "\", 0]").body, "out of range"),
        "generatetoaddress nblocks=0 is refused");
  Check(Has(call("minetowallet", "[501]").body, "too large"), "minetowallet's cap still holds");

  ctx.net = Network::Mainnet;
  const std::string mw = call("minetowallet", "[1]").body;
  Check(Has(mw, "REGTEST-only") && !Has(mw, "\"height\""),
        "mainnet: minetowallet is REFUSED wallet-side (was: only the node guarded it)");
  const std::string ga = call("generatetoaddress", R"(["rspc1qqqq",1])").body;
  Check(Has(ga, "REGTEST-only") && !Has(ga, "\"height\""),
        "mainnet: generatetoaddress is REFUSED wallet-side (gate fires before the address decode)");

  ctx.net = Network::Testnet;
  Check(Has(call("minetowallet", "[1]").body, "REGTEST-only"), "testnet: minetowallet also refused");

  specie::walletd::StopWalletRpcServer();
  specie::walletd::wallet_lock(ctx);
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
