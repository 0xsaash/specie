// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the anti-rollback sign gate: before releasing a new signature the wallet requires the node
// to be at the network tip and refuses if the node has regressed below the last scanned height.
// Without it, a rolled-back node returns a short chain, the leaf floor reads low, and the next
// signature reuses an XMSS one-time leaf already disclosed on the orphaned chain, which exposes
// every coin at that address.
// The gate fires before signing, so a refused send consumes no coin. One funded coin survives:
//   1. node not synced -> NODE_NOT_SYNCED, coin untouched
//   2. node tip below last scanned height -> NODE_REGRESSED, coin untouched
//   3. healthy node at tip -> send succeeds (control)
// Drives the real send RPC over HTTP against an unlocked walletd. Keygen is involved, so it is slow.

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

struct GateChain : public ChainClient {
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
  bool node_network_synced() override { return synced_; }
  uint64_t node_prune_height() override { return prune_; }
  NodeStatus node_status() override {
    NodeStatus s;
    s.known = true;
    s.ibd = false;
    s.blocks = 19;
    s.headers = 19;
    s.connections = 8;
    s.chain = chain_;
    return s;
  }
  uint8_t n_ = 0;
  bool synced_ = true;
  uint64_t prune_ = 0;
  std::string chain_ = "regtest";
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
  const fs::path dir = fs::temp_directory_path() / ("specie-sign-gate-" + std::to_string(::getpid()));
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

  GateChain chain;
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
  {
    WBlock b;
    b.height = 5;
    WTx t;
    t.coinbase = false;
    t.outputs = {{50'000'000, R, mksalt(0x01), 0}};
    b.txs = {t};
    tracker.process_block(b);
  }
  Check(tracker.spendable(19).size() == 1, "one spendable coin at the receive address");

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
    return HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":")" + method + R"(","params":)" + params + "}");
  };

  OwnerRoot dest{};
  dest[0] = 0x99;
  dest[1] = 0x11;
  const std::string to = encode_address(Network::Regtest, dest);
  const std::string send_params = R"([")" + to + R"(",1000000])";

  chain.synced_ = false;
  const std::string r_unsynced = call("send", send_params).body;
  Check(Has(r_unsynced, "NODE_NOT_SYNCED"),
        "send REFUSED while the node is not at the network tip (was: signs against an incomplete floor)");
  Check(tracker.spendable(19).size() == 1, "coin still spendable after the refused (unsynced) send");
  chain.synced_ = true;

  ctx.highwater.last_scanned_height = 100;
  const std::string r_regressed = call("send", send_params).body;
  Check(Has(r_regressed, "NODE_REGRESSED"),
        "send REFUSED while the node tip is below the wallet's last_scanned height (was: leaf reuse)");
  Check(tracker.spendable(19).size() == 1, "coin still spendable after the refused (regressed) send");
  ctx.highwater.last_scanned_height = 0;

  chain.prune_ = 100;
  const std::string r_pruned = call("send", send_params).body;
  Check(Has(r_pruned, "NODE_PRUNED"),
        "send REFUSED while the node is pruned above the wallet birthday (was: floor undercounts -> reuse)");
  Check(tracker.spendable(19).size() == 1, "coin still spendable after the refused (pruned) send");
  chain.prune_ = 0;

  chain.chain_ = "main";
  const std::string r_wrongchain = call("send", send_params).body;
  Check(Has(r_wrongchain, "NODE_CHAIN_MISMATCH"),
        "send REFUSED while the node reports a different chain ('main') than the wallet's --chain (regtest)");
  Check(Has(r_wrongchain, "'main'") && Has(r_wrongchain, "'regtest'"), "the refusal names both chains");
  Check(tracker.spendable(19).size() == 1, "coin still spendable after the refused (wrong-chain) send");
  Check(ctx.signer && ctx.signer->bindings().empty(), "NO leaf was bound by the refused wrong-chain send");
  chain.chain_ = "regtest";

  ctx.highwater.last_scanned_height = 0;
  const std::string r_ok = call("send", send_params).body;
  Check(Has(r_ok, "\"txid\""), "send SUCCEEDS on a healthy node at the tip (gate is a no-op when the node is honest)");
  Check(!Has(r_ok, "NODE_NOT_SYNCED") && !Has(r_ok, "NODE_REGRESSED"), "healthy send carries no gate error");

  specie::walletd::StopWalletRpcServer();
  specie::walletd::wallet_lock(ctx);
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
