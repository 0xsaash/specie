// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Regression test: two ordinary sends through the walletd RPC layer from one receive address.
// The wallet holds two coins at one address. The first send signs a leaf of that address's tree;
// the second must still spend the other, unspent coin, because the freeze is keyed per coin by the
// binding replay blob, not per address. Drives the real send RPC over HTTP against an unlocked
// walletd with a fake chain that accepts broadcasts.
// Slow because key generation folds a 2^16-leaf tree.

#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"
#include "wallet_server.hpp"
#include "node_tx.hpp"

#include "specie/wallet/abi.h"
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
static std::string Field(const std::string& s, const std::string& key) {
  const std::string pat = "\"" + key + "\":\"";
  auto p = s.find(pat);
  if (p == std::string::npos)
    return "";
  p += pat.size();
  auto e = s.find('"', p);
  return e == std::string::npos ? "" : s.substr(p, e - p);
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
  uint64_t get_base_fee() override { return base_fee_; }
  uint8_t n_ = 0;
  uint64_t base_fee_ = 0;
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
  const fs::path dir = fs::temp_directory_path() / ("specie-two-spend-" + std::to_string(::getpid()));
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
  ctx.history_path = (dir / "history.dat").string();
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
  auto fund = [&](uint64_t height, uint8_t salt_tag) {
    WBlock b;
    b.height = height;
    WTx t;
    t.coinbase = false;
    t.outputs = {{50'000'000, R, mksalt(salt_tag), salt_tag}};
    b.txs = {t};
    tracker.process_block(b);
  };
  fund(5, 0x01);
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

  const std::string bt_low = call("buildtx", R"([")" + to + R"(",1000000,null,100])").body;
  Check(Has(bt_low, "TIGHT_CEILING"),
        "buildtx with an explicit sub-minimum fee is REFUSED (was: statically-dead tx -> frozen inputs)");
  const std::string bt_ok = call("buildtx", R"([")" + to + R"(",1000000])").body;
  Check(Has(bt_ok, "\"inputs\"") && !Has(bt_ok, "TIGHT_CEILING"),
        "buildtx with an omitted fee auto-sizes and previews (control)");
  Check(Has(call("buildtx", R"([")" + to + R"(",-1])").body, "out of range"),
        "buildtx with a NEGATIVE amount is REFUSED (was: uint64 wrap past the FLOOR guard)");

  const auto before_bad_fee = ctx.signer->next_leaf_for(0, 0);
  for (const std::string method : {"buildtx", "send"}) {
    for (const std::string value : {"-1", "-1.0", "-1e1", "9223372036854775808"}) {
      const auto reply = call(method, R"([")" + to + R"(",1000000,null,)" + value + "]").body;
      Check(Has(reply, "\"code\":-8") && Has(reply, "whole units"), "invalid fee returns RPC_INVALID_PARAMETER");
    }
  }
  Check(ctx.signer->size() == 0 && ctx.signer->next_leaf_for(0, 0) == before_bad_fee && ctx.used_coins.empty() &&
            chain.n_ == 0,
        "an invalid payment fee leaves signing state and funds available");

  const std::string mid_fee = R"([")" + to + R"(",1000000,null,10000])";
  Check(!Has(call("buildtx", mid_fee).body, "TIGHT_CEILING"),
        "baseFee=0: an explicit fee above the rate-1 floor is accepted (control)");
  chain.base_fee_ = 20000;
  Check(Has(call("buildtx", mid_fee).body, "TIGHT_CEILING"),
        "high baseFee: an explicit fee below the node's realized fee is REFUSED (was: rate-1 accepted -> frozen)");
  chain.base_fee_ = 0;

  Check(Has(call("estimatefee", "[2, 2]").body, "\"fee\""), "estimatefee(2,2) returns a fee (control)");
  Check(Has(call("estimatefee", "[-1, 2]").body, "out of range"),
        "estimatefee REFUSES a negative inputCount (was: wrapped to a huge u64 -> nonsense fee)");
  Check(Has(call("estimatefee", "[999999999, 2]").body, "out of range"),
        "estimatefee REFUSES an absurdly large inputCount (overflow guard)");

  {
    const std::string p1 = call("buildtx", send_params).body;
    const std::string p2 = call("buildtx", send_params).body;
    const std::string tid = Field(p1, "txidPreview");
    Check(tid.size() == 96 && tid == Field(p2, "txidPreview"),
          "buildtx is deterministic for unchanged state (a pinned confirm won't false-refuse)");
    const std::string badp = R"([")" + to + R"(",1000000,null,null,null,")" + std::string(96, 'a') + R"("])";
    const std::string bad = call("send", badp).body;
    Check(Has(bad, "TX_PREVIEW_MISMATCH") && !Has(bad, "\"txid\""),
          "send REFUSES a stale expected_txid and signs nothing (state-drift guard)");
    const std::string okp = R"([")" + to + R"(",1000000,null,null,null,")" + tid + R"("])";
    Check(Has(call("send", okp).body, "\"txid\""),
          "send with the MATCHING txidPreview succeeds (this is send #1, spending coin A)");
  }

  {
    const std::string bal = call("getbalance", "[]").body;
    Check(Has(bal, "\"available_units\":0,") || Has(bal, "\"available_units\":0}"),
          "getbalance.available_units == 0 after send #1 (committed coin A excluded from the safe-pool sum)");
    Check(!Has(bal, "\"available_units\":50000000"),
          "getbalance no longer counts the committed coin A as available (was: minus-pending only)");
    const std::string lc = call("listcoins", "[]").body;
    Check(Has(lc, "\"status\":\"in_flight\"") && !Has(lc, "\"status\":\"spendable\""),
          "listcoins reports the committed coin A as in_flight, not spendable");
  }

  fund(6, 0x02);

  const std::string r2 = call("send", send_params).body;
  Check(Has(r2, "\"txid\""),
        "send #2 SUCCEEDS spending a FRESH coin at the reused address (was: INSUFFICIENT_FUNDS wedge)");
  Check(!Has(r2, "INSUFFICIENT"), "send #2 does NOT report INSUFFICIENT_FUNDS with spendable money in the wallet");

  specie::walletd::StopWalletRpcServer();
  specie::walletd::wallet_lock(ctx);

  {
    const std::string hist = ReadFile(dir / "history.dat");
    Check(hist.size() >= 8 && hist.compare(0, 8, "SPCHIST1") == 0,
          "history.dat is the keyed-MAC frame (SPCHIST1), not plaintext TSV");
    {
      std::string t = hist;
      t[8] ^= 0xFF;
      std::ofstream o((dir / "history.dat").string(), std::ios::binary);
      o.write(t.data(), std::streamsize(t.size()));
    }
    std::string uerr;
    Check(specie::walletd::wallet_unlock(ctx, PASS, uerr) && ctx.km, "re-unlock after the tamper");
    Check(ctx.outbound.empty(),
          "a TAMPERED history.dat is REJECTED on load (dropped) — never a forged payment opening");
    specie::walletd::wallet_lock(ctx);
  }

  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
