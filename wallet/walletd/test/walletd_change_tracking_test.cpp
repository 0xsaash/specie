// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that a spend's own change output is watched after broadcast, so its coin shows in balance.
//
// The sharp case is bridgelock with an explicit JSON null change_to: change still goes to the
// wallet's own change address, and that owner must be watched exactly as when the argument is
// omitted. The test drives the real bridgelock RPC and checks the change owner is watched.
// It also checks that a destination or chain id that is not a canonical field word is refused
// for both preview and confirm, before any coin is selected or any one-time leaf is bound.

#include "regtest_chain_client.hpp"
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
  const fs::path dir = fs::temp_directory_path() / ("specie-change-track-" + std::to_string(::getpid()));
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
  {
    std::string ce;
    Check(specie::walletd::declare_wallet_creation(ctx, bip, ce),
          "declare the wallet's creation before its first unlock");
  }
  Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km && ctx.signer, "wallet_unlock");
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
  Check(tracker.spendable(19).size() == 1, "one spendable coin funds the lock");

  const OwnerRoot change_owner = ctx.km->peek_change_address();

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

  std::string chain_id, dest;
  for (int i = 0; i < 12; ++i) {
    chain_id += "01000000";
    dest += "02000000";
  }

  {
    std::string bad;
    for (int i = 0; i < 12; ++i)
      bad += "2e2ac0ea";
    const size_t bound_before = ctx.signer->bindings().size();
    const std::string small_lock = call("bridgelock",
                                        "[" + std::to_string(specie::wallet::MIN_LOCK_AMOUNT_UNITS - 1) + R"(,")" +
                                            chain_id + R"(",1,")" + dest + R"(",null,null])")
                                       .body;
    Check(Has(small_lock, "a_lock must be at least") && !Has(small_lock, "\"txid\""),
          "a lock below the consensus minimum is refused before signing");
    const std::string pv =
        call("bridgelock", R"([1000000,")" + chain_id + R"(",1,")" + bad + R"(",null,null,null,true])").body;
    Check(Has(pv, "canonical") && Has(pv, "dest") && !Has(pv, "mint_commitment"),
          "bridgelock PREVIEW with a non-canonical dest is refused at parse (names dest, no preview built)");
    const std::string cf = call("bridgelock", R"([1000000,")" + chain_id + R"(",1,")" + bad + R"(",null,null])").body;
    Check(Has(cf, "canonical") && !Has(cf, "\"txid\""),
          "bridgelock CONFIRM with a non-canonical dest is refused (no txid)");
    const std::string cid =
        call("bridgelock", R"([1000000,")" + bad + R"(",1,")" + dest + R"(",null,null,null,true])").body;
    Check(Has(cid, "canonical") && Has(cid, "chain_id"),
          "a non-canonical chain_id is refused the same way (names chain_id)");
    Check(ctx.signer->bindings().size() == bound_before, "nothing was bound by the refused attempts (no leaf burned)");
  }
  const std::string lock_params = R"([1000000,")" + chain_id + R"(",1,")" + dest + R"(",null,null])";
  const std::string lr = call("bridgelock", lock_params).body;
  Check(Has(lr, "\"txid\""), "bridgelock (explicit-null change_to) signs + broadcasts");

  const uint64_t bal_before = tracker.balance(25).confirmed;
  {
    WBlock b;
    b.height = 25;
    WTx t;
    t.coinbase = false;
    t.outputs = {{7'000'000, change_owner, mksalt(0x33)}};
    b.txs = {t};
    tracker.process_block(b);
  }
  const uint64_t bal_after = tracker.balance(25).confirmed;
  Check(bal_after == bal_before + 7'000'000,
        "the change coin at the OWN change address is tracked / counted in getbalance after bridgelock "
        "with an explicit-null change_to (was: params.size()>5 skipped the watch -> invisible until a rescan)");

  // Boot the public reader from the on-disk manifest while the signer is still
  // open, so a shutdown hook cannot mask an omitted change-root checkpoint.
  CoinTracker public_tracker;
  WalletContext reader;
  reader.tracker = &public_tracker;
  reader.watchonly_path = ctx.watchonly_path;
  reader.net = Network::Testnet;
  Check(specie::walletd::load_watchonly(reader) == 0 && !reader.pub_active_root,
        "an otherwise valid public manifest cannot cross networks");
  reader.net = Network::Regtest;
  reader.account = 1;
  Check(specie::walletd::load_watchonly(reader) == 0 && !reader.pub_active_root,
        "an otherwise valid public manifest cannot cross accounts");
  reader.account = 0;
  Check(specie::walletd::load_watchonly(reader) == 2 && reader.pub_active_root == R,
        "locked startup loads both branches and displays the receiving owner at their common index");
  WBlock receipt;
  receipt.height = 25;
  WTx payment;
  payment.outputs = {{7'000'000, change_owner, mksalt(0x33)}};
  receipt.txs = {payment};
  public_tracker.process_block(receipt);
  Check(public_tracker.balance(25).confirmed == 7'000'000,
        "the public reader counts change from the first payment without unlocking");

  specie::walletd::StopWalletRpcServer();
  specie::walletd::wallet_lock(ctx);
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
