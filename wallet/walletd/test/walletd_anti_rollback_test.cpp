// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Integration test of the wallet's anti-rollback protections against a running walletd.
// It checks two properties that only an end-to-end run can show.
// First, a tampered used-coin freeze file (used.dat) fails closed across a restart: the wallet
// stays fully locked, so a retry cannot come up with an empty freeze set and re-sign a used
// one-time key. Second, the freshness state (high-water mark) survives a lock/unlock under its
// keyed MAC. Also checks that signing is refused while the wallet scan lags the node tip.
// Key generation makes this test slow.

#include "regtest_chain_client.hpp"
#include "specie/wallet/wallet_mac.h"
#include "wallet_rpc.hpp"
#include "wallet_server.hpp"
#include "node_tx.hpp"

#include "specie/wallet/address.h"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/highwater.h"
#include "specie/wallet/salt_source.h"

#include <univalue.h>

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
static std::vector<uint8_t> Slurp(const fs::path& p) {
  std::ifstream f(p, std::ios::binary);
  return std::vector<uint8_t>((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}
static void Spew(const fs::path& p, const std::vector<uint8_t>& v) {
  std::ofstream f(p, std::ios::binary | std::ios::trunc);
  f.write(reinterpret_cast<const char*>(v.data()), std::streamsize(v.size()));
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
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t get_block_count() override { return 20; }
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
  Hash broadcast(const std::vector<uint8_t>&) override {
    Hash h{};
    h[0] = ++n_;
    return h;
  }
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
  {
    struct GapChain : specie::wallet::test::RegtestChainClient {
      uint64_t count_ = 100;
      bool synced_ = true;
      uint64_t prune_ = 0;
      uint64_t get_base_fee() override { return 0; }
      bool node_network_synced() override { return synced_; }
      uint64_t node_prune_height() override { return prune_; }
      uint64_t get_block_count() override { return count_; }
      Hash get_best_block_hash() override { return {}; }
      WBlock get_block(uint64_t h) override {
        WBlock b;
        b.height = h;
        return b;
      }
      CoinStatus get_coin(const Hash&) override { return {}; }
      Hash broadcast(const std::vector<uint8_t>&) override { return {}; }
    } gc;
    WalletContext w;
    w.chain = &gc;
    w.highwater.birthday = 0;
    auto msg = [&](uint64_t scanned) -> std::string {
      w.highwater.last_scanned_height = scanned;
      try {
        specie::walletd::require_sign_freshness(w, scanned);
        return "";
      } catch (const UniValue& e) {
        return e["message"].isStr() ? e["message"].get_str() : "(no message)";
      } catch (...) {
        return "(non-UniValue throw)";
      }
    };
    Check(msg(50).find("WALLET_SYNCING") != std::string::npos,
          "sign gate REFUSES while the wallet scan (50) is behind the node tip (99) — incomplete chain floor");
    Check(msg(99).empty(), "sign gate PASSES once the wallet scan reaches the node tip (99)");
  }

  const fs::path dir = fs::temp_directory_path() / ("specie-anti-rollback-" + std::to_string(::getpid()));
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
  ctx.highwater_path = (dir / "keys" / "highwater").string();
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
  auto fund = [&](uint64_t height, uint8_t tag) {
    WBlock b;
    b.height = height;
    WTx t;
    t.coinbase = false;
    t.outputs = {{50'000'000, R, mksalt(tag), tag}};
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
  Check(specie::walletd::StartWalletRpcServer(ctx, opts), "walletd RPC server listening");

  std::string cookie;
  for (int i = 0; i < 40 && cookie.empty(); ++i) {
    const std::string c = ReadCookie(dir / ".cookie");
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

  Check(Has(call("send", send_params).body, "\"txid\""), "send #1 succeeds; writes used.dat + highwater");
  Check(fs::exists(dir / "used.dat"), "used.dat written after the spend");
  Check(fs::exists(dir / "keys" / "highwater"), "keys/highwater written after the spend");
  {
    auto u = Slurp(dir / "used.dat");
    Check(u.size() >= 8 && std::string(u.begin(), u.begin() + 8) == "SPCUSED1",
          "used.dat is the framed keyed-MAC format (not legacy hex lines)");
  }

  specie::walletd::StopWalletRpcServer();

  const auto seed_fn = [&](const Path& p) { return ctx.km->derive_path_seed(p.change, p.index); };
  auto used_body = Slurp(dir / "used.dat");
  Check(wallet_mac_verify_strip(used_body, seed_fn), "used set MAC verifies");
  auto extra = used_body;
  extra.push_back(0);
  wallet_mac_append(extra, seed_fn);
  auto duplicate = used_body;
  duplicate[8]++;
  duplicate.insert(duplicate.end(), used_body.begin() + 12, used_body.begin() + 12 + Hash{}.size());
  wallet_mac_append(duplicate, seed_fn);
  specie::walletd::wallet_lock(ctx);
  Check(ctx.km == nullptr, "wallet_lock cleared km");
  const std::vector<uint8_t> used_good = Slurp(dir / "used.dat");
  {
    std::vector<uint8_t> bad = used_good;
    bad.back() ^= 0x01;
    Spew(dir / "used.dat", bad);
    std::string e2;
    const bool ok = specie::walletd::wallet_unlock(ctx, PASS, e2);
    Check(!ok, "re-unlock with a tampered used.dat is REFUSED");
    Check(ctx.km == nullptr,
          "wallet stays FULLY LOCKED after the tampered-used.dat unlock (was: half-open km set -> retry "
          "comes up with an EMPTY freeze set -> re-sign an already-used key -> theft)");
    std::string e3;
    Check(!specie::walletd::wallet_unlock(ctx, PASS, e3) && ctx.km == nullptr,
          "a RETRY is still refused (not treated as already-unlocked)");
  }

  for (const auto& malformed : {extra, duplicate}) {
    Spew(dir / "used.dat", malformed);
    std::string err;
    Check(!specie::walletd::wallet_unlock(ctx, PASS, err) && !ctx.km,
          "unlock requires an exact record count and unique used coins");
  }
  Spew(dir / "used.dat", used_good);
  std::string e4;
  Check(specie::walletd::wallet_unlock(ctx, PASS, e4) && ctx.km,
        "re-unlock with the restored used.dat SUCCEEDS (control: the guard is not over-broad)");

  {
    auto seed_fn = [&](const specie::wallet::Path& p) { return ctx.km->derive_path_seed(p.change, p.index); };
    auto hw = specie::wallet::highwater_load((dir / "keys" / "highwater").string(), seed_fn);
    Check(hw.has_value(), "keys/highwater reloads under its keyed MAC after a real lock/unlock (durable + authentic)");
    Check(hw && hw->last_scanned_height > 0,
          "the persisted last_scanned height survived the restart (the anti-rollback floor is durable)");
  }

  {
    const uint64_t pre = ctx.signer->next_leaf_for(0, 0);
    Check(pre >= 1, "send #1 advanced (0,0)'s next_leaf past the in-flight leaf");
    Check(fs::exists(dir / "vault.bin"), "the in-flight bind autosaved the vault replica");
    auto rollback_local = [&] {
      fs::remove(dir / "bindings.dat");
      fs::remove(dir / "keys" / "highwater");
      fs::remove(dir / "keys" / "tree0");
      ctx.highwater = specie::wallet::HighWater{};
    };
    CoinTracker rolled_tracker;
    ctx.tracker = &rolled_tracker;

    specie::walletd::wallet_lock(ctx);
    rollback_local();
    std::string ec;
    Check(specie::walletd::wallet_unlock(ctx, PASS, ec) && ctx.km, "re-unlock after local rollback (vault kept)");
    const uint64_t with_vault = ctx.signer->next_leaf_for(0, 0);

    specie::walletd::wallet_lock(ctx);
    rollback_local();
    fs::remove(dir / "vault.bin");
    std::string ec2;
    Check(with_vault >= pre, "the intact vault keeps the next leaf above the in-flight binding");
    Check(!specie::walletd::wallet_unlock(ctx, PASS, ec2) && !ctx.km && !ctx.signer &&
              ec2.find("signing-range vault is missing") != std::string::npos,
          "losing the vault after local rollback keeps the enrolled wallet locked");
  }

  specie::walletd::wallet_lock(ctx);
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
