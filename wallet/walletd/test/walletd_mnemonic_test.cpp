// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Live recovery-phrase backup and restore test for the wallet daemon.
// Runs the real wallet RPC server and prover: BIP39 phrase -> PBKDF2 seed -> key manager -> XMSS
// keygen -> address. Checks createwallet -> exportmnemonic -> lock -> importmnemonic yields the same
// address, that a mangled-whitespace paste restores the same wallet, that a different phrase gives a
// different address, and that restore onto a wiped keychain is deterministic.
// It is the end-to-end gate for the mnemonic feature.

#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"
#include "specie/wallet/bip39.h"
#include "wallet_server.hpp"

#include "specie/wallet/chain_client.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/salt_source.h"
#include "node_tx.hpp"

#include <event2/buffer.h>
#include <event2/event.h>
#include <event2/http.h>

#include <stdexcept>
#include <unistd.h>

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <string>
#include <thread>

namespace fs = std::filesystem;
using namespace specie::wallet;

static int g_fail = 0;
static void Check(bool c, const std::string& w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w.c_str());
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

static std::string JStr(const std::string& body, const std::string& key) {
  const std::string k = "\"" + key + "\":\"";
  auto i = body.find(k);
  if (i == std::string::npos)
    return "";
  i += k.size();
  auto j = body.find('"', i);
  return body.substr(i, j - i);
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
  uint64_t get_block_count() override { return 0; }
  Hash get_best_block_hash() override { return Hash{}; }
  WBlock get_block(uint64_t) override { throw std::runtime_error("no blocks"); }
  CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
};

struct Server {
  fs::path dir;
  int port;
  std::string auth;
  FakeChain chain;
  CoinTracker tracker;
  UrandomSalt salts;
  specie::walletd::WalletContext ctx;
  bool start() {
    fs::create_directories(dir / "keys");
    ctx.net = Network::Regtest;
    ctx.km = nullptr;
    ctx.tracker = &tracker;
    ctx.chain = &chain;
    ctx.salts = &salts;
    ctx.digest = specie::walletd::node_digest;
    ctx.serialize_signed = specie::walletd::node_serialize;
    ctx.seed_path = (dir / "seed.enc").string();
    ctx.keys_dir = (dir / "keys").string();
    ctx.watchonly_path = (dir / "watchonly.dat").string();
    specie::walletd::WalletServerOptions opts;
    opts.datadir = dir.string();
    opts.chaintype = "regtest";
    opts.port = port;
    if (!specie::walletd::StartWalletRpcServer(ctx, opts))
      return false;
    std::string cookie;
    for (int i = 0; i < 60 && cookie.empty(); ++i) {
      cookie = ReadFile(dir / ".cookie");
      if (cookie.empty())
        std::this_thread::sleep_for(std::chrono::milliseconds(50));
    }
    auth = Base64(cookie);
    return Has(cookie, "__cookie__:");
  }
  Resp call(const std::string& method, const std::string& params) {
    return HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":")" + method + R"(","params":)" + params + "}");
  }
  void stop() { specie::walletd::StopWalletRpcServer(); }
};

int main() {
  const int base_port = 20000 + static_cast<int>(::getpid() % 20000);

  Server a;
  a.dir = fs::temp_directory_path() / "specie-walletd-mnemonic-a";
  a.port = base_port;
  fs::remove_all(a.dir);
  Check(a.start(), "daemon A: RPC server listening (locked, fresh datadir)");
  if (g_fail) {
    std::printf("FATAL: server A failed to start\n");
    return 1;
  }

  Resp gi0 = a.call("getinfo", "[]");
  Check(Has(gi0.body, "\"needs_setup\":true"), "getinfo needs_setup=true before any wallet exists");

  Resp cwEmpty = a.call("createwallet", R"(["", 24])");
  Check(Has(cwEmpty.body, "error") && Has(cwEmpty.body, "empty") && !Has(cwEmpty.body, "\"mnemonic\""),
        "createwallet with an EMPTY passphrase is REFUSED");

  Resp cw = a.call("createwallet", R"(["hunter2", 24])");
  Check(cw.code == 200 && Has(cw.body, "\"mnemonic\""), "createwallet HTTP 200 + returns a phrase");
  Check(Has(cw.body, "WEAK_PASSPHRASE"), "a short passphrase returns a non-blocking WEAK_PASSPHRASE warning");
  const std::string mnemonic = JStr(cw.body, "mnemonic");
  const std::string addr0 = JStr(cw.body, "address");
  Check(std::count(mnemonic.begin(), mnemonic.end(), ' ') == 23, "createwallet phrase is 24 words");
  Check(!addr0.empty(), "createwallet returns an address");

  Resp ga = a.call("getaddress", "[]");
  Check(JStr(ga.body, "address") == addr0, "getaddress == createwallet address (unlocked)");
  Check(Has(a.call("getinfo", "[]").body, "\"needs_setup\":false"), "getinfo needs_setup=false after createwallet");

  Resp ex = a.call("exportmnemonic", R"(["hunter2"])");
  Check(JStr(ex.body, "mnemonic") == mnemonic, "exportmnemonic reveals the same phrase");
  Resp exBad = a.call("exportmnemonic", R"(["wrongpw"])");
  Check(Has(exBad.body, "error") && !Has(exBad.body, "\"mnemonic\""), "exportmnemonic wrong passphrase -> error");

  Check(a.call("walletlock", "[]").code == 200, "walletlock");
  Resp im = a.call("importmnemonic", "[" + (R"(")" + mnemonic + R"(")") + R"(, "newpass99"])");
  Check(im.code == 200 && Has(im.body, "\"restored\":true"), "importmnemonic restored");
  Check(JStr(im.body, "address") == addr0, "RESTORE reproduces the SAME address (round-trip)");
  Resp ex2 = a.call("exportmnemonic", R"(["newpass99"])");
  Check(JStr(ex2.body, "mnemonic") == mnemonic, "post-restore export under new passphrase");

  {
    using specie::wallet::bip39_canonicalize;
    using specie::wallet::bip39_to_seed;
    std::string mangled = " " + mnemonic;
    {
      const size_t sp = mangled.find(' ', 2);
      mangled.insert(sp, " ");
    }
    {
      const size_t sp2 = mangled.rfind(' ');
      mangled[sp2] = '\t';
    }
    mangled += "\n";
    Check(bip39_canonicalize(mangled) == mnemonic, "unit: canonicalize(mangled) == the paper phrase");
    Check(bip39_canonicalize("  a  b\tc\n") == "a b c" && bip39_canonicalize("") == "",
          "unit: collapses runs, trims, empty stays empty");
    Check(!(bip39_to_seed(mangled) == bip39_to_seed(mnemonic)),
          "precondition: the RAW mangled bytes derive a DIFFERENT seed (why the boundary must canonicalize)");
    Check(a.call("walletlock", "[]").code == 200, "walletlock");
    std::string js;
    for (char c : mangled) {
      if (c == '\t')
        js += "\\t";
      else if (c == '\n')
        js += "\\n";
      else if (c == '"')
        js += "\\\"";
      else
        js += c;
    }
    Resp im3 = a.call("importmnemonic", "[\"" + js + "\", \"pass3pass3\"]");
    Check(im3.code == 200 && Has(im3.body, "\"restored\":true"),
          "importmnemonic accepts the mangled paste (whitespace is not information)");
    Check(JStr(im3.body, "address") == addr0,
          "... and restores the SAME wallet as the canonical phrase (same address)");
    Resp ex3 = a.call("exportmnemonic", R"(["pass3pass3"])");
    Check(JStr(ex3.body, "mnemonic") == mnemonic,
          "exportmnemonic returns the CANONICAL phrase (what the paper says), not the paste");
  }

  Check(a.call("walletlock", "[]").code == 200, "walletlock (cross-seed)");
  const std::string other =
      "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon "
      "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon art";
  Resp im_x = a.call("importmnemonic", "[" + (R"(")" + other + R"(")") + R"(, "pw2", true, true])");
  Check(im_x.code == 200 && Has(im_x.body, "\"restored\":true"), "importmnemonic (different seed, confirmed) restored");
  const std::string addrOther = JStr(im_x.body, "address");
  Check(!addrOther.empty() && addrOther != addr0,
        "a DIFFERENT seed returns a DIFFERENT address (old tree state was cleared, was: returned addr0)");
  Check(JStr(a.call("getaddress", "[]").body, "address") == addrOther,
        "getaddress now returns the new seed's address, not the old tree's");

  Check(a.call("walletlock", "[]").code == 200, "walletlock (2)");
  Resp imBad = a.call("importmnemonic", R"(["not a valid bip39 phrase at all", "x"])");
  Check(Has(imBad.body, "error"), "importmnemonic invalid phrase -> error");

  Check(a.call("walletlock", "[]").code == 200, "walletlock (3)");
  fs::remove_all(a.dir / "keys");
  fs::create_directories(a.dir / "keys");
  fs::remove(a.dir / "seed.enc");
  Resp im2 = a.call("importmnemonic", "[" + (R"(")" + mnemonic + R"(")") + R"(, "freshpass", false, true])");
  Check(JStr(im2.body, "address") == addr0, "restore onto a WIPED keychain -> SAME address (deterministic)");
  a.stop();

  fs::remove_all(a.dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
