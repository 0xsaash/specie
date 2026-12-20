// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the wallet's persisted-wire replay: listpending and rebroadcast.
// Rebroadcast signs nothing; it re-sends the stored wire byte for byte, so the test runs on a locked
// wallet. It pre-creates <pending_dir>/<txid>.wire files and drives the RPCs over HTTP against a
// programmable FakeChain. Checks that:
//   - listpending enumerates the persisted wires, sorted by txid, with correct sizes;
//   - rebroadcast re-submits the exact stored bytes;
//   - a wire is pruned only on an unambiguous in-chain signal or a terminal structural reject
//     (tx-structure, bad-txns-conservation), and kept otherwise: accepted -> resent,
//     in block chain -> confirmed, missing-or-spent-input (a reorg may restore it) and already in
//     mempool or baseFee-dependent fee rejects -> pending, tx-expired -> expired, other -> failed;
//   - a replay with a txid touches only that tx, and an unknown txid errors.
// Settlement pruning is driven by the tracker and tested in walletd_reemit_test; the end-to-end run
// against a real node is wallet/scripts/mine_verify.sh.

#include "node_tx.hpp"
#include "wallet_rpc.hpp"
#include "wallet_server.hpp"

#include "specie/wallet/chain_client.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/salt_source.h"

#include <crypto/hex_base.h>
#include <tx/transaction.hpp>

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
#include <mutex>
#include <string>
#include <thread>
#include <vector>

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

struct FakeChain : public ChainClient {
  NodeStatus node_status() override { return {true, false, 0, 0, 1, "regtest"}; }
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  std::mutex mu;
  std::vector<std::vector<uint8_t>> sent;
  std::string throw_msg;
  uint64_t get_block_count() override { return 1; }
  Hash get_best_block_hash() override { return Hash{}; }
  WBlock get_block(uint64_t) override { return {}; }
  CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
  Hash broadcast(const std::vector<uint8_t>& raw) override {
    std::string msg;
    {
      std::lock_guard<std::mutex> lk(mu);
      sent.push_back(raw);
      msg = throw_msg;
    }
    if (!msg.empty())
      throw std::runtime_error(msg);
    return Hash{};
  }
  std::vector<std::vector<uint8_t>> drain() {
    std::lock_guard<std::mutex> lk(mu);
    auto v = sent;
    sent.clear();
    return v;
  }
};

static void write_wire(const fs::path& dir, const std::string& txid, const std::vector<uint8_t>& bytes) {
  std::ofstream f(dir / (txid + ".wire"), std::ios::binary);
  f.write(reinterpret_cast<const char*>(bytes.data()), bytes.size());
}

int main() {
  const fs::path dir = fs::temp_directory_path() / "specie-walletd-rebroadcast";
  fs::remove_all(dir);
  const fs::path pending = dir / "pending";
  fs::create_directories(pending);

  XmssTree tree(Seed{});
  auto fixture = [&](uint8_t tag) {
    SignedTx st;
    st.tx.fee = tag + 10;
    st.tx.expiry_height = 100;
    Coin input;
    input.slot = 0;
    input.amount = 100'000;
    input.owner = tree.root();
    st.tx.inputs.push_back({input});
    st.tx.outputs.push_back({100'000 - st.tx.fee, {}, {}});
    specie::walletd::stamp_signing_domain(st.tx, Network::Regtest, 0);
    const auto digest = specie::walletd::node_digest(st.tx);
    st.sigs.push_back(tree.sign_at(tag, digest, [](const std::vector<uint8_t>&) {}));
    return std::pair{HexStr(digest), specie::walletd::node_serialize(st)};
  };
  const auto [txA, wA] = fixture(1);
  const auto [txB, wB] = fixture(2);
  const auto [txC, wC] = fixture(3);
  const std::string txMissing(96, 'd');
  write_wire(pending, txA, wA);
  write_wire(pending, txB, wB);
  write_wire(pending, txC, wC);

  FakeChain chain;
  CoinTracker tracker;
  UrandomSalt salts;

  specie::walletd::WalletContext ctx;
  ctx.net = Network::Regtest;
  ctx.chain = &chain;
  ctx.tracker = &tracker;
  ctx.salts = &salts;
  ctx.digest = specie::walletd::node_digest;
  ctx.serialize_signed = specie::walletd::node_serialize;
  ctx.pending_dir = pending.string();
  ctx.km = nullptr;

  const int port = 20000 + static_cast<int>(::getpid() % 20000);
  specie::walletd::WalletServerOptions opts;
  opts.datadir = dir.string();
  opts.chaintype = "regtest";
  opts.port = port;
  const bool up = specie::walletd::StartWalletRpcServer(ctx, opts);
  Check(up, "walletd RPC server listening");
  if (!up) {
    std::printf("FATAL: bind 127.0.0.1:%d failed\n", port);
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

  {
    const std::string r = call("listpending", "[]");
    Check(Has(r, txA) && Has(r, txB) && Has(r, txC), "listpending lists all 3 persisted wires");
    for (auto size : {wA.size(), wB.size(), wC.size()})
      Check(Has(r, "\"wire_bytes\":" + std::to_string(size)), "listpending reports the wire size");
    std::vector<std::string> ids = {txA, txB, txC};
    std::sort(ids.begin(), ids.end());
    Check(r.find(ids[0]) < r.find(ids[1]) && r.find(ids[1]) < r.find(ids[2]), "listpending is sorted by txid");
  }

  {
    specie::tx::SpecieTransaction damaged;
    if (!specie::tx::Deserialize(wA, damaged))
      throw std::runtime_error("invalid signed test fixture");
    damaged.inputs.at(0).sig.at(0) ^= 1;
    write_wire(pending, txA, specie::tx::Serialize(damaged));
    const auto response = call("rebroadcast", "[\"" + txA + "\"]");
    Check(Has(response, "signature-verification-failed") && chain.drain().empty(),
          "a damaged stored signature is refused before broadcast");
    write_wire(pending, txA, wA);
  }

  {
    chain.throw_msg = "";
    chain.drain();
    const std::string r = call("rebroadcast", "[]");
    Check(Has(r, "\"status\":\"resent\"") && !Has(r, "\"status\":\"failed\""), "rebroadcast(all): accepted -> resent");
    const std::string lp = call("listpending", "[]");
    Check(Has(lp, txA) && Has(lp, txB) && Has(lp, txC), "resent wires are KEPT (not pruned until confirmed)");
    const auto got = chain.drain();
    Check(got.size() == 3, "broadcast() called once per pending wire");
    bool exact = false;
    for (const auto& s : got)
      if (s == wA)
        exact = true;
    Check(exact, "the EXACT stored wire bytes are re-submitted (byte-identical, no rebuild)");
  }

  {
    chain.throw_msg = "RPC error in sendrawtransaction: Transaction already in block chain";
    const std::string r = call("rebroadcast", "[\"" + txA + "\"]");
    Check(Has(r, "\"status\":\"confirmed\""), "replay of an on-chain tx -> confirmed");
    const std::string lp = call("listpending", "[]");
    Check(!Has(lp, txA) && Has(lp, txB) && Has(lp, txC), "confirmed tx pruned; the others untouched");
  }

  {
    chain.throw_msg = "RealChainClient: RPC error in sendrawtransaction: missing-or-spent-input";
    const std::string r = call("rebroadcast", "[\"" + txB + "\"]");
    Check(Has(r, "\"status\":\"pending\""), "node's ambiguous 'missing-or-spent-input' -> pending (KEEP)");
    Check(Has(call("listpending", "[]"), txB), "missing-or-spent wire KEPT (a reorg may restore the input)");
  }

  {
    chain.throw_msg = "RPC error in sendrawtransaction: txn-already-in-mempool";
    const std::string r = call("rebroadcast", "[\"" + txC + "\"]");
    Check(Has(r, "\"status\":\"pending\""), "already-in-mempool -> pending");
    Check(Has(call("listpending", "[]"), txC), "still-pending tx is KEPT (replay may still be needed)");
  }

  {
    chain.throw_msg = "RPC error in sendrawtransaction: bad-txns-signature-invalid";
    const std::string r = call("rebroadcast", "[\"" + txC + "\"]");
    Check(Has(r, "\"status\":\"failed\"") && Has(r, "signature-invalid"), "real rejection -> failed + error surfaced");
    Check(Has(call("listpending", "[]"), txC), "failed replay is KEPT (errs toward keeping the wire)");
  }

  {
    chain.throw_msg = "RPC error in sendrawtransaction: bad-signature";
    const std::string r = call("rebroadcast", "[\"" + txC + "\"]");
    Check(Has(r, "\"status\":\"failed\"") && Has(r, "bad-signature") && Has(call("listpending", "[]"), txC),
          "a signature rejection preserves the pending wire");
    chain.throw_msg = "tx-structure";
    const auto terminal = call("rebroadcast", "[\"" + txC + "\"]");
    Check(Has(terminal, "\"status\":\"abandoned\"") && !Has(call("listpending", "[]"), txC),
          "a terminal structure rejection prunes the wire");
  }

  {
    chain.throw_msg = "RPC error in sendrawtransaction: min-fee-not-met";
    const std::string r = call("rebroadcast", "[\"" + txB + "\"]");
    Check(Has(r, "\"status\":\"pending\""), "transient 'min-fee-not-met' -> pending (KEEP — baseFee may drop)");
    Check(Has(call("listpending", "[]"), txB), "fee-rejected wire KEPT (not terminal -> retry)");
  }

  {
    chain.throw_msg = "RealChainClient: RPC error in sendrawtransaction: tx-expired";
    const std::string r = call("rebroadcast", "[\"" + txB + "\"]");
    Check(Has(r, "\"status\":\"expired\""), "node's 'tx-expired' -> expired");
    Check(Has(call("listpending", "[]"), txB),
          "expired wire KEPT on the node's verdict (pruned only by the scanned-tip margin in release_expired_freezes)");
  }

  {
    chain.throw_msg = "";
    const std::string r = call("rebroadcast", "[\"" + txMissing + "\"]");
    Check(Has(r, "\"error\"") && Has(r, "no pending wire"), "rebroadcast(unknown txid) -> error");
  }

  specie::walletd::StopWalletRpcServer();
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
