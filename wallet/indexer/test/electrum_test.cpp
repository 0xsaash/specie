// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the Electrum serving layer (electrum.hpp) over a real loopback socket.
// An ElectrumServer is started on a MemIndexStore filled by the Indexer, then driven with
// newline-delimited JSON-RPC 2.0 as btc-rpc-explorer does: server.version,
// blockchain.scripthash.get_balance, get_history and listunspent, an unknown scripthash
// (which must not be credited), and a method-not-found.
// It checks the scripthash-to-owner mapping and that socket responses relay the store faithfully.

#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>

#include <chrono>
#include <cstdio>
#include <mutex>
#include <string>
#include <thread>

#include <univalue.h>

#include "mock_chain_client.h"
#include "specie/wallet/abi.h"
#include "specie/wallet/address.h"

#include "electrum.hpp"
#include "index_store.hpp"
#include "indexer.hpp"

using namespace specie::wallet;
using specie::indexer::ElectrumServer;
using specie::indexer::Indexer;
using specie::indexer::MemIndexStore;
using specie::indexer::owner_scripthash;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

static OwnerRoot mkowner(uint8_t b) {
  OwnerRoot o{};
  o[0] = b;
  return o;
}
static Salt mksalt(uint8_t b) {
  Salt s{};
  s[0] = b;
  return s;
}
static Hash mktxid(uint8_t b) {
  Hash h{};
  h[0] = b;
  h[31] = b;
  return h;
}
static Hash mkblockhash(uint8_t b) {
  Hash h{};
  h[0] = 0xbb;
  h[1] = b;
  return h;
}
static Hash commit(uint64_t a, const OwnerRoot& o, const Salt& s) {
  Hash c{};
  specie_commit(a, o.data(), s.data(), c.data());
  return c;
}

static bool PortFree(int port) {
  const int s = ::socket(AF_INET, SOCK_STREAM, 0);
  if (s < 0)
    return false;
  sockaddr_in a{};
  a.sin_family = AF_INET;
  a.sin_port = htons(uint16_t(port));
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  const bool ok = ::bind(s, reinterpret_cast<sockaddr*>(&a), sizeof(a)) == 0;
  ::close(s);
  return ok;
}
static int PickFreePort() {
  const int base = 20000 + static_cast<int>(::getpid() % 20000);
  for (int i = 0; i < 512; ++i) {
    const int p = 20000 + ((base - 20000 + i) % 20000);
    if (PortFree(p))
      return p;
  }
  return base;
}

static std::string rpc(int port, const std::string& method, const std::string& params) {
  const int s = ::socket(AF_INET, SOCK_STREAM, 0);
  if (s < 0)
    return "";
  sockaddr_in a{};
  a.sin_family = AF_INET;
  a.sin_port = htons(uint16_t(port));
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (::connect(s, reinterpret_cast<sockaddr*>(&a), sizeof(a)) != 0) {
    ::close(s);
    return "";
  }
  const std::string req = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"" + method + "\",\"params\":" + params + "}\n";
  (void)::send(s, req.data(), req.size(), 0);
  std::string buf;
  char tmp[8192];
  for (;;) {
    const ssize_t n = ::recv(s, tmp, sizeof(tmp), 0);
    if (n <= 0)
      break;
    buf.append(tmp, size_t(n));
    if (buf.find('\n') != std::string::npos)
      break;
  }
  ::close(s);
  const auto nl = buf.find('\n');
  return nl == std::string::npos ? buf : buf.substr(0, nl);
}

int main() {
  const OwnerRoot A = mkowner(0xA1), B = mkowner(0xB2);
  const Salt sCb = mksalt(1), sB = mksalt(3), sChg = mksalt(4);
  const Hash cbCommit = commit(50'000'000, A, sCb);

  WTx cb;
  cb.txid = mktxid(10);
  cb.coinbase = true;
  cb.outputs.push_back(WOutput{50'000'000, A, sCb});
  WBlock b0;
  b0.height = 0;
  b0.hash = mkblockhash(0);
  b0.txs = {cb};
  b0.time = 1781000000;
  b0.mediantime = 1781000000;

  WTx send;
  send.txid = mktxid(12);
  send.coinbase = false;
  send.inputs.push_back(WInput{cbCommit, {}, {}});
  send.outputs.push_back(WOutput{30'000'000, B, sB});
  send.outputs.push_back(WOutput{19'000'000, A, sChg});
  WBlock b1;
  b1.height = 1;
  b1.hash = mkblockhash(1);
  b1.txs = {send};
  b1.time = 1781000600;
  b1.mediantime = 1781000600;

  mock::MockChainClient chain;
  chain.add_block(b0);
  chain.add_block(b1);
  MemIndexStore store;
  Indexer ix(chain, store, Network::Regtest);
  ix.sync_once();

  const uint64_t balA = store.balance_for_owner(A);
  const uint64_t balB = store.balance_for_owner(B);
  const auto utxoA = store.unspent_for_owner(A);
  Check(balA == 19'000'000 && balB == 30'000'000, "store populated: A=19e6 (change), B=30e6");

  std::mutex store_mtx;
  const int port = PickFreePort();
  ElectrumServer srv(store, store_mtx, port);
  std::thread th([&] { srv.run(); });

  bool up = false;
  for (int i = 0; i < 200 && !up; ++i) {
    const int s = ::socket(AF_INET, SOCK_STREAM, 0);
    sockaddr_in a{};
    a.sin_family = AF_INET;
    a.sin_port = htons(uint16_t(port));
    a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    up = ::connect(s, reinterpret_cast<sockaddr*>(&a), sizeof(a)) == 0;
    ::close(s);
    if (!up)
      std::this_thread::sleep_for(std::chrono::milliseconds(10));
  }
  Check(up, "Electrum server is listening on the loopback port");

  const std::string shA = owner_scripthash(A);
  const std::string shUnknown = owner_scripthash(mkowner(0xEE));
  auto parse = [](const std::string& s) {
    UniValue v;
    v.read(s);
    return v;
  };

  {
    UniValue v = parse(rpc(port, "server.version", "[\"unit\",\"1.4\"]"));
    const UniValue& r = v["result"];
    Check(r.isArray() && r.size() == 2 && r[0].isStr() && r[0].get_str().find("Specie") != std::string::npos,
          "server.version -> [SpecieElectrum..., 1.4]");
  }

  {
    UniValue v = parse(rpc(port, "blockchain.scripthash.get_balance", "[\"" + shA + "\"]"));
    const UniValue& r = v["result"];
    Check(r.isObject() && uint64_t(r["confirmed"].getInt<int64_t>()) == balA,
          "get_balance(A).confirmed == store balance (19e6)");
  }

  {
    UniValue v = parse(rpc(port, "blockchain.scripthash.get_balance", "[\"" + shUnknown + "\"]"));
    const UniValue& r = v["result"];
    Check(r.isObject() && r["confirmed"].getInt<int64_t>() == 0 && r["unconfirmed"].getInt<int64_t>() == 0,
          "get_balance(unknown owner) -> 0/0 (no false credit)");
  }

  {
    UniValue v = parse(rpc(port, "blockchain.scripthash.listunspent", "[\"" + shA + "\"]"));
    const UniValue& r = v["result"];
    uint64_t sum = 0;
    for (size_t i = 0; i < r.size(); ++i)
      sum += uint64_t(r[i]["value"].getInt<int64_t>());
    Check(r.isArray() && r.size() == utxoA.size() && sum == balA,
          "listunspent(A) matches the store's unspent set (count + total value)");
  }

  {
    UniValue v = parse(rpc(port, "blockchain.scripthash.get_history", "[\"" + shA + "\"]"));
    const UniValue& r = v["result"];
    Check(r.isArray() && r.size() >= 1, "get_history(A) returns the owner's tx history");
  }

  {
    UniValue v = parse(rpc(port, "blockchain.nonexistent.method", "[]"));
    const UniValue& e = v["error"];
    Check(e.isObject() && e["code"].getInt<int64_t>() == -32601, "unknown method -> error -32601 (method not found)");
  }

  srv.stop();
  {
    const int s = ::socket(AF_INET, SOCK_STREAM, 0);
    sockaddr_in a{};
    a.sin_family = AF_INET;
    a.sin_port = htons(uint16_t(port));
    a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    (void)::connect(s, reinterpret_cast<sockaddr*>(&a), sizeof(a));
    ::close(s);
  }
  th.join();
  std::this_thread::sleep_for(std::chrono::milliseconds(50));

  std::printf(g_fail ? "\nFAILED (%d failure(s))\n" : "\nOK — Electrum serving layer verified\n", g_fail);
  return g_fail ? 1 : 0;
}
