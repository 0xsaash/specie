// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet lifecycle test over HTTP against a live in-process regtest node.
// It derives an owner from a fixed seed, mines a coinbase to it, builds a spend, signs the
// transaction digest with the live XMSS-root scheme, and broadcasts it with sendrawtransaction.
// The node mempool verifies the signature under consensus rules before accepting.
// The test then mines the pool and checks over RPC that the input is spent and the recipient
// output is live. It covers the wire format, signature verification, mining and confirmation.
// Each run uses its own data directory and port so concurrent test runs do not collide.

#include <node/node_context.hpp>
#include <rpc/rpc_server_init.hpp>
#include <tx/transaction.hpp>

#include "node_tx.hpp"
#include "real_chain_client.hpp"

#include "specie/wallet/salt_source.h"
#include "specie/wallet/specie_wallet.h"
#include "specie/wallet/tx_builder.h"
#include "specie/wallet/tx_sign.h"

#include <unistd.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <optional>
#include <string>
#include <thread>
#include <vector>

namespace fs = std::filesystem;
using namespace specie::wallet;
using specie::walletd::RealChainClient;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}
static specie::tx::Word toW(const Hash& h) {
  specie::tx::Word w{};
  std::copy(h.begin(), h.end(), w.begin());
  return w;
}
static Hash toH(const specie::tx::Word& w) {
  Hash h{};
  std::copy(w.begin(), w.end(), h.begin());
  return h;
}

class ReplaySalt : public SaltSource {
public:
  explicit ReplaySalt(std::vector<Salt> q) : q_(std::move(q)) {}
  Salt next() override { return q_.at(i_++); }
  std::vector<Salt> q_;
  size_t i_ = 0;
};

int main() {
  OwnerRoot mine{};
  std::vector<Salt> salts;
  {
    for (int i = 0; i < 4; ++i) {
      Salt s{};
      for (int b = 0; b < 48; ++b)
        s[b] = (b % 4 == 3) ? 0 : uint8_t((i * 53 + b * 7 + 1) % 251);
      salts.push_back(s);
    }
  }
  std::array<uint8_t, 48> seed{};
  for (int i = 0; i < 48; ++i)
    seed[i] = uint8_t(i * 5 + 3);
  void* xhandle = nullptr;
  Check(specie_xmss_keygen(seed.data(), mine.data(), &xhandle) == 1 && xhandle, "keygen owner (live XMSS)");

  const fs::path dir = fs::temp_directory_path() / ("specie-wallet-real-e2e-" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir);
  const int port = 20000 + static_cast<int>(::getpid() % 20000);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  Check(node->Startup(), "node Startup (regtest)");
  specie::rpc::RpcServerOptions opts;
  opts.datadir = dir.string();
  opts.chaintype = "regtest";
  opts.port = port;
  const bool rpc_up = specie::rpc::StartNodeRpcServer(*node, opts);
  Check(rpc_up, "node HTTP RPC server listening");
  if (!rpc_up) {
    std::printf("FATAL: RPC server failed to bind 127.0.0.1:%d (busy?) — clean fail, not a crash\n", port);
    return 1;
  }
  const std::string cookie_nested = (dir / "regtest" / ".cookie").string();
  const std::string cookie_flat = (dir / ".cookie").string();
  auto cookie_ready = [](const std::string& p) {
    std::ifstream f(p);
    return f.good() && f.peek() != EOF;
  };
  std::string cookie = cookie_nested;
  for (int i = 0; i < 40; ++i) {
    if (cookie_ready(cookie_nested)) {
      cookie = cookie_nested;
      break;
    }
    if (cookie_ready(cookie_flat)) {
      cookie = cookie_flat;
      break;
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(50));
  }
  RealChainClient cli("127.0.0.1", port, cookie);

  const uint64_t coin_amt = 50'000'000;
  Salt coin_salt = toH(specie::tx::CoinbaseSalt(1, 0));
  specie::tx::Word cw{};
  Check(specie::tx::Commitment(coin_amt, toW(mine), toW(coin_salt), cw), "coin commitment");
  const Hash C = toH(cw);
  Check(!cli.get_coin(C).live, "coin not live before mint");
  Check(node->ConnectCoinbaseBlock({{coin_amt, toW(mine)}}) && node->Height() == 1,
        "fund: mine coinbase to wallet (height 1)");
  Check(!cli.get_coin(C).live, "coin immature at height 1 (matures at h1+MATURITY, regtest depth-3 = 8)");
  constexpr int REGTEST_MATURITY = 8;
  for (int hh = 2; hh <= 1 + REGTEST_MATURITY; ++hh)
    Check(node->ConnectCoinbaseBlock({{coin_amt, toW(mine)}}) && node->Height() == hh, "mature: mine coinbase");
  Check(cli.get_coin(C).live, "receive: getcoin(C) live over HTTP after maturity");

  OwnerRoot recipient{};
  recipient[0] = 0x99;
  Coin coin;
  coin.slot = cli.get_block(1 + REGTEST_MATURITY).matured_slots.at(0);
  coin.commitment = C;
  coin.amount = coin_amt;
  coin.owner = mine;
  coin.salt = coin_salt;
  ReplaySalt salts_src(salts);
  TxBuilder builder(salts_src);
  const uint64_t send_amt = 400'000;
  Tx tx = builder.build({coin}, BuildRequest{recipient, send_amt, mine, std::nullopt, 0});
  specie::walletd::stamp_signing_domain(tx, Network::Regtest, 0);
  Check(tx.inputs.size() == 1 && tx.outputs.size() == 2, "build: 1-in / 2-out (recipient + change)");

  SignedTx st;
  st.tx = tx;
  st.txid = specie::walletd::node_digest(tx);
  std::vector<uint8_t> sig(specie_xmss_sig_bytes());
  size_t siglen = sig.size();
  specie::tx::Word digw = toW(st.txid);
  Check(specie_xmss_sign(xhandle, reinterpret_cast<const uint8_t*>(digw.data()), sig.data(), &siglen) == 1,
        "sign tx dig (live XMSS, leaf 0)");
  sig.resize(siglen);
  specie_xmss_free(xhandle);
  st.sigs = {sig};

  const std::vector<uint8_t> wire = specie::walletd::node_serialize(st);
  bool bok = false;
  Hash bid{};
  try {
    bid = cli.broadcast(wire);
    bok = true;
  } catch (const std::exception& e) {
    std::printf("  broadcast error: %s\n", e.what());
  }
  Check(bok, "broadcast: sendrawtransaction ACCEPTED the wallet-signed tx (committed sig verified)");
  Check(bid == st.txid, "broadcast: node txid == dig(tx) (the committed sig was made over this exact dig)");

  Check(node->ConnectMempoolBlock(toW(mine)) && node->Height() == 2 + REGTEST_MATURITY,
        "mine: block from pool (h == 2+MATURITY)");
  Check(!cli.get_coin(C).live, "confirm: input coin no longer live (spent)");
  specie::tx::Word oc{};
  Check(specie::tx::Commitment(send_amt, toW(recipient), toW(tx.outputs[0].salt), oc), "recipient output commitment");
  Check(cli.get_coin(toH(oc)).live, "confirm: recipient output live over HTTP");

  specie::rpc::StopNodeRpcServer();
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
