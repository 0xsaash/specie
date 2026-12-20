// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Full wallet lifecycle over HTTP against a live node, with real H=16 XMSS keygen and signing.
// The node's mempool verifies the wallet's signature before accepting, which shows the live
// keygen and sign pipeline produces consensus-valid transactions. Chain access is real JSON-RPC
// through RealChainClient (getcoin, sendrawtransaction); funding uses the node's skip-PoW helper.
// Slow (about 5 s of keygen), so it is labelled acceptance and excluded from the routine gate.
// The fast test real_e2e_test replays the signature this test generates.
// Also acts as the fixture generator: given an output path it writes the deterministic spend
// (owner root, salts, signature) that real_e2e_test replays.

#include <node/node_context.hpp>
#include <rpc/rpc_server_init.hpp>
#include <tx/transaction.hpp>

#include "node_tx.hpp"
#include "real_chain_client.hpp"

#include "specie/wallet/key_manager.h"
#include "specie/wallet/salt_source.h"
#include "specie/wallet/tx_builder.h"
#include "specie/wallet/tx_sign.h"
#include "specie/wallet/testutil/tx_sign_rawleaf.h"

#include <unistd.h>

#include <algorithm>
#include <chrono>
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
static void PutU32LE(std::vector<uint8_t>& b, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    b.push_back((v >> (8 * i)) & 0xff);
}

class RecordingSalt : public SaltSource {
public:
  Salt next() override {
    Salt s{};
    s[0] = static_cast<uint8_t>(0x71 + ctr_++);
    recorded.push_back(s);
    return s;
  }
  uint32_t ctr_ = 0;
  std::vector<Salt> recorded;
};

int main(int argc, char** argv) {
  const char* fixture_out = (argc == 2) ? argv[1] : nullptr;
  const fs::path dir = fs::temp_directory_path() / ("specie-wallet-real-e2e-" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir / "keys");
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

  Bip39Seed seed{};
  seed[0] = 0x42;
  KeyManager km = KeyManager::open((dir / "keys").string(), seed, 0);
  std::printf("== keygen XMSS (2^16-leaf tree fold, ~5 s) ==\n");
  OwnerRoot mine = km.generate(0);
  Check(km.has_root(0), "keygen: wallet root generated");

  const uint64_t coin_amt = 50'000'000;
  Salt coin_salt = toH(specie::tx::CoinbaseSalt(1, 0));
  specie::tx::Word cw{};
  Check(specie::tx::Commitment(coin_amt, toW(mine), toW(coin_salt), cw), "coin commitment");
  const Hash C = toH(cw);
  Check(!cli.get_coin(C).live, "coin not live before mint");
  Check(node->ConnectCoinbaseBlock({{coin_amt, toW(mine)}}) && node->Height() == 1,
        "fund: mine coinbase to wallet (height 1)");
  constexpr int REGTEST_MATURITY = 8;
  Check(!cli.get_coin(C).live, "coin immature at height 1 (matures at h1+MATURITY)");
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
  RecordingSalt salts;
  TxBuilder builder(salts);
  const uint64_t send_amt = 400'000;
  Tx tx = builder.build({coin}, BuildRequest{recipient, send_amt, mine, std::nullopt, 0});
  specie::walletd::stamp_signing_domain(tx, Network::Regtest, 0);
  Check(tx.inputs.size() == 1 && tx.outputs.size() == 2, "build: 1-in / 2-out (recipient + change)");

  std::printf("== sign XMSS-root over dig(tx) ==\n");
  SignedTx st = sign_tx_rawleaf(tx, km, specie::walletd::node_digest);
  Check(st.sigs.size() == 1 && !st.sigs[0].empty(), "sign: one XMSS-root signature");

  if (fixture_out && st.sigs.size() == 1 && !st.sigs[0].empty()) {
    std::vector<uint8_t> buf;
    buf.insert(buf.end(), mine.begin(), mine.end());
    buf.push_back(static_cast<uint8_t>(salts.recorded.size()));
    for (const Salt& s : salts.recorded)
      buf.insert(buf.end(), s.begin(), s.end());
    PutU32LE(buf, static_cast<uint32_t>(st.sigs[0].size()));
    buf.insert(buf.end(), st.sigs[0].begin(), st.sigs[0].end());
    std::ofstream of(fixture_out, std::ios::binary | std::ios::trunc);
    const bool wrote =
        of && (of.write(reinterpret_cast<const char*>(buf.data()), (std::streamsize)buf.size()), of.good());
    Check(wrote, "generator: wrote real_e2e fixture");
    std::printf("  wrote %s (%zu bytes): owner + %zu salt(s) + %zu-byte sig\n",
                fixture_out,
                buf.size(),
                salts.recorded.size(),
                st.sigs[0].size());
  }

  const std::vector<uint8_t> wire = specie::walletd::node_serialize(st);
  bool bok = false;
  Hash bid{};
  try {
    bid = cli.broadcast(wire);
    bok = true;
  } catch (const std::exception& e) {
    std::printf("  broadcast error: %s\n", e.what());
  }
  Check(bok, "broadcast: sendrawtransaction ACCEPTED the wallet-signed tx (sig verified)");
  Check(bid == st.txid, "broadcast: node txid == wallet dig(tx)");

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
