// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test: end-to-end proof of the restore fence against a real node (wr:restore).
// It covers the seam that mock-backed unit tests cannot: the node's getblock carries each input's
// on-chain leaf_index, the wallet's RealChainClient parses it, and a seed-only restore therefore
// fences the address cursor above leaves already spent. Without this, a stale-backup restore would
// resume at leaf 0 and re-sign a consumed one-time key, forfeiting the address.
// Flow: an original KeyManager funds and spends its address-0 coin using leaf 0; a fresh KeyManager
// with the same seed and an empty datadir restores over the live chain and its address-0 cursor
// must land at 1 or higher. If leaf_index stops being served or parsed, the test fails loudly.
// Key generation makes it a slow-tier test.

#include <node/node_context.hpp>
#include <rpc/rpc_server_init.hpp>
#include <tx/transaction.hpp>

#include "node_tx.hpp"
#include "real_chain_client.hpp"

#include "specie/wallet/key_manager.h"
#include "specie/wallet/recovery_scan.h"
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

class CanonicalSalt : public SaltSource {
public:
  Salt next() override {
    Salt s{};
    const uint32_t v = ++ctr_;
    for (int b = 0; b < 48; ++b)
      s[b] = (b % 4 == 3) ? 0 : uint8_t((v * 7 + b * 3 + 1) % 251);
    return s;
  }
  uint32_t ctr_ = 0;
};

int main() {
  const fs::path base = fs::temp_directory_path() / ("specie-restore-fence-e2e-" + std::to_string(::getpid()));
  fs::remove_all(base);
  fs::create_directories(base / "orig");
  fs::create_directories(base / "restore");
  fs::create_directories(base / "node");

  Bip39Seed bip{};
  for (int i = 0; i < 64; ++i)
    bip[i] = uint8_t(i * 7 + 1);

  KeyManager km_orig = KeyManager::open((base / "orig").string(), bip, 0);
  const OwnerRoot owner = km_orig.tree_for(0, 0).root();
  Check(owner != OwnerRoot{}, "orig wallet: address-0 XMSS root (live keygen)");

  const int port = 20000 + static_cast<int>(::getpid() % 20000);
  auto node = specie::node::NodeContext::Create("regtest", base / "node");
  Check(node->Startup(), "node Startup (regtest)");
  specie::rpc::RpcServerOptions opts;
  opts.datadir = (base / "node").string();
  opts.chaintype = "regtest";
  opts.port = port;
  const bool rpc_up = specie::rpc::StartNodeRpcServer(*node, opts);
  Check(rpc_up, "node HTTP RPC server listening");
  if (!rpc_up) {
    std::printf("FATAL: RPC bind 127.0.0.1:%d failed (busy?) — clean fail\n", port);
    return 1;
  }
  const std::string cookie_nested = (base / "node" / "regtest" / ".cookie").string();
  const std::string cookie_flat = (base / "node" / ".cookie").string();
  auto ready = [](const std::string& p) {
    std::ifstream f(p);
    return f.good() && f.peek() != EOF;
  };
  std::string cookie = cookie_nested;
  for (int i = 0; i < 40; ++i) {
    if (ready(cookie_nested)) {
      cookie = cookie_nested;
      break;
    }
    if (ready(cookie_flat)) {
      cookie = cookie_flat;
      break;
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(50));
  }
  RealChainClient cli("127.0.0.1", port, cookie);

  constexpr int REGTEST_MATURITY = 8;
  const uint64_t coin_amt = 50'000'000;
  const Salt coin_salt = toH(specie::tx::CoinbaseSalt(1, 0));
  specie::tx::Word cw{};
  Check(specie::tx::Commitment(coin_amt, toW(owner), toW(coin_salt), cw), "coin commitment");
  const Hash C = toH(cw);
  Check(node->ConnectCoinbaseBlock({{coin_amt, toW(owner)}}) && node->Height() == 1,
        "fund: coinbase to address 0 (h1)");
  for (int hh = 2; hh <= 1 + REGTEST_MATURITY; ++hh)
    Check(node->ConnectCoinbaseBlock({{coin_amt, toW(owner)}}) && node->Height() == hh, "mature: mine coinbase");
  Check(cli.get_coin(C).live, "receive: getcoin(C) live after maturity");

  OwnerRoot recipient{};
  recipient[0] = 0x99;
  Coin coin;
  coin.slot = cli.get_block(1 + REGTEST_MATURITY).matured_slots.at(0);
  coin.commitment = C;
  coin.amount = coin_amt;
  coin.owner = owner;
  coin.salt = coin_salt;
  CanonicalSalt salts;
  TxBuilder builder(salts);
  const uint64_t send_amt = 400'000;
  Tx tx = builder.build({coin}, BuildRequest{recipient, send_amt, owner, std::nullopt, 0});
  specie::walletd::stamp_signing_domain(tx, Network::Regtest, 0);
  Check(tx.inputs.size() == 1 && tx.outputs.size() == 2, "build: 1-in / 2-out (recipient + self-change)");

  SignedTx st;
  st.tx = tx;
  st.txid = specie::walletd::node_digest(tx);
  std::vector<uint8_t> sig = km_orig.tree_for(0, 0).sign_at(0, st.txid, [](const std::vector<uint8_t>&) {});
  Check(!sig.empty(), "sign: leaf 0 of address-0 tree (live XMSS)");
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
  Check(bok, "broadcast: sendrawtransaction ACCEPTED the KeyManager-signed tx");
  Check(bid == st.txid, "broadcast: node txid == dig(tx)");

  Check(node->ConnectMempoolBlock(toW(owner)) && node->Height() == 2 + REGTEST_MATURITY, "mine: block from pool");
  Check(!cli.get_coin(C).live, "confirm: input coin spent");

  KeyManager km_restore = KeyManager::open((base / "restore").string(), bip, 0);
  ScanRecoveryView view(cli);
  const auto hi = view.highest_leaf_used(owner);
  if (hi.has_value()) {
    Check(*hi == 0, "fence: real getblock leaf_index -> highest_leaf_used(owner) == 0 (the signed leaf)");
    const RecoveryResult r = km_restore.recover_against(view, REGTEST_MATURITY, 1);
    const auto f = r.leaf_fence.find({0, 0, 0});
    Check(f != r.leaf_fence.end() && f->second == 1, "fence: recover() per-address leaf_fence == leaf+1 == 1");
    km_restore.adopt_recovered(r);
    Check(km_restore.tree_for(0, 0).cursor() >= 1,
          "fence: restored address-0 cursor advanced >= 1 (a stale restore would resume at leaf 0 and re-sign it)");
  } else {
    Check(false,
          "fence: node getblock did not emit vin[].leaf_index -> highest_leaf_used(owner) is nullopt "
          "(REGRESSION: the node stopped serving the field, or RealChainClient stopped parsing it)");
  }

  specie::rpc::StopNodeRpcServer();
  fs::remove_all(base);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
