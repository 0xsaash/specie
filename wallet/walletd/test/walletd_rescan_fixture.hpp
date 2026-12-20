// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#ifndef SPECIE_WALLETD_TEST_RESCAN_FIXTURE_HPP
#define SPECIE_WALLETD_TEST_RESCAN_FIXTURE_HPP

#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"

#include "specie/wallet/abi.h"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/coin_tracker.h"

#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <univalue.h>

#include <unistd.h>

#include <any>
#include <array>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

namespace sfs = std::filesystem;
using namespace specie::wallet;
using specie::walletd::WalletContext;

static const std::string PASS = "correct horse";

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

struct ScriptedChain : public specie::wallet::test::RegtestChainClient {
  std::vector<WBlock> blocks;
  bool synced = true;
  bool network_known = true;
  NodeStatus node_status() override { return network_known ? RegtestChainClient::node_status() : NodeStatus{}; }
  bool mempool_available = true;
  bool replace_tip_after_discovery = false;
  bool mismatched_parent = false;
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return synced; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t get_block_count() override { return blocks.size(); }
  Hash get_best_block_hash() override { return blocks.empty() ? Hash{} : blocks.back().hash; }
  WBlock get_block(uint64_t h) override {
    if (h >= blocks.size())
      throw std::runtime_error("no such block");
    auto block = blocks[h];
    if (h > 0)
      block.prev_hash = blocks[h - 1].hash;
    if (mismatched_parent && h == 1)
      block.prev_hash[0] ^= 1;
    return block;
  }
  CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
  Hash broadcast(const std::vector<uint8_t>&) override { return Hash{}; }
  std::vector<WTx> get_mempool() override {
    if (!mempool_available)
      throw std::runtime_error("node cannot return a listed transaction");
    if (replace_tip_after_discovery) {
      blocks.back().hash[0] ^= 1;
      replace_tip_after_discovery = false;
    }
    return {};
  }
};

static Hash fill(uint8_t b) {
  Hash h{};
  for (size_t i = 0; i < h.size(); i += 4)
    h[i] = b;
  return h;
}

struct Rpc {
  CRPCTable table;
  Rpc() {
    specie::walletd::RegisterWalletRpc(table);
    SetRPCWarmupFinished();
  }
  UniValue call(WalletContext& ctx, const char* method, UniValue params, std::string& err) {
    JSONRPCRequest req;
    req.strMethod = method;
    req.params = std::move(params);
    req.context = std::any(static_cast<WalletContext*>(&ctx));
    err.clear();
    try {
      return table.execute(req);
    } catch (const UniValue& e) {
      err = e["message"].isStr() ? e["message"].get_str() : e.write();
    } catch (const std::exception& e) {
      err = std::string("std::exception: ") + e.what();
    }
    return UniValue();
  }
};

static UniValue params(std::optional<bool> restore) {
  UniValue p(UniValue::VARR);
  if (restore)
    p.push_back(*restore);
  return p;
}

static void init_wallet(const sfs::path& d, ScriptedChain& ch, CoinTracker& tr, WalletContext& w) {
  std::array<uint8_t, 64> seed{};
  seed.fill(0x51);
  sfs::remove_all(d);
  sfs::create_directories(d / "keys");
  std::vector<uint8_t> payload{'S'};
  payload.insert(payload.end(), seed.begin(), seed.end());
  at_rest_write((d / "seed.enc").string(), PASS, payload);
  w.net = Network::Regtest;
  w.seed_path = (d / "seed.enc").string();
  w.keys_dir = (d / "keys").string();
  w.binding_path = (d / "bindings.dat").string();
  w.used_path = (d / "used.dat").string();
  w.highwater_path = (d / "keys" / "highwater").string();
  w.vault_path = (d / "vault.bin").string();
  w.vault_location_path = (d / "vault.location").string();
  w.vault_synced_path = (d / "vault.synced").string();
  w.recovered_path = (d / "recovered.marker").string();
  w.fence_applied_path = (d / "keys" / "fence.applied").string();
  w.account = 0;
  w.chain = &ch;
  w.tracker = &tr;
}

#endif
