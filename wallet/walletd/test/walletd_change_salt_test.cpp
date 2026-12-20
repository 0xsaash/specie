// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that a wallet's own change outputs get distinct salts, so change commitments never collide.
//
// The change address is stable across sends. If its salt depended only on the change address, two
// sends with equal change amounts would give the same commitment. Consensus accepts duplicates, but
// the coin tracker keeps only the first sighting, so the second change coin would be invisible.
// Change is instead keyed like every other output, by the first input's seed, leaf and output
// index. Through the real send dispatch with coin control the test checks that:
//   1. both sends pay equal change to the same owner;
//   2. the change salts and commitments differ;
//   3. a preview and the matching send yield the same change salt.

#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"
#include "node_tx.hpp"

#include "specie/wallet/abi.h"
#include "specie/wallet/address.h"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/salt_source.h"

#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <univalue.h>

#include <unistd.h>

#include <any>
#include <array>
#include <cstdio>
#include <filesystem>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

namespace sfs = std::filesystem;
using namespace specie::wallet;
using specie::walletd::WalletContext;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}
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
static std::string hx(const std::array<uint8_t, 48>& a) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (auto b : a) {
    s += d[b >> 4];
    s += d[b & 15];
  }
  return s;
}

struct FakeChain : public specie::wallet::test::RegtestChainClient {
  uint64_t count = 200;
  int broadcasts = 0;
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t get_block_count() override { return count; }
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
    h[0] = uint8_t(++broadcasts);
    return h;
  }
  std::vector<WTx> get_mempool() override { return {}; }
};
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

int main() {
  const sfs::path dir = sfs::temp_directory_path() / ("specie_wd_chsalt_" + std::to_string(::getpid()));
  sfs::remove_all(dir);
  sfs::create_directories(dir / "keys");
  std::array<uint8_t, 64> seed{};
  seed.fill(0x54);
  const std::string PASS = "correct horse";
  {
    std::vector<uint8_t> payload{'S'};
    payload.insert(payload.end(), seed.begin(), seed.end());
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
  ctx.pending_dir = (dir / "pending").string();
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
    Check(specie::walletd::declare_wallet_creation(ctx, seed, ce),
          "declare the wallet's creation before its first unlock");
  }
  Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km && ctx.signer,
        "unlock: real KeyManager + BindOnceSigner (keygen)");
  if (!ctx.km) {
    std::printf("FATAL: %s\n", err.c_str());
    return 1;
  }
  const OwnerRoot R0 = ctx.km->active_receive_address();
  const OwnerRoot R1 = ctx.km->generate(1);
  tracker.watch_owner(R0);
  tracker.watch_owner(R1);
  auto plant = [&](const OwnerRoot& R, uint8_t tag) {
    WBlock b;
    b.height = 5;
    WTx t;
    t.outputs = {{50'000'000, R, mksalt(tag), tag}};
    b.txs = {t};
    tracker.process_block(b);
    Hash c{};
    specie_commit(50'000'000, R.data(), mksalt(tag).data(), c.data());
    return c;
  };
  const Hash cA = plant(R0, 1), cB = plant(R1, 2);

  Rpc rpc;
  OwnerRoot dest{};
  dest[0] = 0x99;
  dest[1] = 0x11;
  const std::string to = encode_address(Network::Regtest, dest);
  auto send_coin = [&](const Hash& c, const char* method, std::string& e, const std::string& expected_txid = "") {
    UniValue p(UniValue::VARR);
    p.push_back(to);
    p.push_back(int64_t(1'000'000));
    UniValue arr(UniValue::VARR);
    arr.push_back(hx(c));
    p.push_back(arr);
    if (!expected_txid.empty()) {
      p.push_back(UniValue());
      p.push_back(UniValue());
      p.push_back(expected_txid);
    }
    return rpc.call(ctx, method, std::move(p), e);
  };

  std::printf("\n[4] determinism: buildtx preview == send (review->confirm pin)\n");
  std::string e;
  const UniValue pv = send_coin(cA, "buildtx", e);
  Check(!pv.isNull() && e.empty() && pv.isObject() && pv["txidPreview"].isStr(),
        "buildtx preview of coin A succeeds (txidPreview = the review pin)");
  const std::string pin = pv.isObject() && pv["txidPreview"].isStr() ? pv["txidPreview"].get_str() : "";
  const UniValue r1 = send_coin(cA, "send", e, pin);
  if (!e.empty())
    std::printf("      send #1 error: %s\n", e.c_str());
  Check(
      !r1.isNull() && e.empty() && chain.broadcasts == 1,
      "send #1 with expected_txid = the preview is ACCEPTED (the change salt is still deterministic: review->confirm pin holds)");

  std::printf("\n[1-3] two sends from two fresh addresses at leaf 0 with EQUAL change amounts\n");
  const UniValue r2 = send_coin(cB, "send", e);
  Check(!r2.isNull() && e.empty() && chain.broadcasts == 2, "send #2 (coin B at address 1, leaf 0)");
  std::vector<ReplayBlob> blobs;
  for (const auto& [p, b] : ctx.signer->bindings()) {
    (void)p;
    blobs.push_back(b.replay);
  }
  Check(blobs.size() == 2 && blobs[0].outputs.size() == 2 && blobs[1].outputs.size() == 2,
        "two bindings, each a 2-output tx (recipient + floating change)");
  if (blobs.size() == 2 && blobs[0].outputs.size() == 2 && blobs[1].outputs.size() == 2) {
    const TxOut& ch0 = blobs[0].outputs[1];
    const TxOut& ch1 = blobs[1].outputs[1];
    const TxOut& rc0 = blobs[0].outputs[0];
    const TxOut& rc1 = blobs[1].outputs[0];
    Check(ch0.owner == ch1.owner && ch0.amount == ch1.amount,
          "precondition: both changes go to the SAME change owner with the SAME amount (the collision setting)");
    Check(!(ch0.salt == ch1.salt),
          "the two change SALTS differ (keyed on each tx's first-input seed + leaf, not the stable change seed)");
    Hash k0{}, k1{};
    specie_commit(ch0.amount, ch0.owner.data(), ch0.salt.data(), k0.data());
    specie_commit(ch1.amount, ch1.owner.data(), ch1.salt.data(), k1.data());
    Check(
        !(k0 == k1),
        "... so the two change COMMITMENTS differ (no duplicate C: consensus would accept one, but the tracker would keep only the first)");
    Check(!(rc0.salt == rc1.salt), "the recipient salts differ too (always keyed on the first input)");
    Check(!(ch0.salt == rc0.salt) && !(ch1.salt == rc1.salt),
          "within one tx, change and recipient salts differ (distinct output index)");
  }

  specie::walletd::wallet_lock(ctx);
  sfs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
