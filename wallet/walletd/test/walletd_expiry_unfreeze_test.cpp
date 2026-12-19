// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test: inputs of a broadcast tx that expires unincluded are released for re-spending.
// A tx that is never included is consensus-dead at its expiry_height. release_expired_freezes, run at
// every sync with the scanned tip, frees an input once every binding spending it is
// EXPIRY_RELEASE_MARGIN_BLOCKS below the synced tip and the wallet scan still shows it unspent.
// The dead wire is pruned and a re-spend signs under a fresh leaf (bind-once). Driven through the
// real RPC dispatch over a real KeyManager and signer. Cases:
//   1. a send freezes its input; 2. one block short of the margin it stays frozen;
//   3. at the margin it is released and re-sent under a new leaf;
//   4. a coin whose spend confirmed is never released;
//   5. a frozen commitment with no binding stays frozen (fail closed);
//   6. the node's "tx-expired" rebroadcast verdict classifies as Expired.

#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"
#include "node_tx.hpp"

#include "specie/wallet/abi.h"
#include "specie/wallet/address.h"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/consts.h"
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
using specie::walletd::EXPIRY_RELEASE_MARGIN_BLOCKS;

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

static size_t wires_in(const sfs::path& d) {
  size_t n = 0;
  std::error_code ec;
  for (auto& e : sfs::directory_iterator(d, ec)) {
    (void)e;
    ++n;
  }
  return n;
}

int main() {
  const sfs::path dir = sfs::temp_directory_path() / ("specie_wd_expiry_" + std::to_string(::getpid()));
  sfs::remove_all(dir);
  sfs::create_directories(dir / "keys");
  std::array<uint8_t, 64> seed{};
  seed.fill(0x53);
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
  const OwnerRoot R = ctx.km->active_receive_address();
  tracker.watch_owner(R);
  WBlock b5;
  b5.height = 5;
  {
    WTx t;
    t.outputs = {{50'000'000, R, mksalt(1), 0}};
    b5.txs = {t};
  }
  tracker.process_block(b5);
  Hash coin{};
  specie_commit(50'000'000, R.data(), mksalt(1).data(), coin.data());

  Rpc rpc;
  OwnerRoot dest{};
  dest[0] = 0x99;
  dest[1] = 0x11;
  const std::string to = encode_address(Network::Regtest, dest);
  auto send = [&](std::string& e) {
    UniValue p(UniValue::VARR);
    p.push_back(to);
    p.push_back(int64_t(1'000'000));
    return rpc.call(ctx, "send", std::move(p), e);
  };
  auto sync = [&] {
    std::string e;
    (void)rpc.call(ctx, "getbalance", UniValue(UniValue::VARR), e);
    return e;
  };
  auto send_coin_control = [&](std::string& e, bool duplicate = false, const char* method = "send") {
    UniValue p(UniValue::VARR);
    p.push_back(to);
    p.push_back(int64_t(1'000'000));
    UniValue arr(UniValue::VARR);
    std::string hx;
    static const char* d = "0123456789abcdef";
    for (auto b : coin) {
      hx += d[b >> 4];
      hx += d[b & 15];
    }
    arr.push_back(hx);
    if (duplicate)
      arr.push_back(hx);
    p.push_back(arr);
    return rpc.call(ctx, method, std::move(p), e);
  };

  {
    const uint64_t original_count = chain.count;
    chain.count = b5.height + CONFIRM_DEPTH_D;
    std::string e;
    send_coin_control(e);
    Check(e.find("COIN_NOT_SPENDABLE") != std::string::npos, "explicit selection observes the confirmation depth");
    ++chain.count;
    const auto at_depth = send_coin_control(e, false, "buildtx");
    Check(e.empty() && at_depth.isObject(), "a selected coin becomes available at the confirmation boundary");
    send_coin_control(e, true);
    Check(e.find("DUPLICATE_COIN") != std::string::npos, "the same coin cannot be selected twice");
    Check(chain.broadcasts == 0 && ctx.signer->bindings().empty(), "rejected selections leave the wallet unbound");
    chain.count = original_count;
  }

  std::printf("\n[1] a send freezes its input\n");
  const uint64_t tip0 = chain.count - 1;
  const uint64_t expiry = tip0 + EXPIRY_DELTA_BLOCKS;
  {
    std::string e;
    const UniValue r = send(e);
    Check(!r.isNull() && e.empty() && chain.broadcasts == 1, "send #1 broadcast");
    Check(ctx.used_coins.count(coin) == 1 && ctx.pending_spends.count(coin) == 1,
          "the input is FROZEN (used + pending)");
    Check(wires_in(dir / "pending") == 1 && ctx.signer->bindings().size() == 1,
          "the wire is persisted and one binding exists");
    Check(ctx.signer->bindings().begin()->second.replay.expiry_height == expiry,
          "the binding carries the tx's expiry_height (tip + 2016)");
  }

  std::printf("\n[2] expiry + margin - 1: still frozen\n");
  {
    chain.count = expiry + EXPIRY_RELEASE_MARGIN_BLOCKS;
    Check(sync().empty(), "sync to expiry + margin - 1");
    Check(ctx.used_coins.count(coin) == 1 && ctx.pending_spends.count(coin) == 1 && wires_in(dir / "pending") == 1,
          "one block short of the margin the input stays frozen and the wire stays");
    std::string e;
    (void)send(e);
    Check(!e.empty() && chain.broadcasts == 1,
          "auto-select still finds nothing spendable (the frozen coin is excluded)");
    (void)send_coin_control(e);
    Check(e.find("COIN_ALREADY_COMMITTED") != std::string::npos && chain.broadcasts == 1,
          "coin control still refuses the bound coin (COIN_ALREADY_COMMITTED)");
  }

  std::printf("\n[3] expiry + margin: released -> re-spend under a fresh leaf\n");
  {
    chain.count = expiry + EXPIRY_RELEASE_MARGIN_BLOCKS + 1;
    // A later equal-commitment output was consumed independently at its own slot.
    WBlock twins;
    twins.height = chain.count - 1;
    WTx receipt = b5.txs.front();
    receipt.txid[0] = 9;
    receipt.outputs.front().slot = 42;
    WTx consume;
    consume.txid[0] = 10;
    consume.inputs = {{coin, R, 3, 42}};
    twins.txs = {receipt, consume};
    tracker.process_block(twins);
    Check(tracker.duplicate_sightings(coin) == 1 && tracker.live_count(coin) == 1,
          "one live slot remains beside its later spent twin at the release height");
    Check(sync().empty(), "sync to expiry + margin");
    specie::walletd::autosave_vault(ctx);
    Check(ctx.used_coins.count(coin) == 0 && ctx.pending_spends.count(coin) == 0,
          "the input is RELEASED (used + pending cleared) at the margin");
    Check(wires_in(dir / "pending") == 0, "the dead wire is pruned");
    const auto first_path = ctx.signer->bindings().begin()->first;
    std::string e;
    const UniValue r = send(e);
    if (!e.empty())
      std::printf("      send #2 error: %s\n", e.c_str());
    Check(!r.isNull() && e.empty() && chain.broadcasts == 2,
          "the SAME coin is re-sent (auto-select) after the release");
    Check(ctx.signer->bindings().size() == 2,
          "a second binding exists — the first (expired) one is kept, never overwritten");
    bool fresh_leaf = false;
    for (const auto& [p, b] : ctx.signer->bindings())
      if (!(p == first_path))
        fresh_leaf = true;
    Check(fresh_leaf, "the re-spend signed under a DIFFERENT leaf path (bind-once: no one-time key reused)");
    Check(ctx.used_coins.count(coin) == 1 && wires_in(dir / "pending") == 1,
          "... and is frozen again by its new spend");
  }

  std::printf("\n[4] a confirmed spend is not released (spent on chain)\n");
  {
    const uint64_t tip_now = chain.count - 1;
    WBlock bs;
    bs.height = tip_now;
    {
      WTx t;
      WInput in;
      in.commitment = coin;
      in.owner = R;
      in.leaf_index = 1;
      t.inputs = {in};
      bs.txs = {t};
    }
    tracker.process_block(bs);
    const uint64_t expiry2 = tip_now + EXPIRY_DELTA_BLOCKS;
    chain.count = expiry2 + EXPIRY_RELEASE_MARGIN_BLOCKS + 1;
    Check(sync().empty(), "sync far past the second expiry");
    specie::walletd::autosave_vault(ctx);
    const bool spent = tracker.live_count(coin) == 0;
    std::printf("      [4] spent=%d used=%zu\n", int(spent), ctx.used_coins.count(coin));
    Check(spent && ctx.used_coins.count(coin) == 1,
          "a coin whose spend confirmed stays spent + frozen (nothing to release; no resurrection)");
  }

  std::printf("\n[5] no binding -> stays frozen (fail closed)\n");
  {
    Hash orphan{};
    orphan.fill(0x77);
    ctx.used_coins.insert(orphan);
    Check(specie::walletd::release_expired_freezes(ctx, chain.count + 1'000'000) == 0 &&
              ctx.used_coins.count(orphan) == 1,
          "a frozen commitment with no binding is never released, whatever the tip");
  }

  std::printf("\n[6] classify_replay\n");
  {
    using specie::walletd::ReplayOutcome;
    using specie::walletd::classify_replay;
    Check(classify_replay(true, "RealChainClient: RPC error in sendrawtransaction: tx-expired") ==
              ReplayOutcome::Expired,
          "'tx-expired' -> Expired (the wire is KEPT until the scanned-tip margin prunes it)");
    Check(classify_replay(true, "min-fee-not-met") == ReplayOutcome::StillPending,
          "control — a fee reject is still StillPending (baseFee-dependent, keep retrying)");
  }

  specie::walletd::wallet_lock(ctx);
  sfs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
