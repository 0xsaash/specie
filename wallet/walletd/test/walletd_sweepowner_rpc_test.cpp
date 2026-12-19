// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the `sweepowner` RPC handler through the real dispatch (CRPCTable::execute).
// It is the only signing path with allow_reserve=true, the sanctioned consumer of an address's
// end-of-life sweep leaves. Uses a real KeyManager and BindOnceSigner with a scripted node:
//   1. happy path: a reused address's coins are swept in one tx; freeze (used.dat) and wire persisted
//   2. reserve: with the cursor inside the reserve, where a normal send is refused, the sweep signs
//   3. armed_recovery_risk(req, 1): the risk guard refuses unarmed and passes with param[1] = true
//   4. quarantine: a settling (post-restore cool-down) coin is refused even when armed
//   5. bind before broadcast: if the node rejects the broadcast, inputs are already frozen
//   6. floor underflow: a coin that cannot cover fee + floor + security fee is refused
//   7. OWNER_EXHAUSTED: a tree with no leaf left cannot sweep
// XMSS keygen (about 5 s) runs once in-process.

#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"
#include "node_tx.hpp"

#include "specie/wallet/address.h"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/fee_model.h"
#include "specie/wallet/leaf_cursor.h"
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

struct FakeChain : public specie::wallet::test::RegtestChainClient {
  uint64_t count = 200;
  int broadcasts = 0;
  bool reject_broadcast = false;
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
    if (reject_broadcast)
      throw std::runtime_error("node: tx rejected");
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

int main(int argc, char** argv) {
  const bool write_fixture = argc == 3 && std::string(argv[1]) == "--write-reserve-fixture";
  if (argc != 1 && !write_fixture)
    return 2;
  const sfs::path dir = sfs::temp_directory_path() / ("specie_wd_sweep_rpc_" + std::to_string(::getpid()));
  sfs::remove_all(dir);
  sfs::create_directories(dir / "keys");
  std::array<uint8_t, 64> seed{};
  seed.fill(0x52);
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
  ctx.recovered_path = (dir / "recovered.marker").string();
  ctx.fence_applied_path = (dir / "keys" / "fence.applied").string();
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
  constexpr uint64_t near_reserve = SWEEP_LEAF_BEGIN - 2;
  if (write_fixture) {
    if (g_fail)
      return 1;
    if (!ctx.km->apply_leaf_fence(0, 0, near_reserve) || ctx.km->tree_for(0, 0).cursor() != near_reserve)
      return 1;
    sfs::copy_file(dir / "keys" / "tree0", argv[2], sfs::copy_options::overwrite_existing);
    specie::walletd::wallet_lock(ctx);
    sfs::remove_all(dir);
    return 0;
  }
  specie::walletd::wallet_lock(ctx);
  sfs::copy_file(SPECIE_SWEEP_TREE_FIXTURE, dir / "keys" / "tree0", sfs::copy_options::overwrite_existing);
  Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km && ctx.signer,
        "reopen the wallet before loading its saved near-reserve tree state");
  if (!ctx.km || !ctx.signer) {
    std::printf("FATAL: %s\n", err.c_str());
    return 1;
  }
  bool fixture_loaded = false;
  try {
    auto& tree = ctx.km->tree_for(0, 0);
    fixture_loaded = tree.root() == R && tree.cursor() == near_reserve;
  } catch (const std::exception& e) {
    std::fprintf(stderr, "near-reserve tree state refused: %s\n", e.what());
  }
  Check(fixture_loaded, "the saved tree loads with this wallet's root and starts two leaves before the reserve");
  if (!fixture_loaded) {
    specie::walletd::wallet_lock(ctx);
    sfs::remove_all(dir);
    return 1;
  }
  Check(ctx.km->apply_leaf_fence(0, 0, near_reserve + 1),
        "advance one leaf to place the next sweep just before the reserve");
  const std::string addr = encode_address(Network::Regtest, R);
  tracker.watch_owner(R);
  uint8_t tag = 1;
  auto fund = [&](uint64_t height, uint64_t amount) {
    WBlock b;
    b.height = height;
    WTx t;
    t.coinbase = false;
    t.outputs = {{amount, R, mksalt(tag), tag}};
    ++tag;
    b.txs = {t};
    tracker.process_block(b);
  };
  Rpc rpc;
  auto P = [&](const std::string& a, std::optional<bool> armed) {
    UniValue p(UniValue::VARR);
    p.push_back(a);
    if (armed)
      p.push_back(*armed);
    return p;
  };
  auto cursor = [&] { return ctx.km->tree_for(0, 0).cursor(); };

  std::printf("\n[1] happy path: sweep a reused address's two coins in one tx\n");
  {
    fund(5, 50'000'000);
    fund(5, 30'000'000);
    const uint64_t c0 = cursor();
    std::string e;
    const UniValue r = rpc.call(ctx, "sweepowner", P(addr, std::nullopt), e);
    Check(!r.isNull() && e.empty(), "sweepowner succeeds through the RPC dispatch");
    Check(r.isObject() && r["swept_coins"].getInt<int64_t>() == 2 && r["swept_units"].getInt<int64_t>() == 80'000'000 &&
              r["stranded_coins"].getInt<int64_t>() == 0,
          "both coins swept in ONE tx (swept_coins=2, swept_units=80M, stranded=0)");
    Check(chain.broadcasts == 1, "exactly one broadcast");
    const auto bindings = ctx.signer->bindings();
    Check(!bindings.empty() && bindings.begin()->second.replay.fee_max == fee_for(2, 1) + 32'000,
          "the signed sweep ceiling includes the security fee on both inputs");
    Check(ctx.used_coins.size() == 2 && ctx.pending_spends.size() == 2,
          "both inputs FROZEN (used) and marked pending after the broadcast");
    Check(sfs::exists(dir / "used.dat") && sfs::exists(dir / "pending") && !sfs::is_empty(dir / "pending"),
          "used.dat + the pending wire are durable on disk");
    Check(cursor() > c0 && cursor() >= SWEEP_LEAF_BEGIN, "the sweep consumed a leaf and crossed into the reserve");
    const auto used = ctx.used_coins;
    const auto pending = ctx.pending_spends;
    ctx.used_coins.clear();
    ctx.pending_spends.clear();
    const auto bound = ctx.signer->bindings().size();
    std::string e2;
    (void)rpc.call(ctx, "sweepowner", P(addr, std::nullopt), e2);
    Check(e2.find("NOTHING_TO_SWEEP") != std::string::npos,
          "a second sweep finds nothing (the swept coins are frozen, not re-signable)");
    Check(ctx.signer->bindings().size() == bound && chain.broadcasts == 1,
          "live replay bindings alone protect sweep inputs");
    ctx.used_coins = used;
    ctx.pending_spends = pending;
  }

  std::printf("\n[2] allow_reserve: the sweep signs from the end-of-life band\n");
  {
    fund(6, 40'000'000);
    Check(ctx.signer->next_leaf_for(0, 0) >= SWEEP_LEAF_BEGIN,
          "precondition — the next leaf IS a reserve leaf (a plain send would throw AddressSweepOnly here)");
    std::string e;
    const UniValue r = rpc.call(ctx, "sweepowner", P(addr, std::nullopt), e);
    Check(!r.isNull() && e.empty() && chain.broadcasts == 2,
          "sweepowner signs from the RESERVE (allow_reserve=true is the sanctioned consumer)");
    Check(ctx.km->leaves_remaining_at(0, 0) < LEAF_CAPACITY - SWEEP_LEAF_BEGIN,
          "a reserve leaf was consumed (leaves remaining < R)");
  }

  std::printf("\n[3] withheld-risk arming via param index 1\n");
  {
    fund(7, 40'000'000);
    ctx.recovered_height = 7;
    ctx.restore_fence_applied = true;
    std::string e;
    UniValue r = rpc.call(ctx, "sweepowner", P(addr, std::nullopt), e);
    Check(r.isNull() && e.find("RECOVERY_RISK_NOT_ARMED") != std::string::npos,
          "unarmed -> refused RECOVERY_RISK_NOT_ARMED (withheld-signature race)");
    r = rpc.call(ctx, "sweepowner", P(addr, false), e);
    Check(r.isNull() && e.find("RECOVERY_RISK_NOT_ARMED") != std::string::npos,
          "allow_recovery_risk=false -> still refused");
    r = rpc.call(ctx, "sweepowner", P(addr, true), e);
    Check(!r.isNull() && e.empty() && chain.broadcasts == 3,
          "allow_recovery_risk=true (param index 1) ARMS it -> swept");
  }

  std::printf("\n[4] quarantine: a settling coin is refused even when armed\n");
  {
    fund(8, 40'000'000);
    ctx.recovered_height = 190;
    std::string e;
    const UniValue r = rpc.call(ctx, "sweepowner", P(addr, true), e);
    Check(r.isNull() && e.find("COIN_SETTLING") != std::string::npos && chain.broadcasts == 3,
          "armed or not, a coin under the post-restore cool-down is refused (COIN_SETTLING)");
    ctx.recovered_height = -1;
    ctx.restore_fence_applied = false;
    const UniValue r2 = rpc.call(ctx, "sweepowner", P(addr, std::nullopt), e);
    Check(!r2.isNull() && e.empty() && chain.broadcasts == 4,
          "control — the same coin sweeps once the wallet is not under restore");
  }

  std::printf("\n[5] broadcast rejected: freeze + wire already durable (never re-signable)\n");
  {
    fund(9, 40'000'000);
    const auto used_before = ctx.used_coins;
    size_t wires_before = 0;
    for (auto& _ : sfs::directory_iterator(dir / "pending"))
      ++wires_before;
    chain.reject_broadcast = true;
    std::string e;
    const UniValue r = rpc.call(ctx, "sweepowner", P(addr, std::nullopt), e);
    chain.reject_broadcast = false;
    Check(r.isNull() && e.find("sweep broadcast rejected") != std::string::npos, "the node's rejection is surfaced");
    size_t wires_after = 0;
    for (auto& _ : sfs::directory_iterator(dir / "pending"))
      ++wires_after;
    Check(ctx.used_coins.size() == used_before.size() + 1,
          "the input was frozen (record_used) BEFORE the broadcast attempt");
    for (const auto& commitment : ctx.used_coins)
      if (!used_before.count(commitment))
        Check(!ctx.pending_spends.count(commitment), "a rejected input is frozen without being marked pending");
    Check(wires_after == wires_before + 1,
          "the signed wire was persisted BEFORE the broadcast attempt (replayable, never re-signed)");
    std::string e2;
    (void)rpc.call(ctx, "sweepowner", P(addr, std::nullopt), e2);
    Check(e2.find("NOTHING_TO_SWEEP") != std::string::npos,
          "the coin stays frozen after the failed broadcast (rebroadcast is the only exit)");
  }

  {
    fund(9, 40'000'000);
    ctx.serialize_signed = {};
    const auto used_before = ctx.used_coins;
    std::string e;
    const auto r = rpc.call(ctx, "sweepowner", P(addr, std::nullopt), e);
    Check(r.isObject() && e.empty() && chain.broadcasts == 4 && ctx.used_coins.size() == used_before.size() + 1,
          "with no serializer the sweep still signs and freezes its input without broadcasting");
    if (r.isObject())
      Check(!sfs::exists(dir / "pending" / (r["txid"].get_str() + ".wire")), "there is no wire to replay from disk");
    for (const auto& commitment : ctx.used_coins)
      if (!used_before.count(commitment))
        Check(!ctx.pending_spends.count(commitment), "an unbroadcast input is not pending");
    ctx.serialize_signed = specie::walletd::node_serialize;
  }

  std::printf("\n[6] FLOOR underflow check\n");
  {
    fund(10, 20'000);
    std::string e;
    const UniValue r = rpc.call(ctx, "sweepowner", P(addr, std::nullopt), e);
    Check(
        r.isNull() && e.find("does not clear fee + FLOOR") != std::string::npos && chain.broadcasts == 4,
        "a sweep whose output would sit below FLOOR is refused before signing (would be dead at inclusion -> frozen)");
  }

  std::printf("\n[7] automatic and operator sweeps respect the disaster band\n");
  {
    auto credit_twins = [&](uint64_t height) {
      WBlock block;
      block.height = height;
      WTx tx;
      const WOutput output{40'000'000, R, mksalt(tag++)};
      tx.outputs = {output, output};
      tx.outputs[0].slot = 2 * height;
      tx.outputs[1].slot = 2 * height + 1;
      block.txs = {tx};
      tracker.process_block(block);
    };
    credit_twins(11);
    Check(specie::walletd::wallet_sync_tick(ctx, 0) && chain.broadcasts == 5,
          "the automatic sweep can spend twins in the end-of-life band");
    credit_twins(12);
    ctx.signer->set_floor_provider([](uint32_t branch, uint32_t index, bool) {
      return branch == 0 && index == 0 ? DISASTER_LEAF_BEGIN : uint64_t(0);
    });
    const auto before = ctx.signer->size();
    Check(specie::walletd::wallet_sync_tick(ctx, 0) && ctx.signer->size() == before && chain.broadcasts == 5,
          "the same automatic sweep cannot allocate the first disaster leaf");
    std::string reserved;
    (void)rpc.call(ctx, "sweepowner", P(addr, std::nullopt), reserved);
    Check(reserved.find("RECOVERY_LEAF_RESERVED") != std::string::npos && ctx.signer->size() == before &&
              chain.broadcasts == 5,
          "operator sweep refuses the first disaster leaf before binding or broadcast");
    (void)ctx.km->apply_leaf_fence(0, 0, LEAF_CAPACITY);
    Check(ctx.km->leaves_remaining_at(0, 0) == 0, "precondition — no leaf remains");
    std::string e;
    const UniValue r = rpc.call(ctx, "sweepowner", P(addr, std::nullopt), e);
    Check(r.isNull() && e.find("OWNER_EXHAUSTED") != std::string::npos && chain.broadcasts == 5,
          "an exhausted address is refused OWNER_EXHAUSTED (coins stranded, never an unsafe sign)");
  }

  specie::walletd::wallet_lock(ctx);
  sfs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
