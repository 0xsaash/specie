// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test of the vault freshness checkpoint (vault.fresh) in the wallet daemon.
// A wallet whose device alone holds the whole leaf tree keeps its own durable freshness checkpoint on
// every autosave, so a quiet period followed by a restart cannot strand it behind the Tier-1 (peer
// replica) import height. A wallet with a peer enrolled writes nothing: only a peer import advances
// its durable clock. A vault-less (Tier-2) restored wallet stays strict inside its cool-down.
// The test drives the real send handler (which autosaves) and restarts through the real lock and
// unlock (self-enrolment, autoload of the own replica, marker loaders, in production order).
#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"
#include "node_tx.hpp"
#include "specie/wallet/abi.h"
#include "specie/wallet/address.h"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/vault.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/consts.h"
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
#include <fstream>
#include <string>
#include <vector>
namespace sfs = std::filesystem;
using namespace specie::wallet;
using specie::walletd::WalletContext;
static int g_fail = 0;
static void Check(bool c, const std::string& w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w.c_str());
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
static Msg mkdig(uint8_t b) {
  Msg m{};
  m[0] = b;
  m[1] = 0x22;
  return m;
}
static ReplayBlob mkreplay(uint64_t fee) {
  ReplayBlob r;
  r.version = 1;
  r.network_id = 3;
  r.fork_id = 0;
  r.fee_max = fee;
  r.expiry_height = 5000;
  Hash c{};
  c[0] = 0xC1;
  r.inputs.push_back(c);
  TxOut a;
  a.amount = 900;
  a.owner[0] = 0xA1;
  a.salt[0] = 0xB1;
  TxOut z;
  z.owner[0] = 0xD1;
  z.salt[0] = 0xE1;
  r.outputs = {a, z};
  return r;
}
struct FakeChain : public specie::wallet::test::RegtestChainClient {
  std::string network = "regtest";
  NodeStatus node_status() override {
    auto status = RegtestChainClient::node_status();
    status.chain = network;
    return status;
  }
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
  const uint64_t W = FRESHNESS_WINDOW_W;
  const sfs::path dir = sfs::temp_directory_path() / ("specie_wd_fresh_" + std::to_string(::getpid()));
  sfs::remove_all(dir);
  sfs::create_directories(dir / "keys");
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5F);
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
  ctx.vault_fresh_path = (dir / "vault.fresh").string();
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
  Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km && ctx.signer, "unlock (keygen)");
  if (!ctx.km) {
    std::printf("FATAL: %s\n", err.c_str());
    return 1;
  }
  const OwnerRoot R = ctx.km->active_receive_address();
  tracker.watch_owner(R);
  WBlock b5;
  b5.height = 5;
  {
    for (uint8_t i = 1; i <= 10; ++i) {
      WTx t;
      t.outputs = {{50'000'000, R, mksalt(i), uint32_t(i)}};
      b5.txs.push_back(t);
    }
  }
  tracker.process_block(b5);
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
  auto restart_load = [&] {
    specie::walletd::wallet_lock(ctx);
    ctx.vault_sync_height = -1;
    ctx.vault_synced = false;
    specie::walletd::load_vault_synced(ctx);
    std::string ue;
    Check(specie::walletd::wallet_unlock(ctx, PASS, ue),
          "restart: real boot loader + real unlock" + (ue.empty() ? std::string() : " — " + ue));
  };
  const sfs::path FRESH = dir / "vault.fresh";

  std::printf("\n[0] topology predicate\n");
  {
    Check(specie::walletd::single_device_topology(ctx, chain.count - 1),
          "self-enrolled whole tree on both branches -> single device");
    const auto saved_ranges = ctx.ranges;
    ctx.ranges = {RangeRecord{ctx.device_id, 0, {0, 32768}},
                  RangeRecord{ctx.device_id, 1, {0, 32768}},
                  RangeRecord{"phoneB", 0, {32768, LEAF_CAPACITY}},
                  RangeRecord{"phoneB", 1, {32768, LEAF_CAPACITY}}};
    Check(!specie::walletd::single_device_topology(ctx, chain.count - 1),
          "a peer range on any branch -> NOT single device");
    ctx.ranges = saved_ranges;
    const int64_t saved_rh = ctx.recovered_height;
    const bool saved_vs = ctx.vault_synced;
    ctx.recovered_height = int64_t(chain.count - 1);
    ctx.vault_synced = false;
    Check(!specie::walletd::single_device_topology(ctx, chain.count - 1),
          "Tier-2 restored inside its cool-down -> NOT single device (claim, not fact)");
    Check(specie::walletd::single_device_topology(ctx, chain.count - 1 + RECOVERY_SETTLE_BLOCKS),
          "... and single device again once the cool-down clears");
    ctx.recovered_height = saved_rh;
    ctx.vault_synced = saved_vs;
  }

  {
    std::vector<uint8_t> own;
    Check(specie::wallet::read_file(ctx.vault_path, own), "read the sole device's first replica");
    const auto result = specie::walletd::import_vault(ctx, own);
    const auto height = int64_t(chain.count - 1);
    Check(!result.tier1_armed && !ctx.vault_synced && ctx.vault_sync_height == height,
          "self-import checkpoints the sole device's durable local write without granting Tier-1");
    restart_load();
    Check(!ctx.vault_synced && ctx.vault_sync_height == height,
          "the sole-device checkpoint survives unlock independently of recovery authorization");
  }

  std::printf("\n[1] single device: a Tier-1 import at h0, then a payment at h1 -> the durable clock is h1, not h0\n");
  const uint64_t h0 = chain.count - 1;
  specie::walletd::persist_vault_synced(ctx);
  ctx.vault_synced = true;
  chain.count = h0 + 11;
  const uint64_t h1 = chain.count - 1;
  {
    std::string e;
    const UniValue r = send(e);
    Check(!r.isNull() && e.empty() && chain.broadcasts == 1, "send #1 at h1 (autosave runs)");
  }
  Check(sfs::exists(FRESH), "autosave wrote vault.fresh for the single-device wallet");
  restart_load();
  Check(ctx.vault_sync_height == int64_t(h1),
        "after restart the clock is h1 (max of Tier-1 import h0 and own checkpoint h1), got " +
            std::to_string(ctx.vault_sync_height));
  chain.count = h1 + W + 1;
  {
    std::string e;
    const UniValue r = send(e);
    Check(!r.isNull() && e.empty() && chain.broadcasts == 2,
          "tip = h1 + W: a new payment is ALLOWED (was refused when the clock reloaded h0)");
  }
  const uint64_t h2 = chain.count - 1;
  restart_load();
  Check(ctx.vault_sync_height == int64_t(h2), "the payment at h2 moved the durable clock to h2");
  chain.count = h2 + W + 2;
  {
    std::string e;
    const UniValue r = send(e);
    if (!e.empty())
      std::printf("      send error: %s\n", e.c_str());
    Check(!r.isNull() && e.empty() && chain.broadcasts == 3,
          "tip = h2 + W + 1, device alone: NOT refused — nothing to bound; the payment itself is the sync");
  }
  restart_load();
  Check(ctx.vault_sync_height == int64_t(h2 + W + 1), "... and that payment checkpointed the clock durably");

  std::printf(
      "\n[2] multi-device: a peer is enrolled -> autosave writes NO durable checkpoint; only a peer import does\n");
  sfs::remove(FRESH);
  {
    UniValue p(UniValue::VARR);
    p.push_back("phoneB");
    p.push_back(int64_t(32768));
    std::string e;
    const UniValue r = rpc.call(ctx, "enroldevice", std::move(p), e);
    Check(e.empty() && r.isObject(), "enroldevice phoneB (production path)" + (e.empty() ? std::string() : " — " + e));
  }
  const uint64_t h3 = chain.count - 1;
  specie::walletd::persist_vault_synced(ctx);
  restart_load();
  Check(ctx.vault_sync_height == int64_t(h3), "peer import at h3 -> clock h3");
  {
    std::string e;
    const UniValue r = send(e);
    if (!e.empty())
      std::printf("      send #3 error: %s\n", e.c_str());
    Check(!r.isNull() && e.empty() && chain.broadcasts == 4, "send #3 with a peer enrolled");
  }
  Check(!sfs::exists(FRESH), "vault.fresh NOT written: a partitioned device must not keep itself fresh");
  restart_load();
  Check(ctx.vault_sync_height == int64_t(h3),
        "after restart the clock is still the peer-import height h3 (own writes do not count with a peer)");
  chain.count = h3 + W + 1;
  {
    std::string e;
    const UniValue r = send(e);
    if (!e.empty())
      std::printf("      send at h3+W error: %s\n", e.c_str());
    Check(!r.isNull() && e.empty() && chain.broadcasts == 5, "tip = h3 + W with a peer enrolled: still allowed");
  }
  Check(ctx.vault_sync_height == int64_t(h3),
        "... and that payment did NOT move the in-memory clock (was: refreshed to tip -> paid past W forever)");
  chain.count = h3 + W + 2;
  {
    std::string e;
    (void)send(e);
    Check(!e.empty() && e.find("fresh") != std::string::npos && chain.broadcasts == 5,
          "tip = h3 + W + 1 in the SAME session: refused (the gate does its job)");
  }
  specie::walletd::persist_vault_synced(ctx);
  restart_load();
  const uint64_t h4 = chain.count - 1;
  {
    std::string e;
    const UniValue r = send(e);
    if (!e.empty())
      std::printf("      send #4 error: %s\n", e.c_str());
    Check(!r.isNull() && e.empty() && chain.broadcasts == 6, "after a peer import the device may sign again");
  }

  std::printf("\n[2c] replaying a replica that brings nothing is not evidence\n");
  {
    std::vector<uint8_t> own;
    Check(specie::wallet::read_file(ctx.vault_path, own) && !own.empty(), "the on-disk replica exists");
    chain.count = h4 + 11;
    const auto r1 = specie::walletd::import_vault(ctx, own);
    Check(r1.added == 0, "re-importing our own replica adopts nothing");
    Check(ctx.vault_sync_height == int64_t(h4),
          "... and does NOT advance the freshness clock (stays at the last peer import h4), got " +
              std::to_string(ctx.vault_sync_height));
    VaultContent peerc;
    peerc.ranges = ctx.ranges;
    peerc.bindings[Path{0, 0, 40000}] = Binding{mkdig(0x7A), mkreplay(777)};
    const auto height = int64_t(chain.count - 2);
    peerc.writer = VaultWriter{"phoneB", 7, height, chain.get_block_hash(height)};
    auto unregistered = peerc;
    unregistered.writer->device_id = "not-enrolled";
    unregistered.bindings.clear();
    const auto refused =
        specie::walletd::import_vault(ctx, Vault::seal(ctx.vault_key, ctx.vault_scope(), unregistered));
    Check(!refused.tier1_armed && refused.checkpoint_note.find("signing grant") != std::string::npos &&
              ctx.vault_sync_height == int64_t(h4),
          "a synced snapshot from an unenrolled writer cannot advance freshness");
    auto network_peer = peerc;
    network_peer.writer->sequence = 0;
    network_peer.bindings.clear();
    for (const std::string network : {"", "testnet"}) {
      chain.network = network;
      const auto seq = ++network_peer.writer->sequence;
      network_peer.bindings[Path{0, 0, static_cast<uint32_t>(41000 + seq)}] = Binding{mkdig(0x6E), mkreplay(777)};
      const auto result =
          specie::walletd::import_vault(ctx, Vault::seal(ctx.vault_key, ctx.vault_scope(), network_peer));
      const auto expected = network.empty() ? "NODE_CHAIN_UNKNOWN" : "NODE_CHAIN_MISMATCH";
      Check(result.added == 1 && !result.tier1_armed && result.checkpoint_note.starts_with(expected) &&
                ctx.vault_sync_height == int64_t(h4),
            std::string(expected) + ": peer binding merges without advancing the recovery checkpoint");
    }
    chain.network = "regtest";
    auto unavailable = peerc;
    unavailable.writer->sequence = network_peer.writer->sequence + 1;
    unavailable.writer->scanned_hash[0] ^= 1;
    const auto wrong_fork =
        specie::walletd::import_vault(ctx, Vault::seal(ctx.vault_key, ctx.vault_scope(), unavailable));
    Check(!wrong_fork.tier1_armed && wrong_fork.added == 1 && ctx.vault_sync_height == int64_t(h4),
          "a different block hash allows a safety merge but leaves the clock unchanged");
    unavailable.writer->sequence++;
    unavailable.writer->scanned_hash = {};
    unavailable.writer->scanned_height = int64_t(chain.count - 1 - W - 1);
    Check(!specie::walletd::import_vault(ctx, Vault::seal(ctx.vault_key, ctx.vault_scope(), unavailable)).tier1_armed,
          "an unseen sequence outside the freshness window cannot authorize recovery");
    unavailable.writer->sequence++;
    unavailable.writer->scanned_height = int64_t(chain.count);
    Check(!specie::walletd::import_vault(ctx, Vault::seal(ctx.vault_key, ctx.vault_scope(), unavailable)).tier1_armed,
          "a future scan height cannot authorize recovery");
    peerc.bindings[Path{0, 0, 40001}] = Binding{mkdig(0x7B), mkreplay(778)};
    const auto peer_blob = Vault::seal(ctx.vault_key, ctx.vault_scope(), peerc);
    const auto r2 = specie::walletd::import_vault(ctx, peer_blob);
    Check(r2.added == 1 && r2.conflicts.empty(), "a peer replica with a new binding is adopted");
    Check(ctx.vault_sync_height == height, "the peer advances the clock to its authenticated scan height");
  }

  std::printf(
      "\n[2d] peer enrolled, NO durable clock: the boot exemption is granted once and bounded across unlocks\n");
  {
    sfs::remove(FRESH);
    sfs::remove(dir / "vault.synced");
    ctx.vault_synced = false;
    restart_load();
    Check(ctx.vault_sync_height == -1, "no durable clock after restart");
    const uint64_t hg = chain.count - 1;
    {
      std::string e;
      const UniValue r = send(e);
      if (!e.empty())
        std::printf("      send error: %s\n", e.c_str());
      Check(!r.isNull() && e.empty(), "first unlock: the boot exemption allows one payment");
    }
    Check(sfs::exists(FRESH), "... and the grace START is persisted (vault.fresh) at that height");
    restart_load();
    Check(ctx.vault_sync_height == int64_t(hg),
          "after the next unlock the clock is the grace start, not unknown (was: -1 -> a fresh window every unlock)");
    chain.count = hg + W + 2;
    {
      std::string e;
      (void)send(e);
      Check(!e.empty() && e.find("fresh") != std::string::npos, "past the grace window: refused");
    }
    restart_load();
    {
      std::string e;
      (void)send(e);
      Check(!e.empty() && e.find("fresh") != std::string::npos, "lock/unlock does NOT renew it: still refused");
    }
  }

  std::printf(
      "\n[2f] peer enrolled, grace used, OWN replica autoloads at a later unlock: the clock is preserved, not re-stamped\n");
  {
    sfs::remove(FRESH);
    sfs::remove(dir / "vault.synced");
    ctx.vault_synced = false;
    restart_load();
    Check(ctx.vault_sync_height == -1, "no durable clock");
    const uint64_t hg = chain.count - 1;
    {
      std::string e;
      const UniValue r = send(e);
      if (!e.empty())
        std::printf("      send error: %s\n", e.c_str());
      Check(!r.isNull() && e.empty(), "the one bounded grace: first payment allowed, start persisted");
    }
    Check(sfs::exists(dir / "vault.bin"), "that payment autosaved this device's OWN replica (vault.bin)");
    chain.count = hg + W + 2;
    restart_load();
    Check(ctx.vault_sync_height == int64_t(hg),
          "after autoload + loads the clock is still the grace start (was: re-stamped to the current tip)");
    {
      std::string e;
      (void)send(e);
      Check(!e.empty() && e.find("fresh") != std::string::npos,
            "past the window: refused; the own-replica autoload is not a sync");
    }
  }

  std::printf("\n[2e] a no-evidence Tier-1 import with an unknown clock never persists \"-1\"\n");
  {
    ctx.vault_sync_height = -1;
    std::vector<uint8_t> own;
    Check(specie::wallet::read_file(ctx.vault_path, own) && !own.empty(), "own replica present");
    (void)specie::walletd::import_vault(ctx, own);
    Check(ctx.vault_sync_height == -1 && !sfs::exists(dir / "vault.synced"),
          "own snapshot leaves the unknown clock and absent Tier-1 marker intact");
  }

  std::printf("\n[3] a planted / foreign vault.fresh is ignored\n");
  {
    sfs::remove(FRESH);
    std::ofstream f(FRESH, std::ios::binary);
    f << "SPCVFRS1" << "999999999";
    f.close();
    const int64_t before = ctx.vault_sync_height;
    specie::walletd::load_vault_fresh(ctx);
    Check(ctx.vault_sync_height == before, "an unauthenticated vault.fresh does not move the clock");
  }

  specie::walletd::wallet_lock(ctx);
  sfs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
