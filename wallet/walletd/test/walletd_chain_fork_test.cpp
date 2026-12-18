// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the wallet daemon's anti-rollback gate against a node that swaps to a fork of equal height.
//
// The highwater record stores the hash of the block the tracker last scanned. Across a restart it
// is verified once against the node's block at that height, so a same-height fork is caught where
// a height-only check would pass. Driven through the real RPC dispatch over a scripted chain, it
// checks that the record names the scanned block (not the tip), an honest node passes, a forked
// node yields NODE_FORKED with the record frozen, and a rescan re-establishes it. It also checks
// that a node withholding the recorded block leaves signing refused, and cannot overwrite the record.

#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"
#include "node_tx.hpp"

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

struct ForkChain : public specie::wallet::test::RegtestChainClient {
  uint64_t count = 300;
  uint8_t fork = 0;
  Hash hash_at(uint64_t h) const {
    Hash x{};
    x[0] = uint8_t(h);
    x[1] = uint8_t(h >> 8);
    x[2] = uint8_t(h >> 16);
    x[3] = fork;
    x[47] = 0xC4;
    return x;
  }
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t get_block_count() override { return count; }
  Hash get_best_block_hash() override {
    Hash x = hash_at(count - 1);
    x[46] = 0xEE;
    return x;
  }
  WBlock get_block(uint64_t h) override {
    WBlock b;
    b.height = h;
    b.hash = hash_at(h);
    b.prev_hash = h ? hash_at(h - 1) : Hash{};
    return b;
  }
  CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
  Hash broadcast(const std::vector<uint8_t>&) override { return Hash{}; }
  std::vector<WTx> get_mempool() override { return {}; }
};
struct OutageChain : public ForkChain {
  uint64_t fail_at = ~0ull;
  bool outage = true;
  uint64_t last_h = ~0ull;
  int refused = 0;
  WBlock get_block(uint64_t h) override {
    if (outage && h == fail_at && last_h + 1 != h) {
      ++refused;
      throw std::runtime_error("block unavailable");
    }
    last_h = h;
    return ForkChain::get_block(h);
  }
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
static std::string gate(WalletContext& w, uint64_t tip) {
  try {
    specie::walletd::require_sign_freshness(w, tip);
    return "";
  } catch (const UniValue& e) {
    return e["message"].isStr() ? e["message"].get_str() : "(no message)";
  } catch (...) {
    return "(non-UniValue throw)";
  }
}

int main() {
  const sfs::path dir = sfs::temp_directory_path() / ("specie_wd_fork_" + std::to_string(::getpid()));
  sfs::remove_all(dir);
  sfs::create_directories(dir / "keys");
  std::array<uint8_t, 64> seed{};
  seed.fill(0x55);
  const std::string PASS = "correct horse";
  {
    std::vector<uint8_t> payload{'S'};
    payload.insert(payload.end(), seed.begin(), seed.end());
    at_rest_write((dir / "seed.enc").string(), PASS, payload);
  }
  auto make_ctx = [&](WalletContext& c, ChainClient& chain, CoinTracker& tr, SaltSource& salts) {
    c.net = Network::Regtest;
    c.seed_path = (dir / "seed.enc").string();
    c.keys_dir = (dir / "keys").string();
    c.binding_path = (dir / "bindings.dat").string();
    c.used_path = (dir / "used.dat").string();
    c.pending_dir = (dir / "pending").string();
    c.highwater_path = (dir / "keys" / "highwater").string();
    c.vault_path = (dir / "vault.bin").string();
    c.vault_location_path = (dir / "vault.location").string();
    c.vault_synced_path = (dir / "vault.synced").string();
    c.account = 0;
    c.origin_fresh_path = (dir / "keys" / "origin.fresh").string();
    c.chain = &chain;
    c.tracker = &tr;
    c.salts = &salts;
    c.digest = specie::walletd::node_digest;
    c.serialize_signed = specie::walletd::node_serialize;
  };
  Rpc rpc;
  std::string e, err;
  const UniValue none(UniValue::VARR);

  std::printf("\n[1] the record names the block actually scanned\n");
  ForkChain c1;
  c1.count = 30'000;
  CoinTracker t1;
  CounterSalt s1;
  WalletContext w1;
  make_ctx(w1, c1, t1, s1);
  {
    std::string ce;
    Check(specie::walletd::declare_wallet_creation(w1, seed, ce),
          "declare the wallet's creation before its first unlock");
  }
  Check(specie::walletd::wallet_unlock(w1, PASS, err) && w1.km, "unlock (keygen)");
  (void)rpc.call(w1, "getbalance", none, e);
  Check(e.empty() && w1.highwater.last_scanned_height == 19'999,
        "after one chunk the record's height is 19 999 (partial)");
  Check(w1.highwater.last_scanned_hash == c1.hash_at(19'999),
        "... and its hash is the hash of block 19 999 — the block scanned");
  Check(!(w1.highwater.last_scanned_hash == c1.get_best_block_hash()),
        "... NOT the node's best-block hash (a different block during a chunked catch-up)");
  while (w1.highwater.last_scanned_height < c1.count - 1)
    (void)rpc.call(w1, "getbalance", none, e);
  Check(w1.highwater.last_scanned_hash == c1.hash_at(29'999), "once caught up the record names the tip block's hash");
  {
    const std::string g = gate(w1, 29'999);
    Check(g.empty(), "control: an honest, caught-up wallet may sign");
    if (!g.empty())
      std::printf("    gate said: %s\n", g.substr(0, 160).c_str());
  }
  specie::walletd::wallet_lock(w1);

  std::printf("\n[2] restart against the same chain\n");
  {
    ForkChain c2;
    c2.count = 30'000;
    CoinTracker t2;
    CounterSalt s2;
    WalletContext w2;
    make_ctx(w2, c2, t2, s2);
    Check(specie::walletd::wallet_unlock(w2, PASS, err) && w2.chain_check_pending,
          "the loaded record arms the once-per-load check");
    while (w2.highwater.last_scanned_height < c2.count - 1 || w2.chain_check_pending) {
      (void)rpc.call(w2, "getbalance", none, e);
      if (!e.empty())
        break;
    }
    Check(e.empty() && !w2.chain_check_pending && !w2.chain_diverged,
          "an honest node's block at the recorded height matches — not diverged");
    Check(gate(w2, 29'999).empty(), "... and signing is allowed");
    specie::walletd::wallet_lock(w2);
  }

  std::printf("\n[3] restart against an equal-height FORK\n");
  ForkChain c3;
  c3.count = 30'050;
  c3.fork = 1;
  CoinTracker t3;
  CounterSalt s3;
  WalletContext w3;
  make_ctx(w3, c3, t3, s3);
  {
    Check(specie::walletd::wallet_unlock(w3, PASS, err), "unlock against the forked node");
    const Hash recorded = w3.highwater.last_scanned_hash;
    const uint64_t rec_h = w3.highwater.last_scanned_height;
    (void)rpc.call(w3, "getbalance", none, e);
    Check(
        e.empty() && w3.chain_diverged,
        "the node's block at the recorded height differs -> DIVERGED (the height-only check would have passed: 30 049 >= 29 999)");
    const std::string g = gate(w3, 30'049);
    Check(g.find("NODE_FORKED") != std::string::npos, "the sign gate refuses NODE_FORKED");
    for (int i = 0; i < 3; ++i)
      (void)rpc.call(w3, "getbalance", none, e);
    Check(w3.highwater.last_scanned_height == rec_h && w3.highwater.last_scanned_hash == recorded,
          "later syncs do NOT overwrite the frozen record (the evidence is kept)");
  }

  std::printf("\n[4] rescan re-establishes the record\n");
  {
    (void)rpc.call(w3, "rescan", none, e);
    Check(e.empty(), "rescan succeeds");
    Check(!w3.chain_diverged && w3.highwater.last_scanned_height == 30'049 &&
              w3.highwater.last_scanned_hash == c3.hash_at(30'049),
          "the record now names the forked chain's block at the tip and the divergence is cleared");
    Check(gate(w3, 30'049).empty(), "... and signing is allowed again");
    specie::walletd::wallet_lock(w3);
  }

  std::printf("\n[5] unfetchable recorded block — pending blocks signing, the record is preserved\n");
  const uint64_t rec_h = 30'049;
  const Hash rec_hash = c3.hash_at(30'049);
  {
    OutageChain c4;
    c4.count = 30'100;
    c4.fork = 1;
    c4.fail_at = rec_h;
    CoinTracker t4;
    CounterSalt s4;
    WalletContext w4;
    make_ctx(w4, c4, t4, s4);
    Check(specie::walletd::wallet_unlock(w4, PASS, err) && w4.chain_check_pending &&
              w4.highwater.last_scanned_height == rec_h && w4.highwater.last_scanned_hash == rec_hash,
          "precondition: restart loads the record (30 049, fork-1 hash) and arms the check");
    for (int i = 0; i < 3; ++i)
      (void)rpc.call(w4, "getbalance", none, e);
    Check(e.empty() && c4.refused >= 1,
          "precondition: the node refused the recorded block at the check (the scan itself completed)");
    Check(w4.chain_check_pending, "the check is still PENDING after the sync");
    Check(w4.highwater.last_scanned_height == rec_h && w4.highwater.last_scanned_hash == rec_hash,
          "the record is PRESERVED while pending (not advanced to the node's higher tip)");
    const std::string g = gate(w4, 30'099);
    Check(g.find("CHAIN_CHECK_PENDING") != std::string::npos,
          "the sign gate refuses CHAIN_CHECK_PENDING while the check is open");
    {
      const UniValue gi = rpc.call(w4, "getinfo", none, e);
      Check(e.empty() && gi["chain_check_pending"].get_bool(), "getinfo reports chain_check_pending");
    }
    c4.outage = false;
    (void)rpc.call(w4, "getbalance", none, e);
    Check(e.empty() && !w4.chain_check_pending && !w4.chain_diverged,
          "once served and matching, the check clears (not diverged)");
    Check(w4.highwater.last_scanned_height == 30'099 && w4.highwater.last_scanned_hash == c4.hash_at(30'099),
          "... and only THEN does the record advance to the scanned tip");
    {
      const std::string g = gate(w4, 30'099);
      Check(g.empty(), "... and signing is allowed");
      if (!g.empty())
        std::printf("    gate said: %s\n", g.substr(0, 160).c_str());
    }
    specie::walletd::wallet_lock(w4);
  }
  std::printf("\n[6] a forked node that withholds the recorded block is still detected\n");
  {
    OutageChain c5;
    c5.count = 30'200;
    c5.fork = 2;
    c5.fail_at = 30'099;
    CoinTracker t5;
    CounterSalt s5;
    WalletContext w5;
    make_ctx(w5, c5, t5, s5);
    Check(specie::walletd::wallet_unlock(w5, PASS, err) && w5.chain_check_pending,
          "precondition: restart against the withholding fork arms the check");
    for (int i = 0; i < 3; ++i)
      (void)rpc.call(w5, "getbalance", none, e);
    Check(e.empty() && c5.refused >= 1 && w5.chain_check_pending,
          "precondition: withheld during the sync; still pending");
    c5.outage = false;
    (void)rpc.call(w5, "getbalance", none, e);
    Check(
        e.empty() && w5.chain_diverged,
        "the deferred check compares the PRESERVED record with the fork's block -> DIVERGED (the overwrite would have hidden this)");
    Check(gate(w5, 30'199).find("NODE_FORKED") != std::string::npos, "... the sign gate refuses NODE_FORKED");
    specie::walletd::wallet_lock(w5);
  }

  sfs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
