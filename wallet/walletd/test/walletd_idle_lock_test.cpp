// Test: the idle auto-lock fires even while a UI keeps polling.
// The idle clock moves only on a successful unlock, on key use (require_unlocked handlers) and on
// the noteactivity presence ping. Read-only polling such as getinfo must not refresh it.
// Driven through the real CRPCTable dispatch, calling wallet_idle_lock_tick as the daemon's main
// loop does, with a 300 ms idle threshold and polling far faster than the real 8 s interval.
#include "wallet_rpc.hpp"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/chain_client.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/sha256.h"
#include <crypto/hex_base.h>
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <univalue.h>
#include <unistd.h>
#include <any>
#include <chrono>
#include <cstdio>
#include <filesystem>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
namespace sfs = std::filesystem;
using specie::walletd::WalletContext;
using Clock = std::chrono::steady_clock;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

struct StubChain : public specie::wallet::ChainClient {
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t get_block_count() override { return 0; }
  specie::wallet::Hash get_best_block_hash() override { return specie::wallet::Hash{}; }
  specie::wallet::WBlock get_block(uint64_t) override { throw std::runtime_error("no such block"); }
  specie::wallet::CoinStatus get_coin(const specie::wallet::Hash&) override { return specie::wallet::CoinStatus{}; }
  specie::wallet::Hash broadcast(const std::vector<uint8_t>&) override { return specie::wallet::Hash{}; }
  std::vector<specie::wallet::WTx> get_mempool() override { return {}; }
};
static StubChain g_chain;

struct Rpc {
  CRPCTable table;
  Rpc() {
    specie::walletd::RegisterWalletRpc(table);
    SetRPCWarmupFinished();
  }
  UniValue call(WalletContext& ctx, const char* method, std::string& err) {
    JSONRPCRequest req;
    req.strMethod = method;
    req.params = UniValue(UniValue::VARR);
    req.context = std::any(static_cast<WalletContext*>(&ctx));
    err.clear();
    try {
      return table.execute(req);
    } catch (const UniValue& e) {
      err = e["message"].isStr() ? e["message"].get_str() : "rpc error";
    } catch (const std::exception& e) {
      err = std::string("std::exception: ") + e.what();
    }
    return UniValue();
  }
};

static constexpr int64_t IDLE_MS = 300;
static constexpr int64_t TICK_MS = 20;
static constexpr int64_t RUN_MS = 1000;

template <class F> static int64_t run_loop(WalletContext& c, int64_t every_ms, F traffic) {
  const auto t0 = Clock::now();
  auto last = t0 - std::chrono::milliseconds(every_ms);
  for (;;) {
    const auto now = Clock::now();
    const auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(now - t0).count();
    if (ms >= RUN_MS)
      return -1;
    if (every_ms > 0 && now - last >= std::chrono::milliseconds(every_ms)) {
      traffic();
      last = now;
    }
    specie::walletd::wallet_idle_lock_tick(c, IDLE_MS);
    if (!c.km)
      return ms;
    std::this_thread::sleep_for(std::chrono::milliseconds(TICK_MS));
  }
}

int main() {
  setvbuf(stdout, nullptr, _IONBF, 0);
  const sfs::path dir = sfs::temp_directory_path() / ("specie_wd_idle_" + std::to_string(::getpid()));
  sfs::remove_all(dir);
  sfs::create_directories(dir / "keys");
  specie::wallet::CoinTracker tracker;
  WalletContext c;
  c.net = specie::wallet::Network::Regtest;
  c.account = 0;
  c.chain = &g_chain;
  c.tracker = &tracker;
  c.seed_path = (dir / "seed.enc").string();
  c.keys_dir = (dir / "keys").string();
  c.binding_path = (dir / "bindings.dat").string();
  c.used_path = (dir / "used.dat").string();
  c.highwater_path = (dir / "keys" / "highwater").string();
  c.vault_path = (dir / "vault.bin").string();
  c.vault_location_path = (dir / "vault.location").string();
  c.vault_synced_path = (dir / "vault.synced").string();
  c.recovered_path = (dir / "recovered.marker").string();
  c.origin_fresh_path = (dir / "keys" / "origin.fresh").string();
  c.backup_pending_path = (dir / "backup.pending").string();
  Rpc rpc;
  std::string e;
  const std::string PW = "correct horse battery";
  {
    JSONRPCRequest req;
    req.strMethod = "createwallet";
    req.params = UniValue(UniValue::VARR);
    req.params.push_back(PW);
    req.params.push_back(int64_t(12));
    req.context = std::any(static_cast<WalletContext*>(&c));
    try {
      rpc.table.execute(req);
    } catch (...) {
    }
  }
  Check(c.km != nullptr, "precondition: wallet created + unlocked");
  if (c.vault_key_ready) {
    const auto digest = specie::wallet::sha256(c.vault_key.data(), c.vault_key.size());
    const UniValue status = rpc.call(c, "vaultstatus", e);
    Check(e.empty() && status["vault_key_fp"].get_str() == HexStr(std::span(digest).first<4>()),
          "vault status exposes the digest fingerprint");
  } else {
    Check(false, "created wallet has a vault key");
  }
  const auto unlock = [&] {
    specie::walletd::wallet_lock(c);
    std::string ue;
    return specie::walletd::wallet_unlock(c, PW, ue);
  };

  std::printf("\nthe UI's getinfo poll does NOT keep the wallet unlocked\n");
  {
    const UniValue r = rpc.call(c, "noteactivity", e);
    Check(e.empty() && r["extended"].get_bool(), "precondition: idle window starts after wallet setup");
  }
  int polls = 0;
  int64_t locked_at = run_loop(c, 40, [&] {
    std::string pe;
    rpc.call(c, "getinfo", pe);
    ++polls;
  });
  Check(locked_at >= 0, "with getinfo polled every 40ms (the 8s UI poll, scaled) the wallet still auto-locks");
  Check(locked_at >= IDLE_MS - TICK_MS && locked_at <= 2 * IDLE_MS,
        "... at the configured threshold (not early, not late)");
  Check(polls >= 5, "precondition: the poll really ran during the idle window");
  {
    std::string pe;
    const UniValue r = rpc.call(c, "getinfo", pe);
    Check(pe.empty() && r["locked"].get_bool(),
          "getinfo still answers while locked and reports locked=true (the UI re-gates on it)");
  }

  std::printf("\nthe presence ping (noteactivity) DOES keep it unlocked, and its absence lets it lock\n");
  Check(unlock(), "unlock");
  int pings = 0;
  locked_at = run_loop(c, 100, [&] {
    std::string pe;
    const UniValue r = rpc.call(c, "noteactivity", pe);
    if (pe.empty() && r["extended"].get_bool())
      ++pings;
  });
  Check(locked_at < 0, "noteactivity every 100ms keeps the wallet unlocked past 3x the threshold");
  Check(pings >= 8, "... each ping reported extended=true");
  locked_at = run_loop(c, 0, [] {});
  Check(locked_at >= 0 && locked_at <= 2 * IDLE_MS, "once the pings stop, the wallet locks at the threshold");

  std::printf("\nKEY USE (a require_keys RPC) keeps it unlocked\n");
  Check(unlock(), "unlock");
  int uses = 0;
  locked_at = run_loop(c, 100, [&] {
    std::string pe;
    rpc.call(c, "markbackupdone", pe);
    if (pe.empty())
      ++uses;
  });
  Check(locked_at < 0 && uses >= 8, "a key-using RPC every 100ms keeps the wallet unlocked (require_keys is activity)");
  locked_at = run_loop(c, 0, [] {});
  Check(locked_at >= 0, "... and it locks once the use stops");

  std::printf("\nan unlock-GATED status read (vaultstatus / getbalance) polled fast does NOT keep it unlocked\n");
  Check(unlock(), "unlock");
  int reads = 0;
  locked_at = run_loop(c, 40, [&] {
    std::string pe;
    rpc.call(c, "vaultstatus", pe);
    if (pe.empty())
      ++reads;
    rpc.call(c, "getbalance", pe);
  });
  Check(reads >= 5, "precondition: vaultstatus answered (unlocked) during the idle window");
  Check(
      locked_at >= 0 && locked_at >= IDLE_MS - TICK_MS && locked_at <= 2 * IDLE_MS,
      "vaultstatus+getbalance polled every 40ms -> still locks at the threshold (require_unlocked is a gate, not activity)");

  std::printf("\nan unlock is itself activity: the tick never relocks a just-unlocked wallet\n");
  c.watchonly_path = (dir / "watchonly.bin").string();
  bool delayed_write = false;
  specie::wallet::set_crash_hook([&](const char*) {
    if (!delayed_write) {
      delayed_write = true;
      std::this_thread::sleep_for(std::chrono::milliseconds(IDLE_MS + 100));
    }
  });
  const bool reopened = unlock();
  specie::wallet::clear_crash_hook();
  Check(delayed_write && reopened, "unlock completes after a manifest write slower than the idle threshold");
  specie::walletd::wallet_idle_lock_tick(c, IDLE_MS);
  Check(c.km != nullptr, "the first tick after the unlock does NOT lock (wallet_unlock reset the clock)");

  std::printf("\nnoteactivity while locked is a no-op that says so\n");
  specie::walletd::wallet_lock(c);
  {
    std::string pe;
    const UniValue r = rpc.call(c, "noteactivity", pe);
    Check(pe.empty() && r["locked"].get_bool() && !r["extended"].get_bool() && c.km == nullptr,
          "locked -> {locked:true, extended:false}, still locked");
  }

  sfs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
