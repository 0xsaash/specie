// Checks how the wallet daemon's bridgelock RPC treats a restored wallet's old coin.
//
// Setup: a wallet restored from seed whose only coin predates the restore and is past the
// post-restore cool-down. Bridge locks select coins from the unattended pool, which excludes such
// coins because an unattended path has no step to acknowledge the recovery risk. The test shows
// bridgelock refuses with insufficient funds and never offers a recovery warning, while a deliberate
// send that sets allow_recovery_risk spends the same coin and reports the warning.
#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"
#include "wallet_spend.hpp"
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
  uint64_t count = 400;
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
  bool mempool_available = true;
  std::vector<WTx> get_mempool() override {
    if (!mempool_available)
      throw std::runtime_error("incomplete mempool");
    return {};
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
int main() {
  setvbuf(stdout, nullptr, _IONBF, 0);
  const sfs::path dir = sfs::temp_directory_path() / ("specie_wd_brrisk_" + std::to_string(::getpid()));
  sfs::remove_all(dir);
  sfs::create_directories(dir / "keys");
  std::array<uint8_t, 64> seed{};
  seed.fill(0x58);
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
  ctx.binding_path = (dir / "bindings.dat").string();
  ctx.used_path = (dir / "used.dat").string();
  ctx.pending_dir = (dir / "pending").string();
  ctx.highwater_path = (dir / "keys" / "highwater").string();
  ctx.vault_path = (dir / "vault.bin").string();
  ctx.vault_location_path = (dir / "vault.location").string();
  ctx.vault_synced_path = (dir / "vault.synced").string();
  ctx.origin_fresh_path = (dir / "keys" / "origin.fresh").string();
  ctx.account = 0;
  ctx.chain = &chain;
  ctx.tracker = &tracker;
  ctx.salts = &salts;
  ctx.digest = specie::walletd::node_digest;
  ctx.serialize_signed = specie::walletd::node_serialize;
  std::string err;
  {
    std::string ce;
    Check(specie::walletd::declare_wallet_creation(ctx, seed, ce), "declare creation");
  }
  Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km && ctx.signer, "unlock (keygen)");
  if (!ctx.km) {
    std::printf("FATAL: %s\n", err.c_str());
    return 1;
  }
  const OwnerRoot R = ctx.km->active_receive_address();
  tracker.watch_owner(R);
  {
    WBlock b;
    b.height = 5;
    WTx t;
    t.outputs = {{50'000'000, R, mksalt(1), 0}};
    b.txs = {t};
    tracker.process_block(b);
  }
  ctx.recovered_height = 20;
  ctx.vault_synced = false;
  ctx.restore_fence_applied = true;
  {
    using specie::walletd::SpendKind;
    Tx tx;
    tx.inputs.push_back(TxIn{tracker.coins().at(0)});
    tx.outputs.push_back({49'000'000, R, mksalt(2)});
    tx.fee = 1'000'000;
    const auto cursor = ctx.km->tree_for(0, 0).cursor();
    for (const auto kind :
         {SpendKind::Payment, SpendKind::BridgeLock, SpendKind::Consolidation, SpendKind::OwnerSweep}) {
      bool refused = false;
      try {
        // An unattended consolidation cannot acknowledge the recovery risk.
        specie::walletd::PreparedSpend::sign(ctx, tx, kind, chain.count - 1, kind == SpendKind::Consolidation);
      } catch (const UniValue& error) {
        refused = error["message"].get_str().starts_with("RECOVERY_RISK_NOT_ARMED");
      }
      Check(refused && ctx.signer->size() == 0 && ctx.used_coins.empty() && ctx.paid_invoices.empty() &&
                ctx.km->tree_for(0, 0).cursor() == cursor,
            "the signing entry point refuses an unapproved recovered input before recording or signing it");
    }
  }
  Rpc rpc;
  std::string e;
  const std::string chain_id = "01" + std::string(94, '0');
  std::string dest;
  for (int i = 0; i < 12; ++i)
    dest += "02000000";
  auto lock = [&](bool armed, bool preview) {
    UniValue p(UniValue::VARR);
    p.push_back(int64_t(1'000'000));
    p.push_back(chain_id);
    p.push_back(int64_t(1));
    p.push_back(dest);
    p.push_back(UniValue());
    p.push_back(UniValue());
    p.push_back(armed ? UniValue(true) : UniValue());
    p.push_back(preview ? UniValue(true) : UniValue());
    return rpc.call(ctx, "bridgelock", std::move(p), e);
  };
  std::printf("\na post-quarantine pre-restore coin is the ONLY coin: what does bridgelock preview do?\n");
  {
    std::string ge;
    const UniValue g = rpc.call(ctx, "getbalance", UniValue(UniValue::VARR), ge);
    std::printf("    getbalance: %s\n", ge.empty() ? g.write().substr(0, 200).c_str() : ge.c_str());
  }
  const UniValue pv = lock(false, true);
  std::printf("    preview outcome: %s\n", e.empty() ? pv.write().substr(0, 300).c_str() : e.substr(0, 300).c_str());
  const bool excluded = !e.empty() && e.find("INSUFFICIENT") != std::string::npos;
  const bool warned = e.empty() && pv.exists("recovery_warning");
  Check(
      excluded,
      "bridgelock EXCLUDES the post-quarantine pre-restore coin (INSUFFICIENT_FUNDS) — a bridge preview can never carry recovery_warning, so a bridge-side recovery-risk ack has nothing to arm. If this ever flips to a warning, the UI needs an ack path (see Send).");
  Check(!warned, "... and it did NOT preview it with a warning");
  std::printf(
      "    -> %s\n",
      excluded
          ? "EXCLUDED: unattended_pool never offers a withheld-risk coin to bridgelock; recovery_warning on a bridge preview is unreachable"
      : warned ? "WARNED: the preview carries recovery_warning — the reviewer's premise holds"
               : "NEITHER (unexpected)");
  if (warned) {
    const UniValue r0 = lock(false, false);
    Check(!e.empty() && e.find("RECOVERY_RISK_NOT_ARMED") != std::string::npos,
          "confirm without allow_recovery_risk is refused");
    const UniValue r1 = lock(true, false);
    Check(e.empty() && r1["txid"].isStr(), "confirm WITH allow_recovery_risk (positional index 6) succeeds");
  }
  std::printf("\nthe same coin CAN be spent by a deliberate Send that arms the risk (the designed path)\n");
  {
    OwnerRoot dst{};
    dst[0] = 0x99;
    UniValue p(UniValue::VARR);
    p.push_back(encode_address(Network::Regtest, dst));
    p.push_back(int64_t(1'000'000));
    p.push_back(UniValue());
    p.push_back(UniValue());
    p.push_back(true);
    chain.mempool_available = false;
    const auto cursor = ctx.km->tree_for(0, 0).cursor();
    const auto bindings = ctx.signer->size();
    const auto refused = rpc.call(ctx, "send", p, e);
    Check(refused.isNull() && e.find("MEMPOOL_UNAVAILABLE") != std::string::npos && chain.broadcasts == 0 &&
              ctx.used_coins.empty() && ctx.signer->size() == bindings && ctx.km->tree_for(0, 0).cursor() == cursor,
          "an armed recovered send needs a complete mempool before freezing inputs or consuming a leaf");
    chain.mempool_available = true;
    const UniValue r = rpc.call(ctx, "send", std::move(p), e);
    if (!e.empty())
      std::printf("    send error: %s\n", e.substr(0, 200).c_str());
    Check(
        e.empty() && r["txid"].isStr() && r.exists("recovery_warning"),
        "send with allow_recovery_risk=true spends it and reports recovery_warning (the designed, acknowledged path)");
  }
  sfs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
