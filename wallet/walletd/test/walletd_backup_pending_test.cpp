// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test that the recovery-phrase backup is a durable, wallet-bound step.
// createwallet writes a seed-MAC'd backup.pending marker, getinfo reports backup_pending,
// markbackupdone clears it, and importing a wallet never sets it. This stops a user from using
// a wallet before recording the backup. Runs through the real RPC dispatch with a stub node.

#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"

#include "specie/wallet/bip39.h"

#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <univalue.h>

#include <unistd.h>

#include <any>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace sfs = std::filesystem;
using specie::walletd::WalletContext;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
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
struct StubChain : public specie::wallet::test::RegtestChainClient {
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
static WalletContext ctx_for(const sfs::path& d) {
  WalletContext c;
  c.net = specie::wallet::Network::Regtest;
  c.account = 0;
  c.chain = &g_chain;
  c.seed_path = (d / "seed.enc").string();
  c.keys_dir = (d / "keys").string();
  c.binding_path = (d / "bindings.dat").string();
  c.used_path = (d / "used.dat").string();
  c.highwater_path = (d / "keys" / "highwater").string();
  c.vault_path = (d / "vault.bin").string();
  c.vault_location_path = (d / "vault.location").string();
  c.vault_synced_path = (d / "vault.synced").string();
  c.recovered_path = (d / "recovered.marker").string();
  c.origin_fresh_path = (d / "keys" / "origin.fresh").string();
  c.backup_pending_path = (d / "backup.pending").string();
  return c;
}

int main() {
  const sfs::path dir = sfs::temp_directory_path() / ("specie_wd_backup_" + std::to_string(::getpid()));
  sfs::remove_all(dir);
  sfs::create_directories(dir / "keys");
  Rpc rpc;
  std::string e;
  const UniValue none(UniValue::VARR);
  const std::string PW = "correct horse battery";

  std::printf("\n[1] createwallet sets backup_pending; it is durable across a lock/unlock\n");
  WalletContext c = ctx_for(dir);
  {
    UniValue p(UniValue::VARR);
    p.push_back(PW);
    p.push_back(int64_t(12));
    const UniValue r = rpc.call(c, "createwallet", std::move(p), e);
    Check(e.empty() && r["mnemonic"].isStr(), "createwallet succeeds");
  }
  Check(rpc.call(c, "getinfo", none, e)["backup_pending"].get_bool() == true,
        "getinfo.backup_pending is TRUE right after createwallet (the phrase was shown once, never confirmed)");
  Check(sfs::exists(c.backup_pending_path), "the marker is on disk (durable)");
  specie::walletd::wallet_lock(c);
  Check(rpc.call(c, "getinfo", none, e)["backup_pending"].get_bool() == false,
        "while LOCKED the marker cannot be authenticated -> reads false (the App is on the Unlock screen anyway)");
  Check(specie::walletd::wallet_unlock(c, PW, e), "unlock (a restart mid-setup)");
  Check(rpc.call(c, "getinfo", none, e)["backup_pending"].get_bool() == true,
        "after the unlock backup_pending is STILL true — a restart during setup resumes the backup step");

  std::printf("\n[2] markbackupdone clears it durably\n");
  {
    const UniValue r = rpc.call(c, "markbackupdone", none, e);
    Check(e.empty() && r["backup_pending"].get_bool() == false, "markbackupdone -> false");
  }
  Check(!sfs::exists(c.backup_pending_path), "the marker is gone from disk");
  specie::walletd::wallet_lock(c);
  Check(specie::walletd::wallet_unlock(c, PW, e), "unlock again");
  Check(rpc.call(c, "getinfo", none, e)["backup_pending"].get_bool() == false,
        "... and stays false across a restart (the confirmation is durable)");
  specie::walletd::wallet_lock(c);
  {
    std::string le;
    rpc.call(c, "markbackupdone", none, le);
    Check(le.find("locked") != std::string::npos,
          "markbackupdone requires an UNLOCKED wallet (the caller proved the passphrase)");
  }

  std::printf("\n[3] a planted marker (wrong MAC) reads false; an import never sets it\n");
  {
    std::ofstream f(c.backup_pending_path, std::ios::binary);
    f << "SPCBKUP1 planted";
  }
  Check(specie::walletd::wallet_unlock(c, PW, e) &&
            rpc.call(c, "getinfo", none, e)["backup_pending"].get_bool() == false,
        "a planted (unauthenticated) marker does not read as pending");
  sfs::remove(c.backup_pending_path);
  specie::walletd::wallet_lock(c);
  const sfs::path d2 = dir / "import";
  sfs::create_directories(d2 / "keys");
  WalletContext im = ctx_for(d2);
  {
    const std::string phrase = specie::wallet::bip39_generate(128);
    std::string ie;
    Check(specie::walletd::restore_from_mnemonic(im, phrase, PW, ie, true, true) && ie.empty(), "import a wallet");
  }
  Check(rpc.call(im, "getinfo", none, e)["backup_pending"].get_bool() == false && !sfs::exists(im.backup_pending_path),
        "an IMPORTED wallet is never backup-pending (its owner already holds the phrase)");
  specie::walletd::wallet_lock(im);

  std::printf(
      "\n[4] the marker precedes the seal: a createwallet that dies AFTER sealing still leaves the backup pending\n");
  const sfs::path d3 = dir / "crash";
  sfs::create_directories(d3 / "keys" / "highwater");
  WalletContext cr = ctx_for(d3);
  {
    UniValue p(UniValue::VARR);
    p.push_back(PW);
    p.push_back(int64_t(12));
    std::string ce;
    rpc.call(cr, "createwallet", std::move(p), ce);
    Check(!ce.empty() && sfs::exists(cr.seed_path),
          "precondition: createwallet failed AFTER the seal (seed.enc exists, no phrase returned)");
  }
  Check(sfs::exists(cr.backup_pending_path), "the backup.pending marker is ALREADY on disk (written before the seal)");
  specie::walletd::wallet_lock(cr);
  sfs::remove_all(d3 / "keys" / "highwater");
  Check(specie::walletd::wallet_unlock(cr, PW, e), "the next start unlocks");
  Check(
      rpc.call(cr, "getinfo", none, e)["backup_pending"].get_bool() == true,
      "... and reports backup_pending — the backup step resumes, the phrase is re-exported (no sealed wallet ever exists without the marker)");
  specie::walletd::wallet_lock(cr);

  sfs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
