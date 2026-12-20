// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#include "wallet_disaster_restore.hpp"
#include "wallet_recovery_review.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_scan.hpp"
#include "wallet_state_files.hpp"
#include "node_tx.hpp"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/bip39.h"
#include "specie/wallet/recovery_scan.h"
#include "specie/wallet/secure_wipe.h"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <univalue.h>

namespace specie::walletd {
using namespace specie::wallet;
namespace {
bool check_directory(WalletContext& w, const std::string& phrase, const std::string& passphrase) {
  namespace fs = std::filesystem;
  if (w.km || w.signing_installation().empty() || w.keys_dir.empty() || !w.tracker)
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "RECOVERY_INSTALLATION_REQUIRED: use a locked wallet with a local installation");
  const auto local_vault = fs::path(w.keys_dir).parent_path() / "vault.bin";
  if (w.vault_directory || (!w.vault_path.empty() && fs::path(w.vault_path) != local_vault))
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "RECOVERY_INSTALLATION_IN_USE: use local storage and import backups explicitly");
  if (has_state_file(w.seed_path)) {
    throw_if_passphrase_cooldown(w);
    auto blob = at_rest_read(w.seed_path, passphrase);
    if (!blob) {
      note_passphrase_miss(w);
      throw JSONRPCError(RPC_WALLET_PASSPHRASE_INCORRECT, "wrong passphrase");
    }
    note_passphrase_ok(w);
    ScopeWipe wipe_blob(*blob);
    if (blob->size() != phrase.size() + 1 || blob->front() != 'R' ||
        !std::equal(phrase.begin(), phrase.end(), blob->begin() + 1))
      throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_INSTALLATION_IN_USE: the directory contains another wallet");
    return true;
  }
  if (!datadir_in_creation_state(w) || has_state_file(local_vault.string()) || has_state_file(w.watchonly_path) ||
      has_state_file(w.invoices_path) || has_state_file(w.backup_pending_path) ||
      has_state_file(created_pending_path(w)) || has_state_file(w.vault_location_path) ||
      has_state_file(w.vault_fresh_path))
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "RECOVERY_INSTALLATION_IN_USE: preserve existing state and use a fresh directory");
  for (const auto& entry : fs::directory_iterator(w.keys_dir))
    if (entry.path().filename() != "device.ticket")
      throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_INSTALLATION_IN_USE: preserve existing wallet keys");
  return false;
}

// Retry at a single new tip using the same operator decision and the same fixed destination.
void prepare_at_tip(WalletContext& w,
                    const Bip39Seed& seed,
                    const OwnerRoot& destination,
                    const std::string& phrase,
                    const std::string& passphrase,
                    bool sealed) {
  if (!w.chain || !w.chain->node_network_synced() || w.chain->node_prune_height() > 0 || !w.chain->get_block_count())
    throw std::runtime_error("RECOVERY_SCAN_REQUIRED: use a synced node with full block history");
  require_wallet_network(w);
  ScanRecoveryView view(*w.chain);
  const auto accounts = recovery_probe_accounts(w.signing_installation(), seed, w.account);
  for (auto other : accounts)
    if (other != w.account)
      recover(seed, {other}, view, g_coinbase_maturity, GAP_LIMIT, &destination);
  auto discovery = recover(seed, {w.account}, view, g_coinbase_maturity, GAP_LIMIT, &destination);
  if (!discovery.unfenced_spent.empty())
    throw std::runtime_error("RECOVERY_SCAN_REQUIRED: the recovery scan has unindexed spends");
  if (w.chain->get_block_count() != view.tip_height() + 1 ||
      w.chain->get_block_hash(view.tip_height()) != view.tip_hash())
    throw JSONRPCError(RPC_WALLET_ERROR, "RESTORE_TIP_CHANGED: the chain changed during recovery");
  if (!w.km) {
    prepare_disaster_recovery(w.signing_installation(),
                              w.keys_dir,
                              seed,
                              w.net,
                              w.account,
                              destination,
                              !sealed,
                              accounts);
    if (!sealed) {
      std::vector<uint8_t> payload{'R'};
      payload.reserve(1 + phrase.size());
      payload.insert(payload.end(), phrase.begin(), phrase.end());
      ScopeWipe wipe_payload(payload);
      at_rest_write(w.seed_path, passphrase, payload);
    }
    std::string error;
    if (!wallet_unlock(w, passphrase, error))
      throw std::runtime_error(error);
  }
  if (w.km->locate_owner(destination))
    throw std::runtime_error("RECOVERY_DESTINATION_OWNED: the destination belongs to this wallet");
  apply_wallet_scan(w, true, view, std::move(discovery));
}
}

UniValue prepare_recovery_wallet(WalletContext& w,
                                 RpcTrace& trace,
                                 const std::string& phrase,
                                 const std::string& passphrase,
                                 const std::string& address) {
  const auto to = decode_address(w.net, address);
  if (!to)
    throw JSONRPCError(RPC_INVALID_PARAMETER, "invalid disaster recovery destination for this network");
  const auto console = w.recovery_console;
  if (!console)
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_CONSOLE_REQUIRED: confirm the destination on the daemon terminal");
  const auto network = std::string(node_chain_name(w.net));
  const auto account = w.account;
  const auto canonical_address = encode_address(w.net, *to);
  const auto session = console->session();
  try {
    check_directory(w, phrase, passphrase);
    trace.wait_without_wallet_lock([&] { console->confirm_destination(network, account, canonical_address, session); });
    console->require_current(session);
    const bool sealed = check_directory(w, phrase, passphrase);
    auto seed = bip39_to_seed(phrase);
    ScopeWipe wipe_seed(seed);
    try {
      for (unsigned attempt = 0;; ++attempt) {
        try {
          prepare_at_tip(w, seed, *to, phrase, passphrase, sealed);
          break;
        } catch (const UniValue& error) {
          if (attempt || !error["message"].isStr() || !error["message"].get_str().starts_with("RESTORE_TIP_CHANGED:"))
            throw;
        }
      }
    } catch (...) {
      if (w.km)
        wallet_lock(w);
      throw;
    }
  } catch (const std::runtime_error& error) {
    throw JSONRPCError(RPC_WALLET_ERROR, error.what());
  }
  UniValue result(UniValue::VOBJ);
  result.pushKV("status", "recovery_only");
  result.pushKV("recovery_destination", canonical_address);
  result.pushKV("account", uint64_t(account));
  result.pushKV("network", network);
  return result;
}
}
