// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of the wallet daemon's JSON-RPC methods and the state machinery behind them.
// Covers unlock and lock, address and coin queries, transaction building, signing and send,
// bridge operations, rescan and recovery, and vault import and enrollment of other devices.
// Its central concern is one-time-key safety: bindings, used-coin freezes, anti-rollback
// floors, restore cool-downs and provenance markers keep a key from signing two digests.
// Durable markers are authenticated under the seed, and absent or unverifiable markers fail
// closed. See wallet_rpc.hpp for the exported helpers and WalletContext.

#include "wallet_rpc.hpp"

#include "node_tx.hpp"
#include "real_chain_client.hpp"

#include "specie/wallet/abi.h"
#include "specie/wallet/specie_wallet.h"
#include "seed_boot_policy.hpp"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/secure_wipe.h"
#include "specie/wallet/wallet_mac.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/bip39.h"
#include "specie/wallet/consolidation.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/fee_model.h"
#include "specie/wallet/keychain_manifest.h"
#include "specie/wallet/recovery_scan.h"
#include <sodium.h>

#include "specie/wallet/kdf_derive.h"
#include "specie/wallet/sweep.h"
#include "specie/wallet/tx_builder.h"
#include "wallet_log.hpp"

#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/util.h>
#include <stdexcept>
#include <univalue.h>

#include <fcntl.h>
#include <sys/stat.h>
#include <sys/file.h>
#include <unistd.h>

#include <algorithm>
#include <cctype>
#include <any>
#include <array>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <exception>
#include <filesystem>
#include <set>
#include <fstream>
#include <iterator>
#include <map>
#include <mutex>
#include <optional>
#include <string>
#include <vector>

namespace specie::walletd {

using namespace specie::wallet;

void require_sign_freshness(WalletContext& w, uint64_t tip) {
  if (w.provenance_unknown)
    throw JSONRPCError(
        RPC_WALLET_ERROR,
        "RESTORE_PROVENANCE_UNKNOWN: this wallet's restore marker is missing and it carries no fresh-wallet "
        "attestation, so it may be a restored wallet whose protection was deleted. Signing is refused; the "
        "wallet requires a recovery scan through a synced tip before signing.");
  if (w.recovered_height >= 0 && !w.restore_fence_applied)
    throw JSONRPCError(
        RPC_WALLET_ERROR,
        "RESTORE_FENCE_PENDING: this wallet was restored from a recovery phrase and has not completed a "
        "recovery scan, so its one-time-key cursors are not yet fenced to their on-chain positions. Signing "
        "now could re-sign an already-consumed leaf and DISCLOSE the key. Run a recovery scan (the Restore "
        "flow, or Settings -> Recovery scan) against a fully-synced, non-pruned node first.");
  if (!w.chain)
    return;
  if (!w.chain->node_network_synced())
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "NODE_NOT_SYNCED: the node is not at the network tip (still syncing, no peers, or behind) — "
                       "refusing to sign until it catches up so the anti-rollback chain floor is complete. Read-only "
                       "RPCs remain available.");
  {
    const specie::wallet::NodeStatus st = w.chain->node_status();
    const char* expected = specie::walletd::node_chain_name(w.net);
    if (st.known && st.chain != expected)
      throw JSONRPCError(
          RPC_WALLET_ERROR,
          std::string("NODE_CHAIN_MISMATCH: the node reports chain '") + st.chain +
              "' but this wallet is configured "
              "for '" +
              expected +
              "' (--chain). A signature made here would be bound to the wrong signing domain, "
              "rejected by the node, and would still consume a one-time key. Point the wallet at a node on its own "
              "chain (or restart walletd with the matching --chain).");
  }
  if (w.highwater.last_scanned_height > tip)
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "NODE_REGRESSED: the node tip (" + std::to_string(tip) +
                           ") is below the height the wallet already "
                           "scanned (" +
                           std::to_string(w.highwater.last_scanned_height) +
                           ") — the node rolled back. Refusing "
                           "to sign until it re-syncs past that height (never signing against a shorter chain).");
  if (w.chain_check_pending)
    throw JSONRPCError(
        RPC_WALLET_ERROR,
        "CHAIN_CHECK_PENDING: the wallet has not yet verified that the node's block at height " +
            std::to_string(w.highwater.last_scanned_height) +
            " is the block it last scanned (the node could not "
            "serve it). Refusing to sign until the check completes at a later sync; if the node cannot serve that "
            "height at all (pruned?), run a recovery scan (rescan) to re-establish the record on this chain.");
  if (w.chain_diverged)
    throw JSONRPCError(
        RPC_WALLET_ERROR,
        "NODE_FORKED: the node's block at height " + std::to_string(w.highwater.last_scanned_height) +
            " is not the block this wallet scanned — the node is on a different chain than the one the wallet's "
            "anti-rollback floor was computed on (a node swap, a snapshot restored onto a fork, or an eclipse "
            "across a restart). Refusing to sign. Verify the node's chain independently, then run a recovery "
            "scan (rescan) to re-establish the record.");
  const uint64_t node_blocks = w.chain->get_block_count();
  const uint64_t node_tip = node_blocks ? node_blocks - 1 : 0;
  if (w.highwater.last_scanned_height < node_tip)
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "WALLET_SYNCING: the wallet has scanned to height " +
                           std::to_string(w.highwater.last_scanned_height) + " but the node tip is " +
                           std::to_string(node_tip) +
                           " — refusing to sign until the scan catches up "
                           "so the anti-rollback chain floor is complete. Read-only RPCs remain available.");
  const uint64_t prune = w.chain->node_prune_height();
  if (prune > w.highwater.birthday)
    throw JSONRPCError(
        RPC_WALLET_ERROR,
        "NODE_PRUNED: the node pruned block history above the wallet birthday (prune height " + std::to_string(prune) +
            " > birthday " + std::to_string(w.highwater.birthday) +
            ") — it can't serve "
            "the depth the anti-rollback chain floor needs. Sign against an unpruned node (or one pruned no "
            "deeper than the wallet birthday).");
}

bool coin_pre_recovery(const WalletContext& w, uint64_t coin_height) {
  return w.recovered_height >= 0 && int64_t(coin_height) <= w.recovered_height;
}
bool coin_settling(const WalletContext& w, uint64_t coin_height, uint64_t tip) {
  return coin_pre_recovery(w, coin_height) && tip < uint64_t(w.recovered_height) + RECOVERY_SETTLE_BLOCKS;
}
int64_t settle_blocks_left(const WalletContext& w, uint64_t tip) {
  const int64_t target = w.recovered_height + int64_t(RECOVERY_SETTLE_BLOCKS);
  return tip < uint64_t(target) ? target - int64_t(tip) : 0;
}
bool coin_vault_cleared(const WalletContext& w, const Coin& c) {
  if (!w.vault_synced || !w.signer || !w.km)
    return false;
  auto p = w.km->locate_owner(c.owner);
  return p && !w.signer->is_address_used(p->first, p->second);
}
bool coin_quarantined(const WalletContext& w, const Coin& c, uint64_t tip) {
  return coin_settling(w, c.height, tip) && !coin_vault_cleared(w, c);
}
bool coin_unlocking(const Coin& c, uint64_t tip) {
  return !c.confirmed(tip, CONFIRM_DEPTH_D);
}
const char* listcoins_status(const Coin& c, uint64_t tip, bool maturing, bool settling, bool committed) {
  if (maturing)
    return "maturing";
  if (settling)
    return "settling";
  if (committed)
    return "in_flight";
  return coin_unlocking(c, tip) ? "unlocking" : "spendable";
}
SpendableSplit split_spendable(const WalletContext& w, const std::vector<Coin>& spendable, uint64_t tip) {
  SpendableSplit s;
  for (const auto& c : spendable) {
    s.spendable += c.amount;
    if (coin_quarantined(w, c, tip))
      s.settling += c.amount;
  }
  return s;
}
bool coin_warns_withheld(const WalletContext& w, const Coin& c) {
  return coin_pre_recovery(w, c.height) && !coin_vault_cleared(w, c);
}
bool spends_withheld_risk(const WalletContext& w, const Tx& tx) {
  for (const auto& in : tx.inputs)
    if (coin_warns_withheld(w, in.coin))
      return true;
  return false;
}
int restore_tier(const WalletContext& w) {
  if (w.recovered_height < 0)
    return 0;
  return w.vault_synced ? 1 : 2;
}

bool should_arm_lost_freeze(int64_t recovered_height,
                            bool vault_synced,
                            size_t binding_count,
                            bool highwater_present,
                            size_t max_chain_spend_count) {
  if (recovered_height >= 0)
    return false;
  if (vault_synced)
    return false;
  if (binding_count > 0)
    return false;
  if (highwater_present)
    return false;
  return max_chain_spend_count > 0;
}

namespace {

using namespace specie::wallet;

WalletContext& EnsureWalletContext(const std::any& context) {
  if (context.has_value()) {
    if (auto** p = std::any_cast<WalletContext*>(&const_cast<std::any&>(context))) {
      if (*p)
        return **p;
    }
  }
  throw JSONRPCError(RPC_INTERNAL_ERROR, "Wallet context not available");
}

void require_unlocked(WalletContext& w) {
  if (!w.km)
    throw JSONRPCError(RPC_WALLET_UNLOCK_NEEDED, "wallet is locked; call walletunlock");
}
void require_keys(WalletContext& w) {
  require_unlocked(w);
  note_wallet_activity();
}

void require_regtest(const WalletContext& w) {
  if (w.net != specie::wallet::Network::Regtest)
    throw JSONRPCError(RPC_METHOD_NOT_FOUND, "this RPC is REGTEST-only (demo mining); refused on this network");
}

std::string vet_new_passphrase(const std::string& p) {
  if (p.empty())
    throw JSONRPCError(RPC_INVALID_PARAMETER,
                       "passphrase must not be empty — an empty passphrase leaves seed.enc effectively unencrypted "
                       "(anyone with the file can decrypt it)");
  if (p.size() < 8)
    return "WEAK_PASSPHRASE: fewer than 8 characters — use a longer passphrase; seed.enc is only as "
           "strong as this passphrase";
  return {};
}

}

std::optional<specie::wallet::Bip39Seed> seed_from_blob(const std::vector<uint8_t>& b, std::string* out_mnemonic) {
  using namespace specie::wallet;
  Bip39Seed seed{};
  if (b.size() == 65 && b[0] == 'S') {
    std::copy(b.begin() + 1, b.end(), seed.begin());
    return seed;
  }
  if (!b.empty() && b[0] == 'M') {
    std::string mn(b.begin() + 1, b.end());
    ScopeWipe wipe_mnemonic(mn);
    if (bip39_validate(mn)) {
      seed = bip39_to_seed(mn);
      if (out_mnemonic)
        *out_mnemonic = mn;
      return seed;
    }
  }
  if (b.size() == 64) {
    std::copy(b.begin(), b.end(), seed.begin());
    return seed;
  }
  return std::nullopt;
}

namespace {

std::mutex g_wallet_mtx;
std::chrono::steady_clock::time_point g_last_activity = std::chrono::steady_clock::now();

struct RpcTrace {
  std::unique_lock<std::mutex> lk_;
  std::string method;
  std::chrono::steady_clock::time_point t0;
  explicit RpcTrace(const JSONRPCRequest& req)
      : lk_(g_wallet_mtx), method(req.strMethod), t0(std::chrono::steady_clock::now()) {
    wlog(LogLevel::Debug, "rpc", "<- " + method);
  }
  ~RpcTrace() {
    const auto ms =
        std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
    const bool failed = std::uncaught_exceptions() > 0;
    wlog(LogLevel::Debug, "rpc", method + (failed ? " FAILED (" : " ok (") + std::to_string(ms) + "ms)");
  }
};

constexpr uint64_t SYNC_CHUNK_BLOCKS = 20000;
constexpr auto SYNC_WALL_BUDGET = std::chrono::seconds(20);

// A locked wallet can scan watched roots. Checkpoint their observations once the seed is available.
bool raise_observed_floors(const WalletContext& w, const CoinTracker& tracker, HighWater& next) {
  if (!w.km)
    return false;
  bool raised = false;
  for (uint32_t change = 0; change <= 1; ++change) {
    const auto ranges = effective_ranges(w.ranges, w.device_id, change);
    for (const auto& [index, owner] : w.km->allocated_roots(change)) {
      const auto floor = tracker.observed_leaf_floor(owner, ranges);
      if (floor)
        raised |= next.raise(change, index, floor);
    }
  }
  return raised;
}

void checkpoint_highwater(WalletContext& w, HighWater next) {
  if (w.km && !w.highwater_path.empty()) {
    auto seed_for = [&w](const Path& p) { return w.km->derive_path_seed(p.change, p.index); };
    highwater_store(w.highwater_path, next, seed_for);
  }
  w.highwater = std::move(next);
}

uint64_t sync_logged(WalletContext& w, std::chrono::milliseconds budget = SYNC_WALL_BUDGET) {
  const uint64_t tip = w.tracker->sync(*w.chain, SYNC_CHUNK_BLOCKS, std::chrono::steady_clock::now() + budget);
  wlog(LogLevel::Debug,
       "scan",
       "body-scan to tip " + std::to_string(tip) + "; coins known=" + std::to_string(w.tracker->coins().size()));
  if (!w.pending_spends.empty())
    for (const auto& c : w.tracker->coins())
      if (c.spent)
        w.pending_spends.erase(c.commitment);
  maybe_mark_recovery_pending(w);
  release_expired_freezes(w, tip);
  if (w.chain && w.chain_check_pending) {
    try {
      const specie::wallet::Hash at = w.chain->get_block(w.highwater.last_scanned_height).hash;
      w.chain_check_pending = false;
      if (at != w.highwater.last_scanned_hash) {
        w.chain_diverged = true;
        wlog(LogLevel::Info,
             "scan",
             "NODE_FORKED: the node's block at height " + std::to_string(w.highwater.last_scanned_height) +
                 " is not the block this wallet scanned — signing refused until a rescan re-establishes the record");
      }
    } catch (...) {
    }
  }
  HighWater next = w.highwater;
  const bool raised = raise_observed_floors(w, *w.tracker, next);
  const bool advanced = tip > next.last_scanned_height && !w.chain_diverged && !w.chain_check_pending;
  if (advanced) {
    next.last_scanned_height = tip;
    if (auto hh = w.tracker->scanned_hash_at(tip))
      next.last_scanned_hash = *hh;
    else
      next.last_scanned_hash = w.chain->get_block(tip).hash;
  }
  if (raised || advanced)
    checkpoint_highwater(w, std::move(next));
  if (advanced && w.km && w.recovered_height < 0 && !w.provenance_unknown)
    persist_origin_fresh(w, false);
  return tip;
}

bool coin_bound_in_replay(const WalletContext& w, const Hash& commitment) {
  if (!w.signer)
    return false;
  const uint64_t synced_tip = w.highwater.last_scanned_height;
  for (const auto& [path, b] : w.signer->bindings()) {
    (void)path;
    if (binding_expired(b.replay, synced_tip))
      continue;
    for (const auto& cin : b.replay.inputs)
      if (cin == commitment)
        return true;
  }
  return false;
}

}

bool coin_committed(const WalletContext& w, const Coin& c) {
  if (w.km && w.signer) {
    auto owner = w.km->locate_owner(c.owner);
    if (owner && w.signer->owner_conflicted(owner->first, owner->second))
      return true;
  }
  return w.pending_spends.count(c.commitment) != 0 || w.used_coins.count(c.commitment) != 0 ||
         coin_bound_in_replay(w, c.commitment);
}

namespace {

std::vector<Coin> exclude_pending(std::vector<Coin> coins, const WalletContext& w) {
  std::map<Hash, size_t> available;
  for (const auto& coin : coins)
    ++available[coin.commitment];
  std::set<Hash> incomplete;
  for (const auto& [commitment, count] : available)
    if (w.tracker && count != w.tracker->live_count(commitment))
      incomplete.insert(commitment);
  coins.erase(std::remove_if(coins.begin(),
                             coins.end(),
                             [&](const Coin& c) { return incomplete.count(c.commitment) || coin_committed(w, c); }),
              coins.end());
  return coins;
}

static constexpr char HIST_MAGIC[8] = {'S', 'P', 'C', 'H', 'I', 'S', 'T', '1'};

void persist_outbound(const WalletContext& w) {
  if (w.history_path.empty())
    return;
  if (!w.km)
    return;
  std::vector<uint8_t> out(HIST_MAGIC, HIST_MAGIC + 8);
  std::string body;
  for (const auto& e : w.outbound)
    body += e.txid + '\t' + std::to_string(e.amount) + '\t' + e.kind + '\t' + e.counterparty + '\t' +
            std::to_string(e.time) + '\t' + e.pay_owner + '\t' + e.pay_salt + '\n';
  out.insert(out.end(), body.begin(), body.end());
  auto seed_fn = [&w](const specie::wallet::Path& p) { return w.km->derive_path_seed(p.change, p.index); };
  specie::wallet::wallet_mac_append(out, seed_fn);
  specie::wallet::atomic_write(w.history_path, out);
}

void load_outbound(WalletContext& w) {
  w.outbound.clear();
  if (w.history_path.empty() || !w.km)
    return;
  std::vector<uint8_t> raw;
  if (!specie::wallet::read_file(w.history_path, raw))
    return;
  auto seed_fn = [&w](const specie::wallet::Path& p) { return w.km->derive_path_seed(p.change, p.index); };
  if (!specie::wallet::wallet_mac_verify_strip(raw, seed_fn) || raw.size() < 8 ||
      std::memcmp(raw.data(), HIST_MAGIC, 8) != 0) {
    wlog(LogLevel::Info, "history", "history.dat failed its keyed MAC (tampered, foreign, or legacy) — ignoring");
    return;
  }
  const std::string text(raw.begin() + 8, raw.end());
  std::istringstream in(text);
  std::string line;
  while (std::getline(in, line)) {
    std::vector<std::string> p;
    size_t i = 0, j;
    while ((j = line.find('\t', i)) != std::string::npos) {
      p.push_back(line.substr(i, j - i));
      i = j + 1;
    }
    p.push_back(line.substr(i));
    if (p.size() < 5)
      continue;
    OutboundTx e;
    e.txid = p[0];
    e.amount = std::strtoull(p[1].c_str(), nullptr, 10);
    e.kind = p[2];
    e.counterparty = p[3];
    e.time = std::strtoll(p[4].c_str(), nullptr, 10);
    if (p.size() > 6) {
      e.pay_owner = p[5];
      e.pay_salt = p[6];
    }
    w.outbound.push_back(std::move(e));
  }
}

void record_outbound(WalletContext& w,
                     const std::string& txid,
                     uint64_t amount,
                     const std::string& kind,
                     const std::string& counterparty,
                     const std::string& pay_owner = "",
                     const std::string& pay_salt = "") {
  OutboundTx e;
  e.txid = txid;
  e.amount = amount;
  e.kind = kind;
  e.counterparty = counterparty;
  e.time = int64_t(
      std::chrono::duration_cast<std::chrono::seconds>(std::chrono::system_clock::now().time_since_epoch()).count());
  e.pay_owner = pay_owner;
  e.pay_salt = pay_salt;
  w.outbound.push_back(std::move(e));
  persist_outbound(w);
}

static constexpr char USED_MAGIC[8] = {'S', 'P', 'C', 'U', 'S', 'E', 'D', '1'};

void persist_used(const WalletContext& w) {
  if (w.used_path.empty())
    return;
  if (!w.km)
    throw std::runtime_error("cannot persist used coins while locked");
  std::vector<uint8_t> out(USED_MAGIC, USED_MAGIC + 8);
  const uint32_t n = uint32_t(w.used_coins.size());
  for (int i = 0; i < 4; i++)
    out.push_back(uint8_t(n >> (8 * i)));
  for (const auto& c : w.used_coins)
    out.insert(out.end(), c.begin(), c.end());
  auto seed_fn = [&w](const specie::wallet::Path& p) { return w.km->derive_path_seed(p.change, p.index); };
  specie::wallet::wallet_mac_append(out, seed_fn);
  specie::wallet::atomic_write(w.used_path, out);
}

}
static constexpr char INVP_MAGIC[8] = {'S', 'P', 'C', 'I', 'N', 'V', 'P', '1'};
void persist_invoices(const WalletContext& w) {
  if (w.invoices_path.empty() || !w.km)
    return;
  std::vector<uint8_t> out(INVP_MAGIC, INVP_MAGIC + 8);
  const uint32_t n = uint32_t(w.paid_invoices.size());
  for (int i = 0; i < 4; i++)
    out.push_back(uint8_t(n >> (8 * i)));
  for (const auto& c : w.paid_invoices)
    out.insert(out.end(), c.begin(), c.end());
  auto seed_fn = [&w](const specie::wallet::Path& p) { return w.km->derive_path_seed(p.change, p.index); };
  specie::wallet::wallet_mac_append(out, seed_fn);
  specie::wallet::atomic_write(w.invoices_path, out);
}
void load_invoices(WalletContext& w) {
  w.paid_invoices.clear();
  if (w.invoices_path.empty())
    return;
  std::vector<uint8_t> raw;
  const specie::wallet::ReadStatus rs = specie::wallet::read_file_status(w.invoices_path, raw);
  if (rs == specie::wallet::ReadStatus::Absent)
    return;
  if (rs == specie::wallet::ReadStatus::Unreadable)
    throw std::runtime_error(
        "invoices.dat exists but is UNREADABLE — refusing to load an EMPTY paid-invoice set over it "
        "(a re-pay of an already-paid invoice strands the second payment). Restore the real file.");
  if (!w.km)
    return;
  auto seed_fn = [&w](const specie::wallet::Path& p) { return w.km->derive_path_seed(p.change, p.index); };
  if (!specie::wallet::wallet_mac_verify_strip(raw, seed_fn))
    throw std::runtime_error(
        "invoices.dat failed its keyed MAC — tampered, corrupt, or written by a different seed; refusing to load the paid-invoice set.");
  if (raw.size() < 8 + 4 || std::memcmp(raw.data(), INVP_MAGIC, 8) != 0)
    throw std::runtime_error("invoices.dat: corrupt frame (magic/size)");
  const uint8_t* p = raw.data() + 8;
  const uint8_t* end = raw.data() + raw.size();
  uint32_t n = 0;
  for (int i = 0; i < 4; i++)
    n |= uint32_t(p[i]) << (8 * i);
  p += 4;
  for (uint32_t i = 0; i < n; i++) {
    if (size_t(end - p) < 48)
      throw std::runtime_error("invoices.dat: truncated record");
    specie::wallet::Hash c{};
    std::copy(p, p + 48, c.begin());
    p += 48;
    w.paid_invoices.insert(c);
  }
}
void record_paid_outputs(WalletContext& w, const std::vector<TxOut>& outs) {
  bool grew = false;
  for (const auto& o : outs) {
    specie::wallet::Hash c{};
    if (specie_commit(o.amount, o.owner.data(), o.salt.data(), c.data()) != SPECIE_SIG_VALID)
      continue;
    grew |= w.paid_invoices.insert(c).second;
  }
  if (grew)
    persist_invoices(w);
}
void recover_paid_from_bindings(WalletContext& w) {
  if (!w.signer)
    return;
  std::set<specie::wallet::Hash> seen_digs;
  for (const auto& [path, b] : w.signer->bindings()) {
    (void)path;
    if (!seen_digs.insert(b.dig).second)
      continue;
    if (b.replay.outputs.size() < 2)
      continue;
    std::vector<TxOut> fixed(b.replay.outputs.begin(), b.replay.outputs.end() - 1);
    record_paid_outputs(w, fixed);
  }
}
void guard_duplicate_invoice(const WalletContext& w, const specie::wallet::Hash& commitment) {
  if (w.paid_invoices.count(commitment) || (w.chain && w.chain->get_coin(commitment).live))
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "INVOICE_ALREADY_PAID: this invoice was already paid or has a live output on chain. "
                       "Ask the receiver for a fresh invoice.");
}

void guard_output_collisions(const WalletContext& w, const Tx& tx) {
  for (const auto& out : tx.outputs) {
    Hash commitment{};
    if (specie_commit(out.amount, out.owner.data(), out.salt.data(), commitment.data()) != SPECIE_SIG_VALID)
      throw JSONRPCError(RPC_INVALID_PARAMETER, "invalid wallet output opening");
    if (w.tracker->live_count(commitment))
      throw JSONRPCError(RPC_WALLET_ERROR, "INVOICE_ALREADY_PAID: this output matches a live wallet coin.");
  }
}

namespace {

void load_used(WalletContext& w) {
  w.used_coins.clear();
  if (w.used_path.empty())
    return;
  std::vector<uint8_t> raw;
  const specie::wallet::ReadStatus rs = specie::wallet::read_file_status(w.used_path, raw);
  if (rs == specie::wallet::ReadStatus::Absent)
    return;
  if (rs == specie::wallet::ReadStatus::Unreadable)
    throw std::runtime_error(
        "used.dat exists but is UNREADABLE (a symlink, a permission denial, or a non-file "
        "at the path) — refusing to load an EMPTY one-time-key freeze set over it (that would unfreeze every "
        "used key -> theft). Restore the real file or rescan to rebuild the freeze from the chain.");
  if (!w.km)
    return;
  auto seed_fn = [&w](const specie::wallet::Path& p) { return w.km->derive_path_seed(p.change, p.index); };
  if (!specie::wallet::wallet_mac_verify_strip(raw, seed_fn))
    throw std::runtime_error(
        "used.dat failed its keyed MAC — tampered, corrupt, or written by a different "
        "seed; refusing to load the one-time-key freeze set (a dropped entry would unfreeze a used key -> "
        "theft). Restore from backup or rescan.");
  if (raw.size() < 8 + 4 || std::memcmp(raw.data(), USED_MAGIC, 8) != 0)
    throw std::runtime_error("used.dat: corrupt frame (magic/size)");
  const uint8_t* p = raw.data() + 8;
  const uint8_t* end = raw.data() + raw.size();
  uint32_t n = 0;
  for (int i = 0; i < 4; i++)
    n |= uint32_t(p[i]) << (8 * i);
  p += 4;
  if (uint64_t(end - p) != uint64_t(n) * Hash{}.size())
    throw std::runtime_error("used.dat: incorrect record count or trailing bytes");
  std::set<Hash> used;
  for (uint32_t i = 0; i < n; i++) {
    Hash h{};
    std::memcpy(h.data(), p, 48);
    p += 48;
    if (!used.insert(h).second)
      throw std::runtime_error("used.dat: duplicate used coin");
  }
  w.used_coins.swap(used);
}

void guard_complete_inputs(const WalletContext& w, const Tx& tx) {
  std::map<Hash, size_t> counts;
  for (const auto& in : tx.inputs)
    ++counts[in.coin.commitment];
  for (const auto& [commitment, count] : counts) {
    if (w.tracker->live_count(commitment) != count)
      throw JSONRPCError(RPC_WALLET_ERROR, "TWIN_GROUP_INCOMPLETE: all live instances must be spent together.");
  }
}

void guard_inputs_unused(const WalletContext& w, const Tx& tx) {
  guard_complete_inputs(w, tx);
  for (const auto& in : tx.inputs)
    if (w.used_coins.count(in.coin.commitment))
      throw JSONRPCError(RPC_WALLET_ERROR,
                         "COIN_FROZEN: this coin's one-time key was already used in a broadcast spend; re-signing "
                         "it would disclose the key (theft). Frozen for safety — only the original transaction "
                         "may be re-broadcast (wr:bind).");
}

int64_t current_tip(const WalletContext& w);

bool armed_recovery_risk(const JSONRPCRequest& req, size_t idx) {
  return req.params.size() > idx && !req.params[idx].isNull() && req.params[idx].get_bool();
}

void record_used(WalletContext& w, const Tx& tx) {
  for (const auto& in : tx.inputs)
    w.used_coins.insert(in.coin.commitment);
  persist_used(w);
}

namespace sfs = std::filesystem;

std::string pending_path(const WalletContext& w, const std::string& txid_hex) {
  return (sfs::path(w.pending_dir) / (txid_hex + ".wire")).string();
}

void persist_wire(const WalletContext& w, const std::string& txid_hex, const std::vector<uint8_t>& wire) {
  if (w.pending_dir.empty() || wire.empty())
    return;
  std::error_code ec;
  sfs::create_directories(w.pending_dir, ec);
  specie::wallet::atomic_write(pending_path(w, txid_hex), wire);
}

void prune_wire(const WalletContext& w, const std::string& txid_hex) {
  if (w.pending_dir.empty())
    return;
  std::error_code ec;
  sfs::remove(pending_path(w, txid_hex), ec);
}

std::vector<std::pair<std::string, std::vector<uint8_t>>> load_pending_wires(const WalletContext& w) {
  std::vector<std::pair<std::string, std::vector<uint8_t>>> out;
  if (w.pending_dir.empty())
    return out;
  std::error_code ec;
  for (const auto& e : sfs::directory_iterator(sfs::path(w.pending_dir), ec)) {
    if (ec)
      break;
    if (e.path().extension() != ".wire")
      continue;
    std::ifstream f(e.path(), std::ios::binary);
    std::vector<uint8_t> bytes((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
    if (!bytes.empty())
      out.emplace_back(e.path().stem().string(), std::move(bytes));
  }
  std::sort(out.begin(), out.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
  return out;
}

std::optional<std::vector<uint8_t>> reconstruct_wire(WalletContext& w, const Msg& dig) {
  if (!w.signer || !w.km || !w.tracker || !w.digest || !w.serialize_signed)
    return std::nullopt;
  std::optional<ReplayBlob> rb;
  for (const auto& [path, b] : w.signer->bindings()) {
    (void)path;
    if (b.dig == dig) {
      rb = b.replay;
      break;
    }
  }
  if (!rb || (rb->version != 1 && rb->version != 2))
    return std::nullopt;

  std::map<Hash, std::vector<Coin>> by_commit;
  for (const auto& c : w.tracker->coins())
    by_commit[c.commitment].push_back(c);
  Tx tx;
  tx.version = rb->version;
  tx.fee = rb->fee_max;
  tx.expiry_height = rb->expiry_height;
  tx.network_id = rb->network_id;
  tx.fork_id = rb->fork_id;
  tx.outputs = rb->outputs;
  if (rb->version == 2) {
    tx.chain_id = rb->chain_id;
    tx.a_lock = rb->a_lock;
    tx.mint_selector = rb->mint_selector;
    tx.dest = rb->dest;
    tx.nonce = rb->nonce;
  }
  for (const auto& cin : rb->inputs) {
    auto it = by_commit.find(cin);
    if (it == by_commit.end() || it->second.empty())
      return std::nullopt;
    tx.inputs.push_back(TxIn{it->second.back()});
    it->second.pop_back();
  }
  if (!tx.outputs.empty()) {
    const uint64_t in_sum = tx.input_sum();
    uint64_t fixed = 0;
    for (size_t j = 0; j + 1 < tx.outputs.size(); ++j)
      fixed += tx.outputs[j].amount;
    if (in_sum < tx.fee + tx.a_lock + fixed)
      return std::nullopt;
    tx.outputs.back().amount = in_sum - tx.fee - tx.a_lock - fixed;
  }
  Hash got;
  try {
    got = w.digest(tx);
  } catch (...) {
    return std::nullopt;
  }
  if (!(got == dig))
    return std::nullopt;
  record_paid_outputs(w, tx.outputs);

  SignedTx st;
  st.tx = tx;
  st.txid = dig;
  for (const auto& in : tx.inputs) {
    auto loc = w.km->locate_owner(in.coin.owner);
    if (!loc)
      return std::nullopt;
    std::optional<Path> found;
    for (const auto& [path, b] : w.signer->bindings())
      if (b.dig == dig && path.change == loc->first && path.index == loc->second) {
        found = path;
        break;
      }
    if (!found)
      return std::nullopt;
    try {
      st.sigs.push_back(w.signer->resign(*found));
    } catch (...) {
      return std::nullopt;
    }
  }
  return w.serialize_signed(st);
}

}
void note_wallet_activity() {
  g_last_activity = std::chrono::steady_clock::now();
}
ReplayOutcome classify_replay(bool threw, const std::string& msg) {
  if (!threw)
    return ReplayOutcome::Resent;
  std::string m;
  m.reserve(msg.size());
  for (char c : msg)
    m.push_back(c >= 'A' && c <= 'Z' ? char(c + 32) : c);
  auto has = [&](const char* s) { return m.find(s) != std::string::npos; };
  if (has("in block chain") || has("already-in-chain"))
    return ReplayOutcome::Confirmed;
  if (has("tx-expired"))
    return ReplayOutcome::Expired;
  if (has("tx-structure") || has("bad-txns-conservation"))
    return ReplayOutcome::Abandoned;
  if (has("missing-or-spent") || has("missingorspent") || has("spent-input") || has("missing input") ||
      has("missing-input") || has("already in mempool") || has("already-in-mempool") || has("txn-already-known") ||
      has("txn-already-in-mempool") || has("mempool-conflict") || has("min-fee-not-met") || has("output-below-floor"))
    return ReplayOutcome::StillPending;
  return ReplayOutcome::Failed;
}
namespace {}
static constexpr char RCVR_MAGIC[8] = {'S', 'P', 'C', 'R', 'C', 'V', 'R', '1'};
static constexpr char VSYN_MAGIC[8] = {'S', 'P', 'C', 'V', 'S', 'Y', 'N', '1'};
static constexpr char FENC_MAGIC[8] = {'S', 'P', 'C', 'F', 'E', 'N', 'C', '1'};
static constexpr char FRSH_MAGIC[8] = {'S', 'P', 'C', 'F', 'R', 'S', 'H', '1'};
static constexpr char CRTD_MAGIC[8] = {'S', 'P', 'C', 'C', 'R', 'T', 'D', '1'};
static constexpr char BKUP_MAGIC[8] = {'S', 'P', 'C', 'B', 'K', 'U', 'P', '1'};
static constexpr char RNGE_MAGIC[8] = {'S', 'P', 'C', 'R', 'N', 'G', 'E', '1'};
static constexpr char VFRS_MAGIC[8] = {'S', 'P', 'C', 'V', 'F', 'R', 'S', '1'};

using MarkerSeedFor = std::function<specie::wallet::Seed(const specie::wallet::Path&)>;
static MarkerSeedFor marker_seed_for(const WalletContext& w) {
  return [km = w.km](const specie::wallet::Path& p) { return km->derive_path_seed(p.change, p.index); };
}
static void marker_frame_write(const std::string& path,
                               const char magic[8],
                               const std::vector<uint8_t>& payload,
                               const MarkerSeedFor& seed_for) {
  std::vector<uint8_t> body(magic, magic + 8);
  body.insert(body.end(), payload.begin(), payload.end());
  specie::wallet::wallet_mac_append(body, seed_for);
  specie::wallet::atomic_write(path, body);
}
static std::optional<std::vector<uint8_t>> marker_frame_read(std::vector<uint8_t> raw,
                                                             const char magic[8],
                                                             const MarkerSeedFor& seed_for) {
  if (!specie::wallet::wallet_mac_verify_strip(raw, seed_for))
    return std::nullopt;
  if (raw.size() < 8 || std::memcmp(raw.data(), magic, 8) != 0)
    return std::nullopt;
  return std::vector<uint8_t>(raw.begin() + 8, raw.end());
}
static void write_network_marker(const WalletContext& w,
                                 const std::string& path,
                                 const char magic[8],
                                 std::vector<uint8_t> payload) {
  payload.insert(payload.begin(), uint8_t(w.net));
  char version[8];
  std::copy_n(magic, 8, version);
  version[7] = '2';
  marker_frame_write(path, version, payload, marker_seed_for(w));
}

static std::optional<std::vector<uint8_t>> read_network_marker(const WalletContext& w,
                                                               std::vector<uint8_t> raw,
                                                               const char magic[8]) {
  char version[8];
  std::copy_n(magic, 8, version);
  version[7] = '2';
  auto payload = marker_frame_read(std::move(raw), version, marker_seed_for(w));
  if (!payload || payload->empty() || payload->front() != uint8_t(w.net))
    return std::nullopt;
  payload->erase(payload->begin());
  return payload;
}
static std::string range_store_path(const WalletContext& w) {
  return w.keys_dir.empty() ? std::string{} : (sfs::path(w.keys_dir) / "ranges.dat").string();
}

static bool has_state_file(const std::string& path) {
  if (path.empty())
    return false;
  struct stat st{};
  return ::lstat(path.c_str(), &st) == 0 || errno != ENOENT;
}

static constexpr char RANGE_LOCATION_MAGIC[8] = {'S', 'P', 'C', 'R', 'N', 'G', 'E', '2'};

static void write_range_state(const WalletContext& w,
                              const VaultSequences& sequences,
                              const std::optional<std::string>& directory) {
  std::vector<uint8_t> payload{uint8_t(w.net), uint8_t(directory.has_value())};
  if (directory)
    payload.insert(payload.end(), directory->begin(), directory->end());
  payload.push_back(0);
  const auto ranges = Vault::encode_ranges(w.ranges, sequences);
  payload.insert(payload.end(), ranges.begin(), ranges.end());
  marker_frame_write(range_store_path(w), RANGE_LOCATION_MAGIC, payload, marker_seed_for(w));
}

static void store_ranges(const WalletContext& w) {
  const auto path = range_store_path(w);
  if (!path.empty())
    write_range_state(w, w.vault_sequences, w.vault_directory);
}

static bool load_ranges(WalletContext& w) {
  w.vault_directory.reset();
  const auto path = range_store_path(w);
  w.ranges.clear();
  w.vault_sequences.clear();
  if (path.empty())
    return false;
  std::vector<uint8_t> raw;
  const auto status = read_file_status(path, raw);
  if (status == ReadStatus::Absent)
    return false;
  if (status != ReadStatus::Ok)
    throw std::runtime_error("local signing-range record is unreadable");
  auto payload = marker_frame_read(raw, RANGE_LOCATION_MAGIC, marker_seed_for(w));
  const bool has_location = payload.has_value();
  if (payload) {
    if (payload->size() < 3 || (*payload)[0] != uint8_t(w.net) || (*payload)[1] > 1)
      throw std::runtime_error("invalid signing-range network or location");
    const auto end = std::find(payload->begin() + 2, payload->end(), 0);
    if (end == payload->end() || (!(*payload)[1] && end != payload->begin() + 2))
      throw std::runtime_error("malformed signing-range location");
    if ((*payload)[1])
      w.vault_directory.emplace(payload->begin() + 2, end);
    payload->erase(payload->begin(), end + 1);
  } else {
    payload = marker_frame_read(std::move(raw), RNGE_MAGIC, marker_seed_for(w));
  }
  auto ranges = payload ? Vault::decode_ranges(*payload, w.vault_sequences) : std::nullopt;
  if (!ranges)
    throw std::runtime_error("local signing-range record is malformed or unauthenticated");
  w.ranges = std::move(*ranges);
  return has_location;
}

static std::string marker_cosmetic_payload(const std::vector<uint8_t>& raw, const char magic[8]) {
  if (raw.size() >= 9 && std::memcmp(raw.data(), magic, 7) == 0 && raw[7] == '2')
    return std::string(raw.begin() + 9, raw.end());
  if (raw.size() >= 8 && std::memcmp(raw.data(), magic, 8) == 0)
    return std::string(raw.begin() + 8, raw.end());
  return std::string(raw.begin(), raw.end());
}

void persist_recovered(const WalletContext& w) {
  if (w.recovered_path.empty() || !w.km)
    return;
  const std::string s = std::to_string(w.recovered_height);
  write_network_marker(w, w.recovered_path, RCVR_MAGIC, std::vector<uint8_t>(s.begin(), s.end()));
  if (const std::string sp = restore_pending_path(w); !sp.empty()) {
    std::error_code ec;
    std::filesystem::remove(sp, ec);
  }
  if (!w.origin_fresh_path.empty()) {
    std::error_code ec;
    std::filesystem::remove(w.origin_fresh_path, ec);
  }
}
bool trusted_highwater_present(const WalletContext& w) {
  if (w.highwater_path.empty() || !w.km)
    return false;
  try {
    return specie::wallet::highwater_load(w.highwater_path, marker_seed_for(w)).has_value();
  } catch (const std::exception&) {
    return false;
  }
}

void maybe_mark_recovery_pending(WalletContext& w) {
  if (!w.km || w.recovered_height >= 0)
    return;
  if (!should_arm_unknown_provenance(w.provenance_unknown, w.recovered_height)) {
    if (!w.tracker || !w.signer || w.highwater_path.empty())
      return;
    const bool have_highwater = trusted_highwater_present(w);
    size_t max_spend = 0;
    if (!have_highwater && !w.vault_synced && w.signer->size() == 0)
      for (const auto& owner : w.km->all_roots())
        max_spend = std::max(max_spend, w.tracker->distinct_spend_txids_for(owner));
    if (!should_arm_lost_freeze(w.recovered_height, w.vault_synced, w.signer->size(), have_highwater, max_spend))
      return;
  }
  // Persist the intent before sync can replace the missing high-water record.
  w.provenance_unknown = true;
  w.restore_fence_applied = false;
  const auto pending = restore_pending_path(w);
  if (!pending.empty() && !std::filesystem::exists(pending))
    specie::wallet::atomic_write(pending, {'1'});
}
static void store_vault_checkpoint(WalletContext& w, int64_t height) {
  height = std::max(height, w.vault_sync_height);
  if (!w.vault_synced_path.empty() && w.km) {
    // The historical payload "1" means authorized with an unknown height.
    const std::string h = height < 0 ? "1" : "h" + std::to_string(height);
    write_network_marker(w, w.vault_synced_path, VSYN_MAGIC, std::vector<uint8_t>(h.begin(), h.end()));
  }
  w.vault_sync_height = height;
}

void persist_vault_synced(WalletContext& w, bool advance_clock) {
  store_vault_checkpoint(w, advance_clock ? current_tip(w) : w.vault_sync_height);
}
std::set<uint32_t> frozen_branches_of(const WalletContext& w) {
  std::set<uint32_t> out = w.signer ? w.signer->frozen_branches() : std::set<uint32_t>{};
  out.insert(w.frozen_branches.begin(), w.frozen_branches.end());
  for (size_t i = 0; i < w.ranges.size(); ++i)
    for (size_t j = i + 1; j < w.ranges.size(); ++j)
      if (specie::wallet::ranges_conflict(w.ranges[i], w.ranges[j]))
        out.insert(w.ranges[i].change);
  return out;
}
std::vector<specie::wallet::RangeRecord> usable_ranges(const WalletContext& w) {
  const std::set<uint32_t> frozen = frozen_branches_of(w);
  if (frozen.empty())
    return w.ranges;
  std::vector<specie::wallet::RangeRecord> out;
  for (const auto& r : w.ranges)
    if (!frozen.count(r.change))
      out.push_back(r);
  return out;
}
bool single_device_topology(const WalletContext& w, uint64_t tip) {
  if (restore_tier(w) == 2 && settle_blocks_left(w, tip) > 0)
    return false;
  if (w.ranges.empty())
    return true;
  bool held0 = false, held1 = false;
  for (const auto& r : w.ranges) {
    if (r.device_id != w.device_id)
      return false;
    if (r.range.lo != 0 || r.range.hi != specie::wallet::LEAF_CAPACITY)
      return false;
    if (r.change == 0)
      held0 = true;
    else if (r.change == 1)
      held1 = true;
  }
  return held0 && held1;
}
void persist_vault_fresh(WalletContext& w, uint64_t tip) {
  if (w.vault_fresh_path.empty() || !w.km)
    return;
  const std::string h = std::to_string(tip);
  write_network_marker(w, w.vault_fresh_path, VFRS_MAGIC, std::vector<uint8_t>(h.begin(), h.end()));
}
void load_vault_fresh(WalletContext& w) {
  if (w.vault_fresh_path.empty() || !w.km)
    return;
  std::vector<uint8_t> raw;
  if (!specie::wallet::read_file(w.vault_fresh_path, raw))
    return;
  auto payload = read_network_marker(w, raw, VFRS_MAGIC);
  if (!payload) {
    wlog(LogLevel::Info, "unlock", "ignoring an unauthenticated or mis-domained vault.fresh (bad MAC or wrong magic)");
    return;
  }
  const std::string str(payload->begin(), payload->end());
  char* end = nullptr;
  const long long h = std::strtoll(str.c_str(), &end, 10);
  if (end == str.c_str() || h < 0)
    return;
  if (h > w.vault_sync_height)
    w.vault_sync_height = h;
}
void persist_fence_applied(WalletContext& w) {
  if (w.fence_applied_path.empty() || !w.km)
    return;
  write_network_marker(w, w.fence_applied_path, FENC_MAGIC, std::vector<uint8_t>{'1'});
}
bool backup_pending(const WalletContext& w) {
  if (w.backup_pending_path.empty() || !w.km)
    return false;
  std::vector<uint8_t> raw;
  if (!specie::wallet::read_file(w.backup_pending_path, raw) || raw.empty())
    return false;
  return marker_frame_read(raw, BKUP_MAGIC, marker_seed_for(w)).has_value();
}
void clear_backup_pending(const WalletContext& w) {
  if (w.backup_pending_path.empty())
    return;
  std::error_code ec;
  std::filesystem::remove(w.backup_pending_path, ec);
}

std::string restore_pending_path(const WalletContext& w) {
  return w.recovered_path.empty() ? std::string() : w.recovered_path + ".pending";
}
std::string created_pending_path(const WalletContext& w) {
  return w.origin_fresh_path.empty() ? std::string() : w.origin_fresh_path + ".pending";
}
static bool write_marker_under_seed(const WalletContext& w,
                                    const specie::wallet::Bip39Seed& seed,
                                    const std::string& p,
                                    const char magic[8],
                                    const char* what,
                                    std::string& err) {
  try {
    std::error_code ec;
    const std::filesystem::path scratch = std::filesystem::temp_directory_path(ec) /
                                          ("specie-walletd-creation-" + std::to_string(::getpid()) + "-" +
                                           std::to_string(std::chrono::steady_clock::now().time_since_epoch().count()));
    std::filesystem::create_directories(scratch, ec);
    struct Cleanup {
      std::filesystem::path d;
      ~Cleanup() {
        std::error_code e;
        std::filesystem::remove_all(d, e);
      }
    } _cl{scratch};
    auto tmp = specie::wallet::KeyManager::open(scratch.string(), seed, w.account);
    MarkerSeedFor seed_for = [&tmp](const specie::wallet::Path& q) { return tmp.derive_path_seed(q.change, q.index); };
    marker_frame_write(p, magic, std::vector<uint8_t>{'1'}, seed_for);
    return true;
  } catch (const std::exception& e) {
    err = std::string(what) + ": " + e.what();
    return false;
  }
}
bool declare_wallet_creation(const WalletContext& w, const specie::wallet::Bip39Seed& seed, std::string& err) {
  try {
    if (const auto dir = w.signing_installation(); !dir.empty())
      reserve_wallet_network(dir, seed, w.net);
  } catch (const std::exception& e) {
    err = e.what();
    return false;
  }
  const std::string p = created_pending_path(w);
  if (p.empty())
    return true;
  return write_marker_under_seed(w,
                                 seed,
                                 p,
                                 CRTD_MAGIC,
                                 "CREATION_INTENT_FAILED: could not record the wallet creation before sealing the seed",
                                 err);
}
bool declare_backup_pending(const WalletContext& w, const specie::wallet::Bip39Seed& seed, std::string& err) {
  if (w.backup_pending_path.empty())
    return true;
  return write_marker_under_seed(w,
                                 seed,
                                 w.backup_pending_path,
                                 BKUP_MAGIC,
                                 "BACKUP_INTENT_FAILED: could not record the pending backup before sealing the seed",
                                 err);
}

bool datadir_has_history_excluding_creation(const WalletContext& w) {
  auto present = [](const std::string& p) {
    std::error_code ec;
    return !p.empty() && std::filesystem::exists(p, ec);
  };
  return present(w.recovered_path) || present(restore_pending_path(w)) || present(w.highwater_path) ||
         present(w.binding_path) || present(w.used_path) || present(w.origin_fresh_path) ||
         present(w.fence_applied_path) || present(w.vault_synced_path);
}
bool datadir_has_history(const WalletContext& w) {
  std::error_code ec;
  return datadir_has_history_excluding_creation(w) ||
         (!created_pending_path(w).empty() && std::filesystem::exists(created_pending_path(w), ec));
}
bool datadir_in_creation_state(const WalletContext& w) {
  auto absent = [](const std::string& p) {
    if (p.empty())
      return true;
    struct stat st{};
    if (::lstat(p.c_str(), &st) == 0)
      return false;
    return errno == ENOENT;
  };
  auto dir_absent_or_empty = [](const std::string& p) {
    if (p.empty())
      return true;
    struct stat st{};
    if (::lstat(p.c_str(), &st) != 0)
      return errno == ENOENT;
    if (!S_ISDIR(st.st_mode))
      return false;
    std::error_code ec;
    auto it = std::filesystem::directory_iterator(p, ec);
    if (ec)
      return false;
    return it == std::filesystem::directory_iterator();
  };
  const std::string fp = w.keys_dir.empty() ? std::string{} : (std::filesystem::path(w.keys_dir) / "seed.fp").string();
  return absent(w.recovered_path) && absent(restore_pending_path(w)) && absent(w.origin_fresh_path) &&
         absent(w.highwater_path) && absent(w.binding_path) && absent(w.used_path) && absent(w.fence_applied_path) &&
         absent(w.vault_synced_path) && absent(w.vault_path) && absent(range_store_path(w)) &&
         absent(w.vault_path.empty() ? "" : w.vault_path + ".self") && absent(fp) && absent(w.history_path) &&
         dir_absent_or_empty(w.pending_dir);
}

void persist_origin_fresh(const WalletContext& w, bool first_keygen, bool creation_state) {
  if (w.origin_fresh_path.empty() || !w.km)
    return;
  if (w.recovered_height >= 0 || w.provenance_unknown)
    return;
  if (first_keygen) {
    std::vector<uint8_t> raw;
    if (!specie::wallet::read_file(created_pending_path(w), raw) || raw.empty() ||
        !marker_frame_read(raw, CRTD_MAGIC, marker_seed_for(w)))
      return;
    if (!creation_state)
      return;
  }
  std::vector<uint8_t> payload{'1'};
  payload.insert(payload.end(), w.highwater.last_scanned_hash.begin(), w.highwater.last_scanned_hash.end());
  write_network_marker(w, w.origin_fresh_path, FRSH_MAGIC, payload);
}
bool should_arm_unknown_provenance(bool provenance_unknown, int64_t recovered_height) {
  return provenance_unknown && recovered_height < 0;
}
namespace {

const char* const RECOVERY_WARNING =
    "RECOVERY_RISK (withheld-signature residual): one or more inputs predate this wallet's restore from a "
    "recovery phrase and are NOT cleared by a binding vault (Tier-2 restore). If you ever spent such a coin "
    "on a previous device and that spend did not confirm before you restored, re-spending it now supplies "
    "the second signature that completes a forgery — theft. No check proves safety: a withheld signature is "
    "not circulating, so its absence from mempools/history is not evidence of absence. Consolidating a "
    "suspect coin after the cool-down is a bounded race, not a safe operation — use a generous fee at low "
    "congestion, watch for a competing spend of the same input (its appearance CONFIRMS disclosure), and "
    "know that once your consolidation confirms to depth the withheld material dies permanently. Importing "
    "your binding vault (Tier-1) clears coins whose keys provably never signed. Coins received after the "
    "restore are unaffected. "
    "IMPORTANT — this all trusts your node's view of the chain: the fence, floor, and mempool checks come from "
    "one node, so if that node is not showing you the real chain, spending a pre-restore coin can reuse an "
    "already-consumed key. Before you arm a pre-restore spend on a high-value wallet, verify your node's chain "
    "independently (the Reserve Verification page, or a block explorer for your balance/history at a recent "
    "height). A wallet talking to your own trusted, fully-synced node is not exposed to this.";

int64_t current_tip(const WalletContext& w) {
  if (!w.chain)
    return -1;
  try {
    uint64_t c = w.chain->get_block_count();
    return c ? int64_t(c) - 1 : 0;
  } catch (...) {
    return -1;
  }
}

std::array<uint8_t, 32> seed_fingerprint(const Bip39Seed& seed) {
  std::vector<uint8_t> bytes{'S', 'P', 'C', 'S', 'E', 'E', 'D', 'F', 'P'};
  bytes.insert(bytes.end(), seed.begin(), seed.end());
  ScopeWipe wipe(bytes);
  return sha256(bytes);
}
std::string seed_fp_path(const WalletContext& w) {
  return w.keys_dir.empty() ? std::string{} : (sfs::path(w.keys_dir) / "seed.fp").string();
}
bool seed_fp_matches(const WalletContext& w, const Bip39Seed& seed) {
  std::vector<uint8_t> stored;
  if (!read_file(seed_fp_path(w), stored))
    return false;
  const auto current = seed_fingerprint(seed);
  if (stored.size() == current.size())
    return std::equal(stored.begin(), stored.end(), current.begin());
  if (stored.size() != 48)
    return false;
  // Older backends accepted different input domains. When the ABI cannot verify
  // a legacy fingerprint, restore still checks authenticated ranges and bindings.
  std::array<uint8_t, 48> a{}, b{}, legacy{};
  ScopeWipe wipe_a(a), wipe_b(b);
  std::copy_n(seed.begin(), 48, a.begin());
  std::copy_n(seed.begin() + 48, 16, b.begin());
  b[47] = 0x5D;
  return specie_hash_h2(a.data(), b.data(), legacy.data()) == SPECIE_SIG_VALID &&
         std::equal(stored.begin(), stored.end(), legacy.begin());
}

void record_vault_conflicts(WalletContext& w,
                            const std::vector<MergeConflict>& bindings,
                            const std::vector<RangeConflict>& ranges) {
  if (bindings.empty() && ranges.empty())
    return;
  std::set<uint32_t> branches;
  std::set<std::pair<uint32_t, uint32_t>> owners;
  for (const auto& conflict : ranges)
    branches.insert(conflict.change);
  for (const auto& conflict : bindings)
    owners.emplace(conflict.path.change, conflict.path.index);
  w.signer->freeze_conflicts(branches, owners);
}

uint64_t last_sequence(const WalletContext& w, const std::string& id) {
  const auto it = w.vault_sequences.find(id);
  return it == w.vault_sequences.end() ? 0 : it->second;
}

void remember_writer(WalletContext& w, const VaultContent& content) {
  if (content.writer && content.writer->sequence > last_sequence(w, content.writer->device_id)) {
    const auto path = range_store_path(w);
    if (path.empty())
      throw std::runtime_error("vault writer checkpoint has no durable path");
    auto next = w.vault_sequences;
    next[content.writer->device_id] = content.writer->sequence;
    write_range_state(w, next, w.vault_directory);
    w.vault_sequences = std::move(next);
  }
}

std::string vault_checkpoint_issue(const WalletContext& w, const VaultContent& content) {
  if (!content.writer)
    return "Legacy vault has no writer checkpoint.";
  const auto& writer = *content.writer;
  if (writer.device_id == w.device_id)
    return "This device wrote the vault.";
  if (writer.sequence <= last_sequence(w, writer.device_id))
    return "Vault writer sequence has already been seen or superseded.";
  try {
    if (!w.chain || !w.chain->node_network_synced())
      return "Wallet has no synced chain for verifying the vault scan checkpoint.";
    const uint64_t count = w.chain->get_block_count();
    if (!count || writer.scanned_height < 0 || uint64_t(writer.scanned_height) >= count ||
        (w.recovered_height >= 0 && uint64_t(w.recovered_height) >= count) ||
        count - 1 - uint64_t(writer.scanned_height) > FRESHNESS_WINDOW_W)
      return "Vault scan checkpoint is unavailable or outside the freshness window.";
    if (w.chain->get_block_hash(writer.scanned_height) != writer.scanned_hash)
      return "Vault scan checkpoint does not match the synced chain.";
  } catch (const std::exception&) {
    return "Wallet could not verify the vault scan checkpoint.";
  }
  return {};
}

std::vector<uint8_t> seal_writer_snapshot(WalletContext& w, VaultContent& content) {
  const auto last = last_sequence(w, w.device_id);
  if (last == UINT64_MAX)
    throw std::runtime_error("vault writer sequence exhausted");
  VaultWriter writer{w.device_id, last + 1};
  if (w.tracker && w.tracker->last_scanned() >= 0) {
    const auto height = w.tracker->last_scanned();
    if (auto hash = w.tracker->scanned_hash_at(height)) {
      writer.scanned_height = height;
      writer.scanned_hash = *hash;
    }
  }
  content.writer = writer;
  // Reserve the sequence durably before any bytes can leave this device.
  remember_writer(w, content);
  return Vault::seal(w.vault_key, content);
}

// A shared folder can contain several seeds, wallet accounts and writers.
std::string replica_prefix(const WalletContext& w) {
  std::vector<uint8_t> tag{'S', 'P', 'C', 'V', 'F', 'I', 'L', 'E', uint8_t(w.net)};
  wallet_mac_append(tag, marker_seed_for(w));
  return "vault-" + HexStr(std::span(tag).last(WALLET_MAC_LEN)) + "-";
}

sfs::path writer_replica(const WalletContext& w, const sfs::path& directory) {
  const auto& id = w.installation_device ? w.installation_device->id : w.device_id;
  if (id.empty())
    throw std::runtime_error("vault writer identity unavailable");
  const auto digest = sha256(reinterpret_cast<const uint8_t*>(id.data()), id.size());
  return directory / (replica_prefix(w) + HexStr(digest) + ".bin");
}

struct Replicas {
  std::vector<VaultContent> contents;
  bool own = false;
};

std::optional<VaultContent> read_vault_file(const sfs::path& file, const Seed& key, bool optional_foreign) {
  const auto type = sfs::symlink_status(file).type();
  if (type == sfs::file_type::not_found)
    return std::nullopt;
  std::vector<uint8_t> bytes;
  if (type != sfs::file_type::regular || read_file_status(file.string(), bytes) != ReadStatus::Ok)
    throw std::runtime_error("signing-range vault is unreadable: " + file.string());
  auto replica = Vault::open(key, bytes);
  if (!replica && !optional_foreign)
    throw std::runtime_error("signing-range vault is unreadable or unauthenticated: " + file.string());
  return replica;
}

Replicas read_replicas(const WalletContext& w, const sfs::path& own, bool include_legacy = false) {
  Replicas result;
  auto read = [&](const sfs::path& file, bool optional_foreign) {
    auto replica = read_vault_file(file, w.vault_key, optional_foreign);
    if (!replica)
      return false;
    result.contents.push_back(std::move(*replica));
    return true;
  };
  result.own = read(own, false);
  const auto dir = own.parent_path();
  const auto prefix = replica_prefix(w);
  std::vector<sfs::path> peers;
  for (const auto& entry : sfs::directory_iterator(dir)) {
    const auto name = entry.path().filename().string();
    if (entry.path() != own && name.starts_with(prefix) && name.ends_with(".bin") &&
        name.size() == prefix.size() + 64 + 4)
      peers.push_back(entry.path());
  }
  std::sort(peers.begin(), peers.end());
  for (const auto& peer : peers)
    read(peer, false);
  if (include_legacy && own.filename() != "vault.bin")
    read(dir / "vault.bin", true);
  return result;
}

void merge_replica(WalletContext& w, const VaultContent& disk, bool allow_checkpoint) {
  const bool verified = allow_checkpoint && vault_checkpoint_issue(w, disk).empty();
  VaultContent local;
  local.bindings = w.signer->bindings();
  local.ranges = w.ranges;
  std::vector<RangeConflict> range_conflicts;
  const auto conflicts = Vault::merge(local, disk, &range_conflicts);
  record_vault_conflicts(w, conflicts, range_conflicts);
  const auto added = w.signer->adopt_bindings(local.bindings);
  const bool ranges_changed = w.ranges.size() != local.ranges.size();
  if (ranges_changed) {
    w.ranges = std::move(local.ranges);
    store_ranges(w);
  }
  remember_writer(w, disk);
  if (!range_conflicts.empty() || !conflicts.empty())
    wlog(LogLevel::Info, "vault", "Conflicting vault claims or bindings found; affected branches or owners frozen");
  if (verified && w.recovered_height < 0 && !has_state_file(w.recovered_path) &&
      !has_state_file(restore_pending_path(w))) {
    store_vault_checkpoint(w, added || ranges_changed ? disk.writer->scanned_height : -1);
    w.vault_synced = true;
  }
}

// A sync client can deliver more than one authenticated version of a writer's file.
// Only the newest candidate can authorize recovery. Older records still participate in the union.
void load_replica_set(WalletContext& w, const Replicas& replicas) {
  VaultSequences latest;
  for (const auto& disk : replicas.contents)
    if (disk.writer) {
      auto& seq = latest[disk.writer->device_id];
      seq = std::max(seq, disk.writer->sequence);
    }
  for (const auto& disk : replicas.contents)
    merge_replica(w, disk, disk.writer && disk.writer->sequence == latest.at(disk.writer->device_id));
}

void refresh_signing_replicas(WalletContext& w) {
  if (!w.signer || !w.vault_replica_expected)
    return;
  const auto replicas = read_replicas(w, w.vault_path);
  if (!replicas.own)
    throw std::runtime_error("configured signing-range vault is missing: " + w.vault_path);
  load_replica_set(w, replicas);
}

std::vector<uint8_t> seal_vault_merged(WalletContext& w, const std::string& path, bool selecting = false) {
  auto replicas = read_replicas(w, path, selecting);
  if (selecting && path != w.vault_path && w.vault_replica_expected) {
    auto source = read_replicas(w, w.vault_path);
    if (!source.own)
      throw std::runtime_error("configured signing-range vault is missing: " + w.vault_path);
    for (auto& replica : source.contents)
      replicas.contents.push_back(std::move(replica));
  }
  if (path == w.vault_path && w.vault_replica_expected && !replicas.own)
    throw std::runtime_error("configured signing-range vault is missing: " + path);
  VaultContent content;
  for (const auto& replica : replicas.contents) {
    merge_replica(w, replica, false);
    content.pending_allocs.insert(content.pending_allocs.end(),
                                  replica.pending_allocs.begin(),
                                  replica.pending_allocs.end());
  }
  std::sort(content.pending_allocs.begin(), content.pending_allocs.end());
  content.pending_allocs.erase(std::unique(content.pending_allocs.begin(), content.pending_allocs.end()),
                               content.pending_allocs.end());
  content.bindings = w.signer->bindings();
  content.ranges = w.ranges;
  return seal_writer_snapshot(w, content);
}

void freeze_on_conflicts(WalletContext& w, const std::vector<specie::wallet::RangeConflict>& rconf, const char* where) {
  for (const auto& c : rconf) {
    wlog(LogLevel::Info,
         "vault",
         std::string("*** LEAF-RANGE CONFLICT *** (") + where + ") branch " + std::to_string(c.change) + ": " +
             c.device_a + " and " + c.device_b +
             " claim overlapping intervals — signing on this branch is "
             "FROZEN; reuse may already have occurred");
    w.frozen_branches.insert(c.change);
  }
}
bool ensure_device_enrolled(WalletContext& w, bool previously_enrolled) {
  using specie::wallet::LeafRange;
  using specie::wallet::RangeRecord;
  const std::set<uint32_t> frozen = frozen_branches_of(w);
  if (!frozen.empty()) {
    std::string br;
    for (uint32_t b : frozen)
      br += (br.empty() ? "" : ",") + std::to_string(b);
    wlog(
        LogLevel::Info,
        "vault",
        "*** BRANCH FROZEN *** branch(es) " + br +
            " carry overlapping leaf-range claims — signing there is frozen "
            "and this device will NOT self-enrol: a frozen branch is not an un-enrolled one. Resolve the conflict from "
            "the enrolled devices; do NOT restore the seed and sign.");
    return false;
  }
  auto held = [&](uint32_t br) {
    for (const auto& r : w.ranges)
      if (r.change == br && r.device_id == w.device_id)
        return true;
    return false;
  };
  const bool have_both = held(0) && held(1);
  if (have_both)
    return true;
  if (!w.ranges.empty()) {
    wlog(LogLevel::Info,
         "vault",
         "*** NOT ENROLLED *** this device holds no leaf range for every branch, and other devices "
         "are enrolled — refusing to sign under an unassigned range (wr:multidevice). Enrol this "
         "device from an enrolled one; do NOT restore the seed and sign.");
    return false;
  }
  if (previously_enrolled)
    throw std::runtime_error("missing recorded signing ranges for an existing wallet");
  for (uint32_t branch = 0; branch < 2; ++branch)
    for (const uint32_t index : w.km->allocated_indices(branch))
      if (w.km->tree_for(branch, index).cursor() != 0)
        throw std::runtime_error("missing recorded signing ranges for an existing signing tree");
  wlog(LogLevel::Info,
       "vault",
       "*** WHOLE-TREE SELF-ENROL *** device " + w.device_id +
           " is claiming the ENTIRE leaf tree "
           "([0, 2^H) on both branches) — no other device's range was visible. This is SAFE ONLY if this is the "
           "only device holding this seed. If you also loaded this recovery phrase on another device, STOP: "
           "enrol this device from that one (or import its vault) instead — concurrent signing would disclose keys.");
  for (uint32_t br = 0; br <= 1; br++)
    w.ranges.push_back(RangeRecord{w.device_id, br, LeafRange{0, specie::wallet::LEAF_CAPACITY}});
  store_ranges(w);
  autosave_vault(w, false, true);
  return true;
}
}

namespace {

std::vector<std::pair<std::string, std::string>> detect_cloud_dirs() {
  std::vector<std::pair<std::string, std::string>> out;
  const char* home = std::getenv("HOME");
  if (!home)
    return out;
  const std::filesystem::path h(home);
  std::error_code ec;
  auto add_if = [&](const std::string& label, const std::filesystem::path& p) {
    if (std::filesystem::is_directory(p, ec))
      out.emplace_back(label, p.string());
  };
  add_if("iCloud Drive", h / "Library/Mobile Documents/com~apple~CloudDocs");
  const std::filesystem::path cs = h / "Library/CloudStorage";
  if (std::filesystem::is_directory(cs, ec)) {
    for (const auto& e : std::filesystem::directory_iterator(cs, ec)) {
      if (ec)
        break;
      const std::string n = e.path().filename().string();
      std::string label;
      if (n.rfind("GoogleDrive-", 0) == 0)
        label = "Google Drive";
      else if (n.rfind("Dropbox", 0) == 0)
        label = "Dropbox";
      else if (n.rfind("OneDrive", 0) == 0)
        label = "OneDrive";
      if (!label.empty() && std::filesystem::is_directory(e.path(), ec))
        out.emplace_back(label, e.path().string());
    }
  }
  add_if("Dropbox", h / "Dropbox");
  add_if("Google Drive", h / "Google Drive");
  return out;
}

std::string hex(const uint8_t* p, size_t n) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (size_t i = 0; i < n; i++) {
    s += d[p[i] >> 4];
    s += d[p[i] & 15];
  }
  return s;
}
template <size_t N> std::string hexa(const std::array<uint8_t, N>& a) {
  return hex(a.data(), N);
}

std::set<std::string> settled_spend_txids(WalletContext& w, uint64_t tip) {
  std::set<std::string> out;
  if (!w.signer || !w.tracker)
    return out;
  std::map<Hash, std::vector<Coin>> by_commit;
  for (const auto& c : w.tracker->coins())
    by_commit[c.commitment].push_back(c);
  std::set<std::string> seen;
  for (const auto& [path, b] : w.signer->bindings()) {
    (void)path;
    const std::string txid = hexa(b.dig);
    if (!seen.insert(txid).second)
      continue;
    const ReplayBlob& rb = b.replay;
    if ((rb.version != 1 && rb.version != 2) || rb.inputs.empty())
      continue;
    bool all_deep = true;
    for (const auto& cin : rb.inputs) {
      auto it = by_commit.find(cin);
      if (it == by_commit.end() || !std::all_of(it->second.begin(), it->second.end(), [&](const Coin& c) {
            return c.spent && tip >= c.spent_height && tip - c.spent_height >= CONFIRM_DEPTH_D;
          })) {
        all_deep = false;
        break;
      }
    }
    if (all_deep)
      out.insert(txid);
  }
  return out;
}

std::string units_to_coins(uint64_t units) {
  uint64_t whole = units / uint64_t(UNITS_PER_COIN);
  uint64_t frac = units % uint64_t(UNITS_PER_COIN);
  std::string s = std::to_string(whole);
  if (!frac)
    return s;
  std::string f = std::to_string(frac);
  f = std::string(6 - f.size(), '0') + f;
  while (!f.empty() && f.back() == '0')
    f.pop_back();
  return s + "." + f;
}

}

std::set<std::string> settled_spend_txids_for_test(WalletContext& w, uint64_t tip) {
  return settled_spend_txids(w, tip);
}

std::map<std::string, PaymentStatus> outbound_payment_statuses(
    WalletContext& w,
    uint64_t tip,
    const std::optional<std::set<std::string>>& mempool_txids) {
  std::map<std::string, PaymentStatus> out;
  if (!w.signer || !w.tracker)
    return out;
  std::map<Hash, std::vector<Coin>> by_commit;
  for (const auto& c : w.tracker->coins())
    by_commit[c.commitment].push_back(c);
  std::set<std::string> wires;
  for (const auto& [txid, wire] : load_pending_wires(w)) {
    (void)wire;
    wires.insert(txid);
  }
  std::set<std::string> seen;
  for (const auto& [path, b] : w.signer->bindings()) {
    (void)path;
    const std::string txid = hexa(b.dig);
    if (!seen.insert(txid).second)
      continue;
    const ReplayBlob& rb = b.replay;
    PaymentStatus ps;
    ps.expiry_height = rb.expiry_height;
    if ((rb.version != 1 && rb.version != 2) || rb.inputs.empty()) {
      ps.status = "unknown";
      out[txid] = ps;
      continue;
    }
    bool by_this = false, by_other = false;
    uint64_t h = 0;
    for (const auto& cin : rb.inputs) {
      auto it = by_commit.find(cin);
      if (it == by_commit.end())
        continue;
      for (const Coin& coin : it->second) {
        if (!coin.spent)
          continue;
        if (hexa(coin.spent_txid) == txid) {
          by_this = true;
          h = h ? std::min(h, coin.spent_height) : coin.spent_height;
        } else if (w.tracker->live_count(cin) == 0) {
          by_other = true;
        }
      }
    }
    if (by_this) {
      ps.height = h;
      ps.depth = tip >= h ? tip - h : 0;
      ps.status = (tip >= h + CONFIRM_DEPTH_D) ? "settled" : "confirming";
    } else if (by_other) {
      ps.status = "replaced";
    } else if (rb.expiry_height != 0 && tip >= rb.expiry_height) {
      ps.status = "expired";
      ps.release_height = rb.expiry_height + EXPIRY_RELEASE_MARGIN_BLOCKS;
    } else {
      if (mempool_txids) {
        ps.in_mempool = mempool_txids->count(txid) ? 1 : 0;
        ps.status = ps.in_mempool ? "pending" : "dropped";
      } else {
        ps.in_mempool = -1;
        ps.status = "pending";
      }
      ps.resendable = wires.count(txid) || std::all_of(rb.inputs.begin(), rb.inputs.end(), [&](const Hash& input) {
                        return by_commit.count(input) != 0;
                      });
    }
    out[txid] = ps;
  }
  return out;
}

size_t release_expired_freezes(WalletContext& w, uint64_t tip) {
  if (!w.signer || !w.tracker)
    return 0;
  std::map<Hash, uint64_t> latest_expiry;
  std::set<Hash> unprovable;
  std::set<std::string> dead_txids;
  for (const auto& [path, b] : w.signer->bindings()) {
    (void)path;
    const ReplayBlob& rb = b.replay;
    for (const auto& cin : rb.inputs) {
      if (rb.expiry_height == 0)
        unprovable.insert(cin);
      else {
        auto& e = latest_expiry[cin];
        if (rb.expiry_height > e)
          e = rb.expiry_height;
      }
    }
    if (binding_expired(rb, tip))
      dead_txids.insert(hexa(b.dig));
  }
  std::map<Hash, bool> spent_of;
  for (const auto& c : w.tracker->coins())
    spent_of[c.commitment] = c.spent;
  std::vector<Hash> release;
  auto consider = [&](const Hash& c) {
    auto it = latest_expiry.find(c);
    if (it == latest_expiry.end() || unprovable.count(c))
      return;
    if (tip < it->second + EXPIRY_RELEASE_MARGIN_BLOCKS)
      return;
    auto k = spent_of.find(c);
    if (k == spent_of.end() || k->second)
      return;
    release.push_back(c);
  };
  for (const auto& c : w.used_coins)
    consider(c);
  for (const auto& c : w.pending_spends)
    if (!w.used_coins.count(c))
      consider(c);
  for (const auto& txid : dead_txids)
    prune_wire(w, txid);
  if (release.empty())
    return 0;
  for (const auto& c : release) {
    w.used_coins.erase(c);
    w.pending_spends.erase(c);
  }
  persist_used(w);
  wlog(LogLevel::Info,
       "expiry",
       "released " + std::to_string(release.size()) +
           " frozen input(s) whose spend expired >= " + std::to_string(EXPIRY_RELEASE_MARGIN_BLOCKS) +
           " blocks below the synced tip " + std::to_string(tip) + " — re-spendable under a fresh leaf");
  return release.size();
}

uint64_t coins_to_units(const std::string& s) {
  auto all_digits = [](const std::string& t) {
    return !t.empty() && t.find_first_not_of("0123456789") == std::string::npos;
  };
  const auto dot = s.find('.');
  const std::string whole = s.substr(0, dot);
  const std::string frac_raw = (dot == std::string::npos) ? std::string() : s.substr(dot + 1);
  if (!all_digits(whole) || (dot != std::string::npos && !all_digits(frac_raw)))
    throw JSONRPCError(RPC_INVALID_PARAMETER, "AMOUNT_MALFORMED: expected a non-negative decimal (e.g. \"12.5\")");
  uint64_t whole_v = 0;
  for (char c : whole) {
    if (whole_v > (UINT64_MAX - uint64_t(c - '0')) / 10)
      throw JSONRPCError(RPC_INVALID_PARAMETER, "AMOUNT_TOO_LARGE: whole part overflows u64");
    whole_v = whole_v * 10 + uint64_t(c - '0');
  }
  if (whole_v > UINT64_MAX / uint64_t(UNITS_PER_COIN))
    throw JSONRPCError(RPC_INVALID_PARAMETER, "AMOUNT_TOO_LARGE: overflows u64 units");
  uint64_t units = whole_v * uint64_t(UNITS_PER_COIN);
  if (dot != std::string::npos) {
    if (frac_raw.size() > 6)
      throw JSONRPCError(RPC_INVALID_PARAMETER,
                         "AMOUNT_TOO_PRECISE: at most 6 fractional digits (micro-unit precision)");
    std::string frac = frac_raw;
    frac.resize(6, '0');
    const uint64_t frac_v = uint64_t(std::strtoull(frac.c_str(), nullptr, 10));
    if (units > UINT64_MAX - frac_v)
      throw JSONRPCError(RPC_INVALID_PARAMETER, "AMOUNT_TOO_LARGE: overflows u64 units");
    units += frac_v;
  }
  return units;
}

namespace {

RPCMethod getinfo() {
  return RPCMethod{
      "getinfo",
      "Wallet + node summary.\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::STR, "network", "the HRP/network"},
              {RPCResult::Type::NUM, "tip", "node tip height"},
              {RPCResult::Type::BOOL,
               "backup_pending",
               "true while the recovery-phrase backup has not been confirmed (createwallet sets it; markbackupdone clears it)"},
              {RPCResult::Type::NUM, "scanned_height", "height the wallet's body scan has reached (catch-up progress)"},
              {RPCResult::Type::BOOL,
               "syncing",
               "true while scanned_height < tip: signing is refused (WALLET_SYNCING) until the daemon's sync tick catches up"},
              {RPCResult::Type::BOOL,
               "chain_check_pending",
               "the loaded chain record has not been verified against the node yet (signing refuses CHAIN_CHECK_PENDING)"},
              {RPCResult::Type::NUM,
               "duplicate_commitments",
               "commitments that received MORE than one on-chain payment (an invoice paid twice); each live slot contributes to the balance"},
              {RPCResult::Type::BOOL,
               "chain_diverged",
               "the node is on a different chain than the record (signing refuses NODE_FORKED)"},
              {RPCResult::Type::OBJ,
               "node",
               "the node's self-reported posture — what every confirmation rests on (the wallet verifies no PoW)",
               {
                   {RPCResult::Type::STR, "endpoint", ""},
                   {RPCResult::Type::BOOL, "loopback", "endpoint host is local"},
                   {RPCResult::Type::BOOL,
                    "known",
                    "false if the node could not be interrogated (fields below meaningless)"},
                   {RPCResult::Type::BOOL, "ibd", "initialblockdownload"},
                   {RPCResult::Type::NUM, "blocks", ""},
                   {RPCResult::Type::NUM, "headers", ""},
                   {RPCResult::Type::NUM, "connections", ""},
                   {RPCResult::Type::NUM, "min_peers", "the sign gate's connection floor"},
                   {RPCResult::Type::BOOL,
                    "network_synced",
                    "the sign gate's verdict: !ibd && blocks==headers && connections>=min_peers"},
                   {RPCResult::Type::STR, "trust", "the trust note to show beside balances and invoices"},
               }},
              {RPCResult::Type::STR, "backend", "walletd"},
              {RPCResult::Type::BOOL, "recovery_scan_pending", "a verified recovery scan is required before signing"},
          }},
      RPCExamples{HelpExampleCli("getinfo", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        UniValue r(UniValue::VOBJ);
        r.pushKV("network", std::string(hrp_for(w.net)));
        r.pushKV("node_endpoint", w.node_endpoint);
        r.pushKV("locked", w.km == nullptr);
        r.pushKV("lockable", !w.seed_path.empty());
        r.pushKV("needs_setup", w.km == nullptr && !w.seed_path.empty() && !std::filesystem::exists(w.seed_path));
        const uint64_t count = w.chain->get_block_count();
        const uint64_t node_tip = count > 0 ? count - 1 : 0;
        r.pushKV("tip", int64_t(node_tip));
        r.pushKV("backup_pending", backup_pending(w));
        r.pushKV("scanned_height", int64_t(w.highwater.last_scanned_height));
        r.pushKV("syncing", w.highwater.last_scanned_height < node_tip);
        r.pushKV("chain_check_pending", w.chain_check_pending);
        if (w.tracker)
          r.pushKV("duplicate_commitments", int64_t(w.tracker->duplicate_commitments()));
        r.pushKV("chain_diverged", w.chain_diverged);
        {
          const specie::wallet::NodeStatus st = w.chain->node_status();
          const std::string host = w.node_endpoint.substr(0, w.node_endpoint.find(':'));
          UniValue n(UniValue::VOBJ);
          n.pushKV("endpoint", w.node_endpoint);
          n.pushKV("loopback", is_loopback_host(host));
          n.pushKV("known", st.known);
          n.pushKV("ibd", st.ibd);
          n.pushKV("blocks", st.blocks);
          n.pushKV("headers", st.headers);
          n.pushKV("connections", st.connections);
          n.pushKV("min_peers", int64_t(w.min_peers));
          n.pushKV("network_synced",
                   st.known && w.min_peers >= 0 &&
                       specie::wallet::node_sync_ok(st.ibd, st.blocks, st.headers, st.connections, w.min_peers));
          n.pushKV("chain", st.chain);
          n.pushKV("expected_chain", std::string(specie::walletd::node_chain_name(w.net)));
          n.pushKV("chain_mismatch", st.known && st.chain != specie::walletd::node_chain_name(w.net));
          n.pushKV("trust", NODE_TRUST_NOTE);
          r.pushKV("node", n);
        }
        r.pushKV("backend", "walletd");
        r.pushKV("recovery_scan_pending",
                 w.provenance_unknown || (w.recovered_height >= 0 && !w.restore_fence_applied));
        r.pushKV("restore_tier", int64_t(restore_tier(w)));
        r.pushKV("vault_synced", w.vault_synced);
        r.pushKV("vault_sync_height", int64_t(w.vault_sync_height));
        return r;
      }};
}

RPCMethod enroldevice() {
  return RPCMethod{
      "enroldevice",
      "Grant a SECOND device a disjoint slice of this wallet's leaf ranges (wallet spec wr:multidevice).\n"
      "One seed on two devices is safe only when each holds its own disjoint leaf range: without it both\n"
      "pick the same next leaf, sign two different messages under it, and — because the XMSS auth path is\n"
      "public — forfeit EVERY coin at that address. A device that was never enrolled refuses to sign\n"
      "rather than defaulting to the whole tree, so run this BEFORE restoring the seed elsewhere.\n"
      "The slice is carved from the TOP of this device's effective range (farthest from its cursor); the\n"
      "grantee's record is added and replicated through the vault (records are write-once: this device's own\n"
      "record is not rewritten — its effective interval shrinks by the slice).\n",
      {
          {"device_id",
           RPCArg::Type::STR,
           RPCArg::Optional::NO,
           "the new device ID reported by importmnemonic or unlock"},
          {"leaves", RPCArg::Type::NUM, RPCArg::Default{16384}, "leaves to grant per branch"},
      },
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR, "device_id", "the enrolled device"},
                    {RPCResult::Type::ARR,
                     "granted",
                     "the intervals now held by that device",
                     {
                         {RPCResult::Type::OBJ,
                          "",
                          "",
                          {
                              {RPCResult::Type::NUM, "branch", "0 = receive, 1 = internal/change"},
                              {RPCResult::Type::NUM, "lo", "first leaf granted"},
                              {RPCResult::Type::NUM, "hi", "one past the last leaf granted"},
                          }},
                     }},
                    {RPCResult::Type::STR, "note", "how to complete the enrolment"},
                }},
      RPCExamples{HelpExampleCli("enroldevice", "\"a1b2c3...\" 16384")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        if (!w.km || !w.signer)
          throw JSONRPCError(RPC_WALLET_ERROR, "wallet not ready");
        const std::string peer = req.params[0].get_str();
        const uint64_t leaves =
            req.params.size() > 1 && !req.params[1].isNull() ? uint64_t(req.params[1].getInt<int64_t>()) : 16384;
        const std::vector<specie::wallet::RangeGrant> grants = enroll_device(w, peer, leaves);
        UniValue arr(UniValue::VARR);
        for (const auto& g : grants) {
          UniValue o(UniValue::VOBJ);
          o.pushKV("branch", int64_t(g.grantee.change));
          o.pushKV("lo", int64_t(g.grantee.range.lo));
          o.pushKV("hi", int64_t(g.grantee.range.hi));
          arr.push_back(o);
        }
        UniValue r(UniValue::VOBJ);
        r.pushKV("device_id", peer);
        r.pushKV("granted", arr);
        r.pushKV("note", "copy the vault replica to the new device; it refuses to sign until it sees this grant");
        return r;
      }};
}

// Seed-only recovery stops at the first receive index without an on-chain output (wr:gap).
OwnerRoot receive_address(WalletContext& w, bool request_rotation = false) {
  auto require_receipt = [&] {
    if (!w.chain || !w.tracker || !w.chain->node_network_synced())
      throw JSONRPCError(RPC_WALLET_ERROR, "NODE_NOT_SYNCED: connect to a synced node before rotating the address.");
    const auto status = w.chain->node_status();
    if (status.known && status.chain != node_chain_name(w.net))
      throw JSONRPCError(RPC_WALLET_ERROR, "NODE_CHAIN_MISMATCH: connect to the wallet's network before rotating.");
    const auto owner = w.km->active_root();
    w.tracker->sync(*w.chain, SYNC_CHUNK_BLOCKS, std::chrono::steady_clock::now() + SYNC_WALL_BUDGET);
    const auto count = w.tracker->last_node_count();
    if (w.tracker->has_chain_receipt(owner, *w.chain))
      return;
    if (count && w.tracker->last_scanned() < int64_t(count - 1))
      throw JSONRPCError(RPC_WALLET_ERROR, "WALLET_SYNCING: retry address rotation after the wallet scan catches up.");
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "ADDRESS_NOT_RECEIVED: wait for a payment to the current address to appear on chain "
                       "before requesting a new address.");
  };
  const auto owner = w.km->active_receive_address(require_receipt, request_rotation);
  if (w.tracker)
    w.tracker->watch_owner(owner);
  return owner;
}

RPCMethod getnewaddress() {
  return RPCMethod{
      "getnewaddress",
      "Return this wallet's active receiving address. Under XMSS the address is a TREE (2^16 one-time\n"
      "leaves), so it is STATIC and safe to reuse: every spend consumes a fresh leaf, and the same\n"
      "address may receive any number of payments. When an address has spent down into its terminal\n"
      "reserve it is RETIRED after an on-chain receipt and a fresh tree takes over (wr:exhaust, wr:gap).\n",
      {},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR, "address", "the wallet's bech32m receiving address (stable until retired)"},
                    {RPCResult::Type::NUM, "address_index", "the active address index (advances on retirement)"},
                }},
      RPCExamples{HelpExampleCli("getnewaddress", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        const OwnerRoot owner = receive_address(w);
        UniValue r(UniValue::VOBJ);
        r.pushKV("address", encode_address(w.net, owner));
        r.pushKV("address_index", int64_t(w.km->active_index()));
        r.pushKV("owner_root_hex", hexa(owner));
        r.pushKV("reusable", true);
        return r;
      }};
}

RPCMethod rotateaddress() {
  return RPCMethod{"rotateaddress",
                   "Return a new receiving address once the current address has received a payment on chain.\n"
                   "A spent payment counts. Until then, keep using the current address so recovery from the\n"
                   "mnemonic can discover each successive receiving address.\n",
                   {},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::STR, "address", "the new bech32m receiving address"},
                                 {RPCResult::Type::NUM, "address_index", "the new active address index"},
                                 {RPCResult::Type::STR, "owner_root_hex", "the new owner root (96 hex, width-24)"},
                             }},
                   RPCExamples{HelpExampleCli("rotateaddress", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     require_keys(w);
                     const OwnerRoot owner = receive_address(w, true);
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("address", encode_address(w.net, owner));
                     r.pushKV("address_index", int64_t(w.km->active_index()));
                     r.pushKV("owner_root_hex", hexa(owner));
                     return r;
                   }};
}

RPCMethod getaddress() {
  return RPCMethod{
      "getaddress",
      "Display the active receiving address and its local signing-key reserve status.\n"
      "This lookup works offline and leaves the active address index unchanged.\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::STR, "address", "bech32m address"},
              {RPCResult::Type::NUM, "address_index", "the active root's index"},
              {RPCResult::Type::STR, "owner_root_hex", "the active owner root in hex"},
              {RPCResult::Type::BOOL, "at_reserve", "true when the local tree has reached its signing-key reserve"},
          }},
      RPCExamples{HelpExampleCli("getaddress", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_unlocked(w);
        if (!w.km->has_root(w.km->active_index()))
          throw JSONRPCError(RPC_INVALID_REQUEST, "no active address; run keygen");
        const OwnerRoot owner = w.km->active_root();
        UniValue r(UniValue::VOBJ);
        r.pushKV("address", encode_address(w.net, owner));
        r.pushKV("address_index", int64_t(w.km->active_index()));
        r.pushKV("owner_root_hex", hexa(owner));
        r.pushKV("at_reserve", w.km->active_receive_at_reserve());
        return r;
      }};
}

RPCMethod getbalance() {
  return RPCMethod{
      "getbalance",
      "Available + maturing balance (syncs the coin tracker first). available_units excludes\n"
      "every coin the send path cannot select: in-flight (broadcast, unconfirmed), frozen/used\n"
      "or replay-bound, AND coins still settling after a wallet restore — it is summed over the\n"
      "exact safe pool, so it matches what the send path can actually select.\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::NUM,
               "confirmed_units",
               "legacy: all mature coins minus in-flight (over-claims; use available_units)"},
              {RPCResult::Type::NUM,
               "available_units",
               "spendable NOW: mature, >= depth D, not settling, not in-flight/used/replay-bound"},
              {RPCResult::Type::NUM, "unlocking_units", "confirmed but < depth D deep (change lock-up), in units"},
              {RPCResult::Type::NUM, "settling_units", "mature coins held by the post-restore anti-rollback cool-down"},
              {RPCResult::Type::NUM,
               "settling_blocks_left",
               "blocks until the settling coins clear (present iff settling_units > 0)"},
              {RPCResult::Type::NUM, "pending_out_units", "value committed to unconfirmed outgoing txs"},
              {RPCResult::Type::NUM, "immature_units", "maturing coinbase, in units"},
              {RPCResult::Type::NUM, "tip", "tip height scanned to"},
          }},
      RPCExamples{HelpExampleCli("getbalance", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_unlocked(w);
        const uint64_t tip = sync_logged(w);
        const auto b = w.tracker->balance(tip);
        uint64_t pending_out = 0;
        if (!w.pending_spends.empty())
          for (const auto& c : w.tracker->coins())
            if (!c.spent && w.pending_spends.count(c.commitment))
              pending_out += c.amount;
        const uint64_t avail = b.confirmed > pending_out ? b.confirmed - pending_out : 0;
        const auto spendable_set = w.tracker->spendable(tip);
        const auto sp = split_spendable(w, spendable_set, tip);
        const uint64_t spend_total = sp.spendable, settling_total = sp.settling;
        std::vector<Coin> safe = spendable_set;
        safe.erase(std::remove_if(safe.begin(), safe.end(), [&](const Coin& c) { return coin_quarantined(w, c, tip); }),
                   safe.end());
        safe = exclude_pending(safe, w);
        uint64_t available_now = 0;
        for (const auto& c : safe)
          available_now += c.amount;
        const uint64_t unlocking = b.confirmed > spend_total ? b.confirmed - spend_total : 0;
        int64_t soonest = -1;
        for (const auto& c : w.tracker->coins()) {
          if (c.spent || c.coinbase || c.height > tip)
            continue;
          const int64_t depth = int64_t(tip) - int64_t(c.height);
          if (depth >= 0 && depth < int64_t(CONFIRM_DEPTH_D)) {
            const int64_t rem = int64_t(CONFIRM_DEPTH_D) - depth;
            if (soonest < 0 || rem < soonest)
              soonest = rem;
          }
        }
        UniValue r(UniValue::VOBJ);
        r.pushKV("confirmed_units", int64_t(avail));
        r.pushKV("confirmed", units_to_coins(avail));
        r.pushKV("available_units", int64_t(available_now));
        r.pushKV("unlocking_units", int64_t(unlocking));
        if (soonest >= 0)
          r.pushKV("unlocking_soonest_blocks", soonest);
        r.pushKV("settling_units", int64_t(settling_total));
        if (settling_total > 0 && w.recovered_height >= 0)
          r.pushKV("settling_blocks_left", int64_t(settle_blocks_left(w, tip)));
        r.pushKV("pending_out_units", int64_t(pending_out));
        r.pushKV("immature_units", int64_t(b.immature));
        r.pushKV("tip", int64_t(tip));
        return r;
      }};
}

// A recovery fence covers the history of the wallet's network through a synced tip.
static void require_recovery_node(WalletContext& w) {
  if (!w.chain || !w.chain->node_network_synced())
    throw JSONRPCError(RPC_WALLET_ERROR, "NODE_NOT_SYNCED: wait for node sync before restoring the wallet.");
  const auto status = w.chain->node_status();
  if (status.known && status.chain != node_chain_name(w.net))
    throw JSONRPCError(RPC_WALLET_ERROR, "NODE_CHAIN_MISMATCH: recovery requires the wallet's network.");
}

static Hash synced_recovery_tip(WalletContext& w) {
  require_recovery_node(w);
  const uint64_t count = w.chain->get_block_count();
  if (!count)
    throw JSONRPCError(RPC_WALLET_ERROR, "RESTORE_UNFENCED: recovery requires block history from genesis.");
  return w.chain->get_block_hash(count - 1);
}

UniValue scan_wallet(WalletContext& w, bool is_restore) {
  const Hash start_hash = is_restore ? synced_recovery_tip(w) : Hash{};
  specie::wallet::ScanRecoveryView view(*w.chain);
  const uint64_t tip = view.tip_height();
  if (is_restore && view.tip_hash() != start_hash)
    throw JSONRPCError(RPC_WALLET_ERROR, "RESTORE_TIP_CHANGED: retry the recovery scan at the new tip.");
  specie::wallet::RecoveryResult rr = w.km->recover_against(view, specie::wallet::g_coinbase_maturity);
  if (is_restore && !rr.unfenced_spent.empty())
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "RESTORE_UNFENCED: the node did not report a leaf_index for a spend of an address this "
                       "wallet owns (a node bug, a pruned node, or an eclipse), so its one-time-key cursor cannot "
                       "be safely fenced. Refusing to enable signing — a cursor left at 0 would re-sign "
                       "already-used leaves and DISCLOSE the key. Point the wallet at a fully-synced, non-pruned "
                       "node and rescan again.");
  bool whole_tree_owned = true;
  for (const auto& rec : w.ranges) {
    if (rec.device_id != w.device_id || rec.range.lo != 0 || rec.range.hi != specie::wallet::LEAF_CAPACITY) {
      whole_tree_owned = false;
      break;
    }
  }
  // On a first vault-less (Tier-2) single-device restore, jump every touched address past
  // leaves that may have signed expired unconfirmed or unbroadcast transactions.
  if (is_restore && !w.vault_synced && (!w.restore_fence_applied || w.provenance_unknown) && whole_tree_owned) {
    size_t strided = 0;
    for (uint32_t change = 0; change <= 1; ++change) {
      const auto it = rr.highest_index.find({w.account, change});
      if (it == rr.highest_index.end())
        continue;
      for (uint32_t idx = 0; idx <= it->second; ++idx) {
        const specie::wallet::FenceKey fk{w.account, change, idx};
        const auto fit = rr.leaf_fence.find(fk);
        const uint64_t base = fit == rr.leaf_fence.end() ? 0 : fit->second;
        rr.leaf_fence[fk] = specie::wallet::tier2_restore_leaf_fence(base);
        ++strided;
      }
    }
    if (strided > 0)
      wlog(LogLevel::Info,
           "rescan",
           "Tier-2 vault-less restore: applied leaf safety stride (+" +
               std::to_string(specie::wallet::TIER2_RESTORE_LEAF_STRIDE) + ") to " + std::to_string(strided) +
               " touched address(es)");
  }
  auto scanned = *w.tracker;
  for (const auto& owner : w.km->all_roots())
    scanned.watch_owner(owner);
  for (const auto& coin : rr.spendable)
    scanned.watch_owner(coin.owner);
  if (!whole_tree_owned)
    for (const auto& [key, fence] : rr.leaf_fence)
      scanned.watch_owner(w.km->tree_for(key.change, key.index).root());
  scanned.rescan_through(*w.chain, tip);
  const Hash active_hash = is_restore ? synced_recovery_tip(w) : w.chain->get_block_hash(tip);
  if (scanned.scanned_hash_at(tip) != view.tip_hash() || active_hash != view.tip_hash())
    throw JSONRPCError(RPC_WALLET_ERROR, "RESTORE_TIP_CHANGED: retry the recovery scan at the new tip.");
  if (tip < w.highwater.last_scanned_height)
    throw JSONRPCError(RPC_WALLET_ERROR, "NODE_BEHIND: rescan did not reach the saved wallet checkpoint.");
  HighWater next = w.highwater;
  raise_observed_floors(w, scanned, next);
  for (auto& [key, fence] : rr.leaf_fence) {
    if (!whole_tree_owned) {
      const auto& owner = w.km->tree_for(key.change, key.index).root();
      fence = scanned.observed_leaf_floor(owner, effective_ranges(w.ranges, w.device_id, key.change));
    }
    next.raise(key.change, key.index, fence);
  }
  next.last_scanned_height = tip;
  next.last_scanned_hash = view.tip_hash();
  try {
    checkpoint_highwater(w, std::move(next));
    w.km->adopt_recovered(rr);
  } catch (...) {
    wallet_lock(w);
    throw;
  }
  *w.tracker = std::move(scanned);
  w.chain_diverged = false;
  w.chain_check_pending = false;
  if (is_restore) {
    if (!w.restore_fence_applied || w.recovered_height < 0) {
      w.recovered_height = std::max(w.recovered_height, int64_t(tip));
      persist_recovered(w);
      persist_fence_applied(w);
      w.restore_fence_applied = true;
      w.provenance_unknown = false;
    }
    wlog(LogLevel::Info,
         "rescan",
         "restore marker armed at height " + std::to_string(w.recovered_height) +
             " — spends of pre-restore coins will warn");
  }
  auto hi = [&](uint32_t change) -> int64_t {
    auto it = rr.highest_index.find({w.account, change});
    return it == rr.highest_index.end() ? -1 : int64_t(it->second);
  };
  UniValue r(UniValue::VOBJ);
  r.pushKV("spendable_coins", int64_t(rr.spendable.size()));
  r.pushKV("balance_units", int64_t(rr.balance));
  r.pushKV("balance", units_to_coins(rr.balance));
  r.pushKV("immature_units", int64_t(rr.immature));
  r.pushKV("highest_receive_index", hi(0));
  r.pushKV("highest_change_index", hi(1));
  r.pushKV("tip", int64_t(tip));
  r.pushKV("recovered_marker", int64_t(w.recovered_height));
  r.pushKV("quarantined_coins", int64_t(rr.quarantined.size()));
  wlog(LogLevel::Info,
       "rescan",
       "recovered " + std::to_string(rr.spendable.size()) + " coin(s), balance=" + std::to_string(rr.balance) +
           "u to tip " + std::to_string(tip));
  return r;
}

RPCMethod rescan() {
  return RPCMethod{
      "rescan",
      "Seed-only recovery: scan the whole chain and rediscover this account's coins on BOTH\n"
      "HD branches (receive + change) up to the gap limit, record + watch them. Use after\n"
      "restoring from a recovery phrase. Requires an unlocked seed wallet.\n",
      {{"restore",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "true completes phrase recovery by verifying one-time-key cursors through a synced tip.\n"
        "A routine rescan leaves any pending recovery open."}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::NUM, "spendable_coins", "unspent, mature coins rediscovered"},
                    {RPCResult::Type::NUM, "balance_units", "their total value, in units"},
                    {RPCResult::Type::NUM, "immature_units", "maturing coinbase value rediscovered"},
                    {RPCResult::Type::NUM, "highest_receive_index", "highest touched receive (change=0) index, or -1"},
                    {RPCResult::Type::NUM, "highest_change_index", "highest touched change (change=1) index, or -1"},
                    {RPCResult::Type::NUM, "tip", "tip height scanned to"},
                }},
      RPCExamples{HelpExampleCli("rescan", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        if (!w.km)
          throw JSONRPCError(RPC_WALLET_ERROR, "rescan requires an unlocked seed wallet (watch-only cannot derive)");
        const bool is_restore = !req.params.empty() && !req.params[0].isNull() && req.params[0].get_bool();
        return scan_wallet(w, is_restore);
      }};
}

RPCMethod listpending() {
  return RPCMethod{"listpending",
                   "Signed wires of broadcast txs not yet confirmed-and-pruned (wr:bind replay store). Each can be\n"
                   "re-broadcast byte-identically to revive a dropped/orphaned spend without re-signing.\n",
                   {},
                   RPCResult{RPCResult::Type::ARR,
                             "",
                             "",
                             {{RPCResult::Type::OBJ,
                               "",
                               "",
                               {
                                   {RPCResult::Type::STR_HEX, "txid", ""},
                                   {RPCResult::Type::NUM, "wire_bytes", ""},
                               }}}},
                   RPCExamples{HelpExampleCli("listpending", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     UniValue arr(UniValue::VARR);
                     for (const auto& [txid, wire] : load_pending_wires(w)) {
                       UniValue e(UniValue::VOBJ);
                       e.pushKV("txid", txid);
                       e.pushKV("wire_bytes", int64_t(wire.size()));
                       arr.push_back(e);
                     }
                     return arr;
                   }};
}

RPCMethod rebroadcast() {
  return RPCMethod{
      "rebroadcast",
      "Re-broadcast the BYTE-IDENTICAL signed wire of a previously-broadcast tx (wr:bind replay) to\n"
      "revive one dropped (low fee / mempool expiry) or orphaned by a reorg. NEVER re-signs — replaying\n"
      "the same signature is safe; re-signing a one-time key discloses it. Omit txid = replay all\n"
      "pending. A tx detected as settled on-chain is pruned. Needs no unlock (no key use).\n",
      {{"txid", RPCArg::Type::STR_HEX, RPCArg::Optional::OMITTED, "specific txid (omit = all pending)"}},
      RPCResult{RPCResult::Type::ARR,
                "",
                "",
                {{RPCResult::Type::OBJ,
                  "",
                  "",
                  {
                      {RPCResult::Type::STR_HEX, "txid", ""},
                      {RPCResult::Type::STR,
                       "status",
                       "resent | confirming | confirmed | pending | expired | abandoned | domain-not-applicable | "
                       "signature-verification-failed | failed"},
                      {RPCResult::Type::NUM, "wire_bytes", ""},
                  }}}},
      RPCExamples{HelpExampleCli("rebroadcast", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        if (!w.chain)
          throw JSONRPCError(RPC_WALLET_ERROR, "no chain client");
        const NodeStatus node = w.chain->node_status();
        if (!node.known || node.chain != node_chain_name(w.net) || node.blocks < 0)
          throw JSONRPCError(RPC_WALLET_ERROR, "NODE_CHAIN_MISMATCH: cannot establish the wallet's chain for replay");
        const uint64_t tip = sync_logged(w);
        if (tip != uint64_t(node.blocks))
          throw JSONRPCError(RPC_WALLET_ERROR, "NODE_TIP_CHANGED: retry replay after the wallet catches up");
        std::set<std::string> included;
        for (const auto& coin : w.tracker->coins()) {
          included.insert(hexa(coin.txid));
          if (coin.spent)
            included.insert(hexa(coin.spent_txid));
        }
        std::vector<std::pair<std::string, std::vector<uint8_t>>> targets;
        if (!req.params.empty() && !req.params[0].isNull()) {
          const std::string want = req.params[0].get_str();
          for (auto& p : load_pending_wires(w))
            if (p.first == want)
              targets.push_back(p);
          if (targets.empty() && want.size() == 96) {
            Msg dig{};
            bool ok = true;
            auto nib = [&](char c) -> int {
              if (c >= '0' && c <= '9')
                return c - '0';
              c |= 32;
              if (c >= 'a' && c <= 'f')
                return c - 'a' + 10;
              ok = false;
              return 0;
            };
            for (size_t i = 0; i < 48; ++i)
              dig[i] = uint8_t(nib(want[2 * i]) * 16 + nib(want[2 * i + 1]));
            if (ok) {
              if (auto wire = reconstruct_wire(w, dig))
                targets.push_back({want, *wire});
            }
          }
          if (targets.empty())
            throw JSONRPCError(
                RPC_INVALID_PARAMETER,
                "no pending wire for that txid, and the wallet could not reconstruct it from the binding.");
        } else {
          targets = load_pending_wires(w);
          if (w.signer) {
            std::set<std::string> have;
            for (const auto& [txid, wire] : targets) {
              (void)wire;
              have.insert(txid);
            }
            std::set<std::vector<uint8_t>> seen;
            for (const auto& [path, b] : w.signer->bindings()) {
              (void)path;
              std::vector<uint8_t> digkey(b.dig.begin(), b.dig.end());
              if (!seen.insert(digkey).second)
                continue;
              const std::string txid = hexa(b.dig);
              if (have.count(txid))
                continue;
              if (auto wire = reconstruct_wire(w, b.dig))
                targets.push_back({txid, *wire});
            }
          }
        }
        const std::set<std::string> settled = settled_spend_txids(w, tip);
        UniValue arr(UniValue::VARR);
        for (const auto& [txid, wire] : targets) {
          const auto prospective = check_replay_wire(wire, w.net, tip + 1);
          const bool applicable = prospective && hexa(prospective->txid) == txid;
          if (!applicable || included.count(txid)) {
            const char* status = "domain-not-applicable";
            if (applicable) {
              status = "confirming";
              if (settled.count(txid)) {
                prune_wire(w, txid);
                status = "confirmed";
              }
            }
            UniValue entry(UniValue::VOBJ);
            entry.pushKV("txid", txid);
            entry.pushKV("status", status);
            entry.pushKV("wire_bytes", int64_t(wire.size()));
            arr.push_back(entry);
            continue;
          }
          if (!prospective->signatures_valid) {
            UniValue entry(UniValue::VOBJ);
            entry.pushKV("txid", txid);
            entry.pushKV("status", "signature-verification-failed");
            entry.pushKV("wire_bytes", int64_t(wire.size()));
            arr.push_back(entry);
            continue;
          }
          if (w.signer)
            autosave_vault(w, false, true);
          bool threw = false;
          std::string msg;
          try {
            w.chain->broadcast(wire);
          } catch (const std::exception& e) {
            threw = true;
            msg = e.what();
          }
          const ReplayOutcome o = classify_replay(threw, msg);
          const char* status = "resent";
          if (o == ReplayOutcome::Confirmed) {
            prune_wire(w, txid);
            status = "confirmed";
          } else if (o == ReplayOutcome::StillPending) {
            status = "pending";
          } else if (o == ReplayOutcome::Abandoned) {
            prune_wire(w, txid);
            status = "abandoned";
          } else if (o == ReplayOutcome::Expired) {
            status = "expired";
          } else if (o == ReplayOutcome::Failed) {
            status = "failed";
          }
          UniValue e(UniValue::VOBJ);
          e.pushKV("txid", txid);
          e.pushKV("status", status);
          e.pushKV("wire_bytes", int64_t(wire.size()));
          if (o == ReplayOutcome::Failed || o == ReplayOutcome::Abandoned)
            e.pushKV("error", msg);
          arr.push_back(e);
          wlog(LogLevel::Info, "rebroadcast", txid.substr(0, 16) + "… -> " + status);
        }
        return arr;
      }};
}

std::string coin_selector(const CoinTracker& tracker, const Coin& coin) {
  auto id = hexa(coin.commitment);
  if (tracker.duplicate_sightings(coin.commitment))
    id += "/" + std::to_string(coin.height) + "/" + std::to_string(coin.tx_position) + "/" + std::to_string(coin.vout);
  return id;
}

RPCMethod listcoins() {
  return RPCMethod{
      "listcoins",
      "Unspent coins with selection state for coin control (UNGATED).\n",
      {},
      RPCResult{RPCResult::Type::ARR,
                "",
                "",
                {{RPCResult::Type::OBJ,
                  "",
                  "",
                  {
                      {RPCResult::Type::STR, "coinId", "coin selector; selecting one twin selects its entire group"},
                      {RPCResult::Type::STR_HEX, "commitment", ""},
                      {RPCResult::Type::STR, "value", "integer units as string"},
                      {RPCResult::Type::STR, "address", "owning address (bech32m)"},
                      {RPCResult::Type::BOOL, "coinbase", ""},
                      {RPCResult::Type::NUM, "height", ""},
                      {RPCResult::Type::NUM, "confirmations", ""},
                      {RPCResult::Type::STR, "status", "spendable | maturing | settling | unlocking | in_flight"},
                      {RPCResult::Type::NUM, "maturesAt", "block height (maturing coinbase only)"},
                      {RPCResult::Type::NUM, "amount_units", "legacy"},
                  }}}},
      RPCExamples{HelpExampleCli("listcoins", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        const uint64_t tip = sync_logged(w);
        std::vector<Coin> coins = w.tracker->coins();
        std::sort(coins.begin(), coins.end(), [](const Coin& a, const Coin& b) { return a.height < b.height; });
        UniValue arr(UniValue::VARR);
        for (const auto& c : coins) {
          if (c.spent)
            continue;
          const bool maturing = c.coinbase && !c.mature(tip);
          UniValue o(UniValue::VOBJ);
          o.pushKV("coinId", coin_selector(*w.tracker, c));
          if (c.slot)
            o.pushKV("slot", uint64_t(*c.slot));
          o.pushKV("commitment", hexa(c.commitment));
          o.pushKV("value", std::to_string(c.amount));
          o.pushKV("address", encode_address(w.net, c.owner));
          o.pushKV("coinbase", c.coinbase);
          o.pushKV("height", int64_t(c.height));
          const bool settling = coin_quarantined(w, c, tip);
          o.pushKV("pre_recovery", coin_warns_withheld(w, c));
          o.pushKV("vault_cleared", coin_vault_cleared(w, c));
          o.pushKV("confirmations", int64_t(tip >= c.height ? tip - c.height + 1 : 0));
          o.pushKV("status", listcoins_status(c, tip, maturing, settling, coin_committed(w, c)));
          if (maturing)
            o.pushKV("maturesAt", int64_t(c.height + COINBASE_MATURITY_BLOCKS));
          if (settling)
            o.pushKV("settlesAt", int64_t(w.recovered_height + int64_t(RECOVERY_SETTLE_BLOCKS)));
          o.pushKV("amount_units", int64_t(c.amount));
          arr.push_back(o);
        }
        return arr;
      }};
}

std::vector<Coin> resolve_selection(WalletContext& w, const UniValue& coinsArr, uint64_t tip) {
  std::vector<Coin> all = w.tracker->coins();
  std::map<std::string, std::vector<const Coin*>> by_id;
  std::map<std::string, std::string> instances;
  for (const auto& c : all) {
    auto group = hexa(c.commitment);
    by_id[group].push_back(&c);
    if (!c.spent)
      instances.emplace(coin_selector(*w.tracker, c), group);
  }
  std::set<std::string> selectors;
  std::set<std::string> groups;
  std::vector<Coin> out;
  for (size_t i = 0; i < coinsArr.size(); ++i) {
    auto id = coinsArr[i].get_str();
    if (!selectors.insert(id).second)
      throw JSONRPCError(RPC_INVALID_PARAMETER, "DUPLICATE_COIN: select each coin only once");
    if (auto slot = instances.find(id); slot != instances.end())
      id = slot->second;
    if (!groups.insert(id).second)
      continue;
    auto it = by_id.find(id);
    if (it == by_id.end())
      throw JSONRPCError(RPC_INVALID_PARAMETER, "COIN_NOT_SPENDABLE: unknown coin " + id);
    const auto before = out.size();
    for (const auto* found : it->second) {
      const auto& coin = *found;
      if (coin.spent)
        continue;
      if (w.tracker->live_count(coin.commitment) > 1 && !coin.confirmed(tip, CONFIRM_DEPTH_D))
        throw JSONRPCError(RPC_INVALID_PARAMETER, "TWIN_NOT_READY: wait for every matching coin to confirm.");
      if (found->coinbase && !found->mature(tip))
        throw JSONRPCError(RPC_INVALID_PARAMETER, "COIN_NOT_SPENDABLE: maturing " + id.substr(0, 12) + "…");
      if (!coin.confirmed(tip, CONFIRM_DEPTH_D))
        throw JSONRPCError(RPC_INVALID_PARAMETER, "COIN_NOT_SPENDABLE: waiting for confirmations");
      if (coin_quarantined(w, *found, tip))
        throw JSONRPCError(RPC_INVALID_PARAMETER,
                           "COIN_SETTLING: this reappeared coin is still settling after your wallet restore (" +
                               std::to_string(settle_blocks_left(w, tip)) +
                               " block(s) left) so any in-flight spend of it can "
                               "re-confirm first. It becomes spendable once settled, or immediately if you import your "
                               "binding vault (Tier-1) and it proves the coin never signed.");
      if (coin_committed(w, coin))
        throw JSONRPCError(RPC_INVALID_PARAMETER,
                           "COIN_ALREADY_COMMITTED: this coin is already committed to a transaction; use `rebroadcast` "
                           "to resend that transaction, or select a different coin.");
      out.push_back(*found);
    }
    if (before == out.size())
      throw JSONRPCError(RPC_INVALID_PARAMETER, "COIN_ALREADY_SPENT: " + id);
  }
  if (out.size() > size_t(MAX_INPUTS))
    throw JSONRPCError(RPC_INVALID_PARAMETER, "INPUT_LIMIT: selection including all twins exceeds MAX_INPUTS.");
  return out;
}

struct InvoiceOpening {
  Salt salt;
  Hash commitment;
};
Salt decode_invoice_salt(const std::string& hex) {
  Salt salt{};
  if (hex.size() != 2 * salt.size() || !IsHex(hex))
    throw JSONRPCError(RPC_INVALID_PARAMETER, "INVOICE_SALT_INVALID: salt must be 96 hex chars (48 bytes)");
  const auto raw = ParseHex(hex);
  std::copy(raw.begin(), raw.end(), salt.begin());
  if (!canonical_word(salt))
    throw JSONRPCError(RPC_INVALID_PARAMETER, "INVOICE_SALT_INVALID: salt must be a canonical Word");
  return salt;
}

std::optional<InvoiceOpening> parse_invoice_salt(const UniValue& p, const OwnerRoot& recipient, uint64_t amount) {
  if (p.isNull())
    return std::nullopt;
  if (!p.isStr())
    throw JSONRPCError(RPC_INVALID_PARAMETER, "INVOICE_SALT_INVALID: salt must be 96 hex chars");
  InvoiceOpening o{};
  o.salt = decode_invoice_salt(p.get_str());
  if (specie_commit(amount, recipient.data(), o.salt.data(), o.commitment.data()) != SPECIE_SIG_VALID)
    throw JSONRPCError(
        RPC_INVALID_PARAMETER,
        "INVOICE_SALT_INVALID: the salt does not commit for this amount and address (not a field encoding?)");
  return o;
}

Tx plan_tx(WalletContext& w,
           const JSONRPCRequest& req,
           uint64_t tip,
           const OwnerRoot& recipient,
           OwnerRoot* out_change_owner = nullptr,
           std::optional<Salt> invoice_salt = std::nullopt) {
  const int64_t amount = req.params[1].getInt<int64_t>();
  if (amount < int64_t(FLOOR_UNITS) || amount > int64_t(A_MAX))
    throw JSONRPCError(RPC_INVALID_PARAMETER, "amount out of range (must be FLOOR..A_MAX units)");
  const UniValue& coinsP = req.params.size() > 2 ? req.params[2] : NullUniValue;
  const UniValue& feeP = req.params.size() > 3 ? req.params[3] : NullUniValue;

  TxBuilder builder(*w.salts);
  std::optional<std::pair<uint32_t, uint32_t>> change_path;
  OwnerRoot change_owner;
  if (w.km) {
    auto pc = w.km->peek_change();
    change_owner = pc.owner;
    change_path = {pc.change, pc.index};
  } else
    change_owner = w.pub_active_root ? *w.pub_active_root : OwnerRoot{};
  if (out_change_owner)
    *out_change_owner = change_owner;
  BuildRequest br{recipient, uint64_t(amount), change_owner, invoice_salt, 0, std::nullopt, tip};
  std::vector<Coin> pool = w.tracker->spendable(tip);
  pool.erase(std::remove_if(pool.begin(), pool.end(), [&](const Coin& c) { return coin_quarantined(w, c, tip); }),
             pool.end());
  pool = exclude_pending(pool, w);
  const uint64_t base_fee = w.chain ? w.chain->get_base_fee() : 0;
  try {
    std::vector<Coin> selected;
    if (!coinsP.isNull() && coinsP.isArray() && coinsP.size() > 0) {
      selected = resolve_selection(w, coinsP, tip);
    } else if (!feeP.isNull()) {
      br.fee = uint64_t(feeP.getInt<int64_t>());
      Tx picked = builder.build(pool, br);
      for (const auto& in : picked.inputs)
        selected.push_back(in.coin);
    } else {
      Tx picked = builder.build_autosized(pool, br, base_fee);
      for (const auto& in : picked.inputs)
        selected.push_back(in.coin);
    }
    const uint64_t min_ceiling = fee_ceiling_for(selected.size(), 2, base_fee);
    br.fee = feeP.isNull() ? min_ceiling : uint64_t(feeP.getInt<int64_t>());
    if (!feeP.isNull() && br.fee < min_ceiling)
      throw JSONRPCError(
          RPC_INVALID_PARAMETER,
          "TIGHT_CEILING: the fee ceiling is below the minimum (" + std::to_string(min_ceiling) + " units for " +
              std::to_string(selected.size()) +
              " inputs at the current base fee) — the node "
              "would reject it as under its base fee, and the already-signed inputs would freeze. Omit the fee "
              "to auto-size, or raise it.");
    if (const std::set<uint32_t> frozen = frozen_branches_of(w); !frozen.empty() && w.km) {
      for (const auto& c : selected)
        if (auto ip = w.km->locate_owner(c.owner); ip && frozen.count(ip->first))
          throw JSONRPCError(
              RPC_WALLET_ERROR,
              "LEAF_RANGE_FROZEN: an input rests on branch " + std::to_string(ip->first) +
                  ", whose leaf-range "
                  "claims in this device's replica OVERLAP (two devices may have signed the same one-time keys), so "
                  "signing there is frozen. Do NOT restore the seed elsewhere and sign; resolve the conflict from "
                  "the enrolled devices.");
    }
    if (w.km && !selected.empty()) {
      if (auto ip = w.km->locate_owner(selected[0].owner)) {
        const uint64_t tx_leaf = w.signer ? w.signer->next_leaf_for(ip->first, ip->second) : ip->second;
        if (change_path)
          br.change_salt = specie::wallet::derive_recipient_salt(w.km->derive_path_seed(ip->first, ip->second),
                                                                 uint32_t(tx_leaf),
                                                                 1);
        if (!br.recipient_salt)
          br.recipient_salt = specie::wallet::derive_recipient_salt(w.km->derive_path_seed(ip->first, ip->second),
                                                                    uint32_t(tx_leaf),
                                                                    0);
      }
    }
    Tx planned = builder.build_from(selected, br);
    specie::walletd::stamp_signing_domain(planned, w.net, tip);
    guard_complete_inputs(w, planned);
    guard_output_collisions(w, planned);
    return planned;
  } catch (const BuildError& e) {
    const std::string m = e.what();
    const bool funds_shortfall = (m == "no coins selected") || m.find("cover") != std::string::npos ||
                                 m.find("insufficient") != std::string::npos;
    if (funds_shortfall) {
      size_t n_total = 0, n_spent = 0, n_unconfirmed = 0, n_maturing = 0, n_unlocking = 0, n_settling = 0,
             n_inflight = 0, n_selectable = 0;
      uint64_t v_settling = 0, v_selectable = 0;
      for (const auto& c : w.tracker->coins()) {
        ++n_total;
        if (c.spent) {
          ++n_spent;
          continue;
        }
        if (c.height > tip) {
          ++n_unconfirmed;
          continue;
        }
        if (!c.confirmed(tip, CONFIRM_DEPTH_D)) {
          if (c.coinbase)
            ++n_maturing;
          else
            ++n_unlocking;
          continue;
        }
        if (coin_quarantined(w, c, tip)) {
          ++n_settling;
          v_settling += c.amount;
          continue;
        }
        if (w.pending_spends.count(c.commitment) || w.used_coins.count(c.commitment) ||
            coin_bound_in_replay(w, c.commitment)) {
          ++n_inflight;
          continue;
        }
        ++n_selectable;
        v_selectable += c.amount;
      }
      wlog(LogLevel::Info,
           "send",
           "INSUFFICIENT: total=" + std::to_string(n_total) + " selectable=" + std::to_string(n_selectable) + "(" +
               std::to_string(v_selectable) + "u)" + " settling=" + std::to_string(n_settling) + "(" +
               std::to_string(v_settling) + "u)" + " maturing=" + std::to_string(n_maturing) +
               " unlocking=" + std::to_string(n_unlocking) + " inflight=" + std::to_string(n_inflight) +
               " spent=" + std::to_string(n_spent) + " unconfirmed=" + std::to_string(n_unconfirmed) +
               (n_settling > 0 && w.recovered_height >= 0
                    ? " (settling clears in " + std::to_string(settle_blocks_left(w, tip)) + " blocks)"
                    : ""));
    }
    if (m == "no coins selected")
      throw JSONRPCError(RPC_WALLET_INSUFFICIENT_FUNDS,
                         "INSUFFICIENT_FUNDS: no spendable coins — fund the wallet first");
    if (m.find("cover") != std::string::npos || m.find("insufficient") != std::string::npos)
      throw JSONRPCError(RPC_WALLET_INSUFFICIENT_FUNDS, std::string("INSUFFICIENT_SELECTION: ") + m);
    throw JSONRPCError(RPC_INVALID_PARAMETER, m);
  }
}

Hash preview_pin_digest(WalletContext& w, const Tx& tx) {
  Tx t = tx;
  t.expiry_height = 1;
  return w.digest(t);
}

UniValue tx_preview(WalletContext& w, const Tx& tx, uint64_t requested_amount, uint64_t base_fee) {
  UniValue ins(UniValue::VARR);
  std::string raw;
  for (const auto& in : tx.inputs) {
    UniValue o(UniValue::VOBJ);
    o.pushKV("coinId", coin_selector(*w.tracker, in.coin));
    o.pushKV("value", std::to_string(in.coin.amount));
    ins.push_back(o);
    raw += hexa(in.coin.commitment);
  }
  UniValue outs(UniValue::VARR);
  for (size_t i = 0; i < tx.outputs.size(); ++i) {
    const auto& o = tx.outputs[i];
    UniValue u(UniValue::VOBJ);
    u.pushKV("address", encode_address(w.net, o.owner));
    u.pushKV("amount", std::to_string(o.amount));
    u.pushKV("kind", i == 0 ? "payment" : "change");
    outs.push_back(u);
    raw += hexa(o.owner) + hexa(o.salt);
  }
  const uint64_t change = tx.outputs.size() > 1 ? tx.outputs[1].amount : 0;
  UniValue warnings(UniValue::VARR);
  if (tx.fee > base_fee)
    warnings.push_back("DUST_CHANGE");
  if (tx.inputs.size() >= 3)
    warnings.push_back("MANY_INPUTS");
  if (spends_withheld_risk(w, tx))
    warnings.push_back("RECOVERY_RISK");

  UniValue r(UniValue::VOBJ);
  r.pushKV("inputs", ins);
  r.pushKV("outputs", outs);
  r.pushKV("selectedTotal", std::to_string(tx.input_sum()));
  r.pushKV("amount", std::to_string(requested_amount));
  r.pushKV("fee", std::to_string(tx.fee));
  r.pushKV("change", std::to_string(change));
  r.pushKV("vsize", int64_t(vsize_for(tx.inputs.size(), tx.outputs.size())));
  r.pushKV("txidPreview", w.digest ? hexa(preview_pin_digest(w, tx)) : std::string(96, '0'));
  r.pushKV("expiry_height", int64_t(tx.expiry_height));
  r.pushKV("expiry_window_blocks", int64_t(EXPIRY_DELTA_BLOCKS));
  r.pushKV("rawHex", raw);
  r.pushKV("warnings", warnings);
  if (spends_withheld_risk(w, tx))
    r.pushKV("recovery_warning", RECOVERY_WARNING);
  return r;
}

RPCMethod estimatefee() {
  return RPCMethod{"estimatefee",
                   "Size-based fee estimate (UNGATED, pure).\n",
                   {{"inputCount", RPCArg::Type::NUM, RPCArg::Optional::NO, "number of inputs"},
                    {"outputCount", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "outputs (default 2)"},
                    {"feeRate", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "units/vbyte (default 1)"}},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::NUM, "vsize", ""},
                                 {RPCResult::Type::NUM, "feeRate", ""},
                                 {RPCResult::Type::STR, "fee", "units as string"},
                             }},
                   RPCExamples{HelpExampleCli("estimatefee", "2 2")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto count = [&](const UniValue& p, const char* nm, uint64_t dflt) -> uint64_t {
                       if (p.isNull())
                         return dflt;
                       const int64_t v = p.getInt<int64_t>();
                       if (v < 0 || v > 10'000'000)
                         throw JSONRPCError(
                             RPC_INVALID_PARAMETER,
                             std::string(nm) + " out of range (0..10000000) — refusing to overflow the fee arithmetic");
                       return uint64_t(v);
                     };
                     const uint64_t in = count(req.params[0], "inputCount", 0);
                     const uint64_t out = count(req.params[1], "outputCount", 2);
                     const uint64_t rate = count(req.params[2], "feeRate", FEE_RATE_DEFAULT);
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("vsize", int64_t(vsize_for(in, out)));
                     r.pushKV("feeRate", int64_t(rate));
                     r.pushKV("fee", std::to_string(fee_for(in, out, rate)));
                     return r;
                   }};
}

RPCMethod buildtx() {
  return RPCMethod{
      "buildtx",
      "Build a full tx preview WITHOUT signing/broadcasting (UNGATED).\n",
      {{"address", RPCArg::Type::STR, RPCArg::Optional::NO, "recipient bech32m address"},
       {"amount", RPCArg::Type::NUM, RPCArg::Optional::NO, "amount in units"},
       {"coins",
        RPCArg::Type::ARR,
        RPCArg::Optional::OMITTED,
        "coinIds to spend (omit = auto-select)",
        {{"coinId", RPCArg::Type::STR, RPCArg::Optional::OMITTED, "coin selector or commitment hex"}}},
       {"fee", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "exact fee in units (omit = sized)"},
       {"salt",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "the invoice's salt (from decodeinvoice) — the payment output then commits to the invoice's commitment"}},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {{RPCResult::Type::STR, "txidPreview", ""},
           {RPCResult::Type::NUM,
            "expiry_height",
            "the expiry the daemon will bind (tip + expiry_window_blocks at preview; confirm re-plans against the then-current tip)"},
           {RPCResult::Type::NUM,
            "expiry_window_blocks",
            "the validity window (EXPIRY_DELTA): the stable fact the review shows"},
           {RPCResult::Type::STR_HEX,
            "invoice_commitment",
            "present iff a salt was supplied: the commitment the payment output opens"}}},
      RPCExamples{HelpExampleCli("buildtx", "\"rspc1...\" 1000000")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        auto owner = decode_address(w.net, req.params[0].get_str());
        if (!owner)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "INVALID_ADDRESS: recipient malformed");
        const uint64_t tip = sync_logged(w);
        const UniValue& coinsP = req.params.size() > 2 ? req.params[2] : NullUniValue;
        const uint64_t base_fee =
            (!coinsP.isNull() && coinsP.isArray() && coinsP.size() > 0) ? fee_for(coinsP.size(), 2) : fee_for(1, 2);
        const auto inv = parse_invoice_salt(req.params.size() > 4 ? req.params[4] : NullUniValue,
                                            *owner,
                                            uint64_t(req.params[1].getInt<int64_t>()));
        if (inv)
          guard_duplicate_invoice(w, inv->commitment);
        Tx tx = plan_tx(w, req, tip, *owner, nullptr, inv ? std::optional<Salt>(inv->salt) : std::nullopt);
        UniValue r = tx_preview(w, tx, uint64_t(req.params[1].getInt<int64_t>()), base_fee);
        if (inv)
          r.pushKV("invoice_commitment", hexa(inv->commitment));
        return r;
      }};
}

RPCMethod createinvoice() {
  return RPCMethod{"createinvoice",
                   "Build an invoice (precomputed-commitment) for the active address. The salt is always\n"
                   "server-generated (fresh 48-byte random) so each invoice's commitment is UNIQUE: a\n"
                   "caller-chosen salt could repeat (amount, owner, salt) -> an identical commitment, and\n"
                   "two payments to the same commitment collide on-chain (one is lost). The returned salt\n"
                   "goes in the URI for the payer to reproduce the opening.\n",
                   {{"amount", RPCArg::Type::NUM, RPCArg::Optional::NO, "amount in units"}},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::STR, "address", ""},
                                 {RPCResult::Type::STR_HEX, "salt", ""},
                                 {RPCResult::Type::STR_HEX, "commitment", ""},
                                 {RPCResult::Type::STR, "uri", ""},
                             }},
                   RPCExamples{HelpExampleCli("createinvoice", "1000000")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     require_keys(w);
                     if (!w.km->has_root(w.km->active_index()))
                       throw JSONRPCError(RPC_INVALID_REQUEST, "no active address; run keygen");
                     const int64_t amount = req.params[0].getInt<int64_t>();
                     if (amount < FLOOR_UNITS)
                       throw JSONRPCError(RPC_INVALID_PARAMETER, "amount below FLOOR");
                     const Salt salt = w.salts->next();
                     const OwnerRoot owner = receive_address(w);
                     Hash c{};
                     if (specie_commit(uint64_t(amount), owner.data(), salt.data(), c.data()) != SPECIE_SIG_VALID)
                       throw JSONRPCError(RPC_MISC_ERROR, "commit failed");
                     const std::string addr = encode_address(w.net, owner);
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("address", addr);
                     r.pushKV("salt", hexa(salt));
                     r.pushKV("commitment", hexa(c));
                     r.pushKV("uri",
                              "specie:" + addr + "?amount=" + units_to_coins(uint64_t(amount)) + "&salt=" + hexa(salt));
                     wlog(LogLevel::Info,
                          "invoice",
                          "amount=" + std::to_string(amount) + "u commitment=" + hexa(c).substr(0, 16) + "…");
                     return r;
                   }};
}

void backup_signed_transaction(WalletContext& w, const Tx& tx) {
  record_used(w, tx);
  autosave_vault(w, true, true);
  const auto frozen = frozen_branches_of(w);
  for (const auto& input : tx.inputs) {
    auto owner = w.km->locate_owner(input.coin.owner);
    if (!owner || frozen.count(owner->first) || w.signer->owner_conflicted(owner->first, owner->second))
      throw std::runtime_error("vault merge froze a signing input; transaction withheld");
  }
}

RPCMethod send() {
  return RPCMethod{
      "send",
      "Build + sign + broadcast a payment. Optional coins[]/fee = coin control (GATED).\n",
      {{"address", RPCArg::Type::STR, RPCArg::Optional::NO, "recipient bech32m address"},
       {"amount", RPCArg::Type::NUM, RPCArg::Optional::NO, "amount in units"},
       {"coins",
        RPCArg::Type::ARR,
        RPCArg::Optional::OMITTED,
        "coinIds to spend (omit = auto-select)",
        {{"coinId", RPCArg::Type::STR, RPCArg::Optional::OMITTED, "coin selector or commitment hex"}}},
       {"fee", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "exact fee in units (omit = sized)"},
       {"allow_recovery_risk",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "explicitly arm a spend of a pre-restore, non-vault-cleared coin (withheld-signature race); default false = refuse"},
       {"expected_txid",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "the txidPreview from the buildtx the user reviewed. If set, the daemon refuses "
        "(TX_PREVIEW_MISMATCH) when re-planning against current state yields a different tx — so it never "
        "signs different inputs / consumes different one-time leaves than were reviewed."},
       {"salt",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "the invoice's salt, exactly as passed to buildtx (the pin covers it)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR_HEX, "txid", ""},
                    {RPCResult::Type::STR_HEX, "invoice_commitment", "present iff a salt was supplied"},
                    {RPCResult::Type::NUM, "fee_units", ""},
                    {RPCResult::Type::NUM, "inputs", ""},
                    {RPCResult::Type::NUM, "outputs", ""},
                    {RPCResult::Type::NUM, "signatures", ""},
                    {RPCResult::Type::STR, "status", ""},
                }},
      RPCExamples{HelpExampleCli("send", "\"rspc1...\" 1000000")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        auto owner = decode_address(w.net, req.params[0].get_str());
        if (!owner)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "INVALID_ADDRESS: recipient malformed");
        const int64_t amount = req.params[1].getInt<int64_t>();
        if (amount < FLOOR_UNITS)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "amount below FLOOR");
        refresh_signing_replicas(w);
        const uint64_t tip = sync_logged(w);
        OwnerRoot change_at_build{};
        const auto inv = parse_invoice_salt(req.params.size() > 6 ? req.params[6] : NullUniValue,
                                            *owner,
                                            uint64_t(req.params[1].getInt<int64_t>()));
        if (inv)
          guard_duplicate_invoice(w, inv->commitment);
        Tx tx = plan_tx(w, req, tip, *owner, &change_at_build, inv ? std::optional<Salt>(inv->salt) : std::nullopt);
        if (req.params.size() > 5 && !req.params[5].isNull()) {
          const std::string expected = req.params[5].get_str();
          const std::string got = w.digest ? hexa(preview_pin_digest(w, tx)) : std::string();
          if (got != expected)
            throw JSONRPCError(
                RPC_WALLET_ERROR,
                "TX_PREVIEW_MISMATCH: the wallet or chain state changed since you reviewed this payment, "
                "so the transaction the daemon would sign no longer matches the preview (different inputs, "
                "change, or signing leaf). Nothing was signed — review the payment again.");
        }
        guard_inputs_unused(w, tx);
        guard_inputs_not_quarantined(w, tx);
        guard_withheld_risk(w, tx, armed_recovery_risk(req, 4));
        guard_inputs_no_pending_spend(w, tx);
        require_sign_freshness(w, tip);
        record_paid_outputs(w, {tx.outputs.front()});
        SignedTx st;
        try {
          st = sign_tx(tx, *w.km, w.digest, w.signer.get());
        } catch (const AlreadyBoundToOther&) {
          throw JSONRPCError(
              RPC_WALLET_ERROR,
              "COIN_FROZEN: an input's one-time key was already bound to a different spend; re-signing "
              "it would disclose the key (theft). Use `rebroadcast` to resend the original transaction.");
        }
        backup_signed_transaction(w, tx);
        const std::vector<uint8_t> wire = w.serialize_signed ? w.serialize_signed(st) : std::vector<uint8_t>{};
        w.last_built_tx = tx;
        std::string status = "signed (no serializer wired)";
        if (w.serialize_signed) {
          try {
            persist_wire(w, hexa(st.txid), wire);
            w.chain->broadcast(wire);
            status = "broadcast to node";
            for (const auto& in : tx.inputs)
              w.pending_spends.insert(in.coin.commitment);
            if (w.km && !tx.outputs.empty() && tx.outputs.back().owner == change_at_build) {
              w.km->commit_change_address();
              w.tracker->watch_owner(change_at_build);
            }
            record_outbound(w,
                            hexa(st.txid),
                            uint64_t(amount),
                            "send",
                            req.params[0].get_str(),
                            hexa(tx.outputs[0].owner),
                            hexa(tx.outputs[0].salt));
          } catch (const std::exception& e) {
            wlog(LogLevel::Info,
                 "send",
                 "REJECTED amount=" + std::to_string(amount) + "u to " + req.params[0].get_str().substr(0, 18) +
                     "…: " + e.what());
            throw JSONRPCError(RPC_TRANSACTION_REJECTED, std::string("broadcast rejected: ") + e.what());
          }
        }
        wlog(LogLevel::Info,
             "send",
             "amount=" + std::to_string(amount) + "u to " + req.params[0].get_str().substr(0, 18) +
                 "… txid=" + hexa(st.txid).substr(0, 16) + "… in/out=" + std::to_string(tx.inputs.size()) + "/" +
                 std::to_string(tx.outputs.size()) + " fee=" + std::to_string(tx.fee) + "u [" + status + "]");
        UniValue r(UniValue::VOBJ);
        r.pushKV("txid", hexa(st.txid));
        if (inv)
          r.pushKV("invoice_commitment", hexa(inv->commitment));
        r.pushKV("fee_units", int64_t(tx.fee));
        r.pushKV("inputs", int64_t(tx.inputs.size()));
        r.pushKV("outputs", int64_t(tx.outputs.size()));
        r.pushKV("signatures", int64_t(st.sigs.size()));
        r.pushKV("wire_bytes", int64_t(wire.size()));
        r.pushKV("status", status);
        if (spends_withheld_risk(w, tx))
          r.pushKV("recovery_warning", RECOVERY_WARNING);
        return r;
      }};
}

RPCMethod bridgelock() {
  return RPCMethod{
      "bridgelock",
      "BRIDGE_LOCK (tx version 2, spec v1.1): lock `a_lock` units and bind them to a destination chain\n"
      "via mint_commitment, then build + sign + broadcast (GATED). The locked value leaves this chain's\n"
      "spendable supply (a signed WIRE field — no burn output); the destination-chain mint is the bridge\n"
      "operator's job. Any remainder returns as ordinary floating change.\n",
      {{"a_lock",
        RPCArg::Type::NUM,
        RPCArg::Optional::NO,
        "units to lock (minimum " + std::to_string(MIN_LOCK_AMOUNT_UNITS) + ")"},
       {"chain_id", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "destination chain id Word (48-byte hex)"},
       {"mint_selector",
        RPCArg::Type::NUM,
        RPCArg::Optional::NO,
        "opaque destination mint-interface selector (< field prime P)"},
       {"dest", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "destination-chain address (48-byte hex)"},
       {"nonce",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "IGNORED — the nonce is DERIVED "
        "deterministically from the first input's seed (spec Bridge-out nonce); any value is discarded"},
       {"change_to", RPCArg::Type::STR, RPCArg::Optional::OMITTED, "change address (omit = own change root)"},
       {"allow_recovery_risk",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "explicitly arm a spend of a pre-restore, non-vault-cleared coin (withheld-signature race); default false = refuse"},
       {"preview",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "DRY-RUN: build + compute the mint_commitment/fee/change and RETURN them WITHOUT signing or "
        "broadcasting (for a review step before an irreversible lock). Nothing is recorded or frozen."},
       {"expected_mint_commitment",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "the mint_commitment the caller reviewed (from a preview). If set and the rebuilt lock's "
        "commitment differs, the lock is REFUSED (BRIDGE_PREVIEW_MISMATCH) — never lock against a "
        "commitment the user did not see."}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR_HEX, "txid", ""},
                    {RPCResult::Type::STR_HEX, "mint_commitment", "the destination-chain binding (signed)"},
                    {RPCResult::Type::NUM, "locked_units", "a_lock — the amount locked (left this chain's supply)"},
                    {RPCResult::Type::STR_HEX, "chain_id", "destination chain id"},
                    {RPCResult::Type::NUM, "fee_units", ""},
                    {RPCResult::Type::NUM, "inputs", ""},
                    {RPCResult::Type::NUM, "outputs", ""},
                    {RPCResult::Type::STR, "status", ""},
                }},
      RPCExamples{HelpExampleCli("bridgelock", "1000000 \"<chain96hex>\" 7 \"<dest96hex>\" \"<nonce96hex>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        auto parse_word = [](const std::string& h, const std::string& what) -> Hash {
          if (h.size() != 96)
            throw JSONRPCError(RPC_INVALID_PARAMETER, what + ": expected 48-byte hex (96 chars)");
          auto nib = [](char c) -> int {
            if (c >= '0' && c <= '9')
              return c - '0';
            if (c >= 'a' && c <= 'f')
              return c - 'a' + 10;
            if (c >= 'A' && c <= 'F')
              return c - 'A' + 10;
            return -1;
          };
          Hash word{};
          for (size_t i = 0; i < 48; i++) {
            int hi = nib(h[2 * i]), lo = nib(h[2 * i + 1]);
            if (hi < 0 || lo < 0)
              throw JSONRPCError(RPC_INVALID_PARAMETER, "malformed hex");
            word[i] = uint8_t((hi << 4) | lo);
          }
          if (!specie::wallet::canonical_word(word))
            throw JSONRPCError(RPC_INVALID_PARAMETER,
                               what + " is not a canonical Word: every little-endian 32-bit limb must be < 2130706433 "
                                      "(field prime P); the node would reject the signed lock as non-canonical");
          return word;
        };
        const int64_t amount = req.params[0].getInt<int64_t>();
        if (amount < MIN_LOCK_AMOUNT_UNITS)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "a_lock must be at least " + std::to_string(MIN_LOCK_AMOUNT_UNITS));
        BridgeLockRequest br;
        br.a_lock = uint64_t(amount);
        br.chain_id = parse_word(req.params[1].get_str(), "chain_id");
        const int64_t mint_selector_in = req.params[2].getInt<int64_t>();
        if (mint_selector_in < 0 || mint_selector_in >= WORD_FIELD_PRIME)
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "mint_selector out of range (0..2130706432; must be < field prime P)");
        br.mint_selector = uint32_t(mint_selector_in);
        br.dest = parse_word(req.params[3].get_str(), "dest");
        const bool preview = req.params.size() > 7 && !req.params[7].isNull() && req.params[7].get_bool();
        std::string expected_mc;
        if (req.params.size() > 8 && !req.params[8].isNull()) {
          expected_mc = req.params[8].get_str();
          std::transform(expected_mc.begin(), expected_mc.end(), expected_mc.begin(), [](unsigned char c) {
            return char(std::tolower(c));
          });
        }
        const bool change_is_own = !(req.params.size() > 5 && !req.params[5].isNull());
        std::optional<std::pair<uint32_t, uint32_t>> change_path;
        if (!change_is_own) {
          auto chg = decode_address(w.net, req.params[5].get_str());
          if (!chg)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "INVALID_ADDRESS: change_to malformed");
          br.change_owner = *chg;
        } else {
          auto pc = w.km->peek_change();
          br.change_owner = pc.owner;
          change_path = {pc.change, pc.index};
        }

        refresh_signing_replicas(w);
        const uint64_t tip = sync_logged(w);
        br.height = tip;
        br.base_fee = w.chain ? w.chain->get_base_fee() : 0;
        br.fee = fee_ceiling_for(1, 1, br.base_fee, 2);
        auto spend = unattended_pool(w, tip);
        std::sort(spend.begin(), spend.end(), [](const Coin& a, const Coin& b) {
          return a.amount != b.amount ? a.amount > b.amount : a.commitment < b.commitment;
        });
        std::vector<Coin> picked;
        uint64_t sum = 0;
        for (auto first = spend.begin(); first != spend.end();) {
          if (!picked.empty()) {
            const uint64_t cur_fee = fee_ceiling_for(picked.size(), 1, br.base_fee, 2);
            const uint64_t cur_sec = security_fee_ceiling(sum, tip);
            // Cover more than a_lock plus fee: the lock's only output is floating change and must meet FLOOR.
            if (sum >= br.a_lock + cur_fee + cur_sec + uint64_t(FLOOR_UNITS))
              break;
          }
          auto end = std::find_if(first, spend.end(), [&](const Coin& c) { return c.commitment != first->commitment; });
          if (picked.size() + size_t(end - first) > size_t(MAX_INPUTS))
            throw JSONRPCError(RPC_INVALID_PARAMETER,
                               "INPUT_LIMIT: bridge selection including all twins exceeds MAX_INPUTS.");
          for (; first != end; ++first) {
            picked.push_back(*first);
            sum += first->amount;
          }
        }
        br.fee = fee_ceiling_for(picked.size() ? picked.size() : 1, 1, br.base_fee, 2);
        if (picked.empty())
          throw JSONRPCError(RPC_WALLET_INSUFFICIENT_FUNDS, "INSUFFICIENT_FUNDS: no spendable coins for the lock");
        uint64_t tx_leaf = 0;
        {
          auto np = w.km->locate_owner(picked[0].owner);
          if (!np)
            throw JSONRPCError(RPC_MISC_ERROR, "cannot derive bridge nonce: first input's owner not in keychain");
          tx_leaf = w.signer ? w.signer->next_leaf_for(np->first, np->second) : np->second;
          br.nonce =
              specie::wallet::derive_bridge_nonce(w.km->derive_path_seed(np->first, np->second), uint32_t(tx_leaf));
        }
        if (change_path)
          if (auto np0 = w.km->locate_owner(picked[0].owner))
            br.change_salt = specie::wallet::derive_recipient_salt(w.km->derive_path_seed(np0->first, np0->second),
                                                                   uint32_t(tx_leaf),
                                                                   0);
        Tx tx;
        try {
          tx = TxBuilder(*w.salts).build_bridge_lock(picked, br);
          specie::walletd::stamp_signing_domain(tx, w.net, tip);
        } catch (const BuildError& e) {
          const std::string m = e.what();
          if (m.find("cover") != std::string::npos)
            throw JSONRPCError(RPC_WALLET_INSUFFICIENT_FUNDS, std::string("INSUFFICIENT_FUNDS: ") + m);
          throw JSONRPCError(RPC_INVALID_PARAMETER, m);
        }
        const uint64_t change_units = tx.outputs.empty() ? 0 : tx.outputs.back().amount;

        Hash derived_commitment{};
        specie_mint_commitment(tx.chain_id.data(),
                               tx.mint_selector,
                               tx.dest.data(),
                               tx.nonce.data(),
                               derived_commitment.data());
        const std::string derived_mc = hexa(derived_commitment);

        guard_output_collisions(w, tx);
        if (preview) {
          UniValue p(UniValue::VOBJ);
          p.pushKV("preview", true);
          p.pushKV("mint_commitment", derived_mc);
          p.pushKV("locked_units", int64_t(tx.a_lock));
          p.pushKV("chain_id", hexa(tx.chain_id));
          p.pushKV("mint_selector", int64_t(br.mint_selector));
          p.pushKV("fee_units", int64_t(tx.fee));
          p.pushKV("change_units", int64_t(change_units));
          p.pushKV("inputs", int64_t(tx.inputs.size()));
          p.pushKV("outputs", int64_t(tx.outputs.size()));
          p.pushKV("nonce", hexa(br.nonce));
          if (spends_withheld_risk(w, tx))
            p.pushKV("recovery_warning", RECOVERY_WARNING);
          return p;
        }
        if (!expected_mc.empty() && expected_mc != derived_mc)
          throw JSONRPCError(
              RPC_INVALID_PARAMETER,
              "BRIDGE_PREVIEW_MISMATCH: the lock's mint_commitment changed since review — re-review before locking");
        guard_inputs_unused(w, tx);
        guard_inputs_not_quarantined(w, tx);
        guard_withheld_risk(w, tx, armed_recovery_risk(req, 6));
        guard_inputs_no_pending_spend(w, tx);
        require_sign_freshness(w, tip);
        SignedTx st = sign_tx(tx, *w.km, w.digest, w.signer.get());
        backup_signed_transaction(w, tx);
        const std::vector<uint8_t> wire = w.serialize_signed ? w.serialize_signed(st) : std::vector<uint8_t>{};
        std::string status = "signed (no serializer wired)";
        if (w.serialize_signed) {
          try {
            persist_wire(w, hexa(st.txid), wire);
            w.chain->broadcast(wire);
            status = "broadcast to node";
            for (const auto& in : tx.inputs)
              w.pending_spends.insert(in.coin.commitment);
            if (w.km && change_is_own && !tx.outputs.empty() && tx.outputs.back().owner == br.change_owner) {
              w.km->commit_change_address();
              w.tracker->watch_owner(br.change_owner);
            }
            record_outbound(w, hexa(st.txid), uint64_t(amount), "bridge", "bridge lock");
          } catch (const std::exception& e) {
            wlog(LogLevel::Info, "bridgelock", std::string("REJECTED: ") + e.what());
            throw JSONRPCError(RPC_TRANSACTION_REJECTED, std::string("broadcast rejected: ") + e.what());
          }
        }
        wlog(LogLevel::Info,
             "bridgelock",
             "a_lock=" + std::to_string(amount) + "u chain=" + hexa(br.chain_id).substr(0, 16) + " mint_selector=" +
                 std::to_string(br.mint_selector) + " txid=" + hexa(st.txid).substr(0, 16) + "… [" + status + "]");
        UniValue r(UniValue::VOBJ);
        r.pushKV("txid", hexa(st.txid));
        r.pushKV("mint_commitment", derived_mc);
        r.pushKV("nonce", hexa(br.nonce));
        r.pushKV("nonce_leaf", int64_t(tx_leaf));
        r.pushKV("locked_units", int64_t(tx.a_lock));
        r.pushKV("chain_id", hexa(tx.chain_id));
        r.pushKV("fee_units", int64_t(tx.fee));
        r.pushKV("inputs", int64_t(tx.inputs.size()));
        r.pushKV("outputs", int64_t(tx.outputs.size()));
        r.pushKV("wire_bytes", int64_t(wire.size()));
        r.pushKV("status", status);
        if (spends_withheld_risk(w, tx))
          r.pushKV("recovery_warning", RECOVERY_WARNING);
        return r;
      }};
}

RPCMethod listmaturing() {
  return RPCMethod{"listmaturing",
                   "Coinbase coins still maturing (x/128).\n",
                   {},
                   RPCResult{RPCResult::Type::ARR,
                             "",
                             "",
                             {{RPCResult::Type::OBJ,
                               "",
                               "",
                               {
                                   {RPCResult::Type::NUM, "amount_units", ""},
                                   {RPCResult::Type::NUM, "maturity", "blocks matured so far (x in x/128)"},
                                   {RPCResult::Type::NUM, "blocks_remaining", ""},
                               }}}},
                   RPCExamples{HelpExampleCli("listmaturing", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     require_unlocked(w);
                     const uint64_t tip = sync_logged(w);
                     std::vector<Coin> mat;
                     for (const auto& c : w.tracker->coins())
                       if (c.coinbase && !c.spent && !c.mature(tip))
                         mat.push_back(c);
                     std::sort(mat.begin(), mat.end(), [tip](const Coin& a, const Coin& b) {
                       return a.maturity_progress(tip) > b.maturity_progress(tip);
                     });
                     UniValue arr(UniValue::VARR);
                     for (const auto& c : mat) {
                       const uint64_t prog = c.maturity_progress(tip);
                       UniValue o(UniValue::VOBJ);
                       o.pushKV("amount_units", int64_t(c.amount));
                       o.pushKV("maturity", int64_t(prog));
                       o.pushKV("blocks_remaining", int64_t(uint64_t(COINBASE_MATURITY_BLOCKS) - prog));
                       arr.push_back(o);
                     }
                     return arr;
                   }};
}

RPCMethod gethistory() {
  return RPCMethod{
      "gethistory",
      "Wallet history: outbound sends/bridge-outs (direction 'out', from the local\n"
      "ledger recorded at broadcast) followed by received coins (direction 'in', re-derived\n"
      "from the chain). Newest first within each group.\n",
      {},
      RPCResult{
          RPCResult::Type::ARR,
          "",
          "",
          {{RPCResult::Type::OBJ,
            "",
            "",
            {
                {RPCResult::Type::STR_HEX, "txid", ""},
                {RPCResult::Type::STR, "direction", "'in' | 'out'"},
                {RPCResult::Type::NUM, "amount_units", ""},
                {RPCResult::Type::NUM, "height", ""},
                {RPCResult::Type::NUM, "time", "0 (block time not tracked)"},
                {RPCResult::Type::STR, "counterparty", "'' (not tracked on a memo-less chain)"},
                {RPCResult::Type::STR,
                 "status",
                 "out: pending | dropped | confirming | settled | expired | replaced | unknown; in: maturing | confirming | settled"},
                {RPCResult::Type::STR, "kind", true, "out only: 'send' | 'bridge'"},
                {RPCResult::Type::NUM, "depth", true, "blocks since inclusion (confirming/settled/in)"},
                {RPCResult::Type::NUM, "expiry_height", true, "out only: the signed tx's expiry height"},
                {RPCResult::Type::NUM,
                 "release_height",
                 true,
                 "out, expired only: the scanned height at which the frozen inputs are released"},
                {RPCResult::Type::BOOL,
                 "in_mempool",
                 true,
                 "out, pending/dropped: whether the node holds the tx (absent if the node could not be asked)"},
                {RPCResult::Type::BOOL, "resendable", true, "out only: `rebroadcast` can re-emit it byte-identically"},
            }}}},
      RPCExamples{HelpExampleCli("gethistory", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_unlocked(w);
        const uint64_t tip = sync_logged(w);
        std::optional<std::set<std::string>> mem;
        if (w.chain) {
          try {
            std::set<std::string> m;
            for (const auto& t : w.chain->get_mempool())
              m.insert(hexa(t.txid));
            mem = std::move(m);
          } catch (const std::exception&) {
            mem.reset();
          }
        }
        const auto statuses = outbound_payment_statuses(w, tip, mem);
        UniValue arr(UniValue::VARR);
        std::vector<OutboundTx> ob = w.outbound;
        std::sort(ob.begin(), ob.end(), [](const OutboundTx& a, const OutboundTx& b) { return a.time > b.time; });
        for (const auto& e : ob) {
          UniValue o(UniValue::VOBJ);
          o.pushKV("txid", e.txid);
          o.pushKV("direction", "out");
          o.pushKV("kind", e.kind);
          o.pushKV("amount_units", int64_t(e.amount));
          auto st = statuses.find(e.txid);
          const PaymentStatus ps = st == statuses.end() ? PaymentStatus{"unknown"} : st->second;
          o.pushKV("height", int64_t(ps.height));
          o.pushKV("time", int64_t(e.time));
          o.pushKV("counterparty", e.counterparty);
          o.pushKV("status", ps.status);
          if (ps.height)
            o.pushKV("depth", int64_t(ps.depth));
          if (ps.expiry_height)
            o.pushKV("expiry_height", int64_t(ps.expiry_height));
          if (ps.release_height)
            o.pushKV("release_height", int64_t(ps.release_height));
          if (ps.in_mempool >= 0)
            o.pushKV("in_mempool", ps.in_mempool == 1);
          o.pushKV("resendable", ps.resendable);
          arr.push_back(o);
        }
        std::vector<Coin> coins = w.tracker->coins();
        std::sort(coins.begin(), coins.end(), [](const Coin& a, const Coin& b) { return a.height > b.height; });
        for (const auto& c : coins) {
          UniValue o(UniValue::VOBJ);
          o.pushKV("txid", hexa(c.txid));
          o.pushKV("direction", "in");
          if (const uint32_t d = w.tracker->duplicate_sightings(c.commitment))
            o.pushKV("duplicate_payments", int64_t(d));
          o.pushKV("amount_units", int64_t(c.amount));
          o.pushKV("height", int64_t(c.height));
          o.pushKV("time", int64_t(0));
          o.pushKV("counterparty", "");
          const uint64_t depth = tip >= c.height ? tip - c.height : 0;
          o.pushKV("depth", int64_t(depth));
          o.pushKV("status",
                   c.coinbase && depth < g_coinbase_maturity ? "maturing"
                   : depth < CONFIRM_DEPTH_D                 ? "confirming"
                                                             : "settled");
          arr.push_back(o);
        }
        return arr;
      }};
}

RPCMethod getreceipt() {
  return RPCMethod{"getreceipt",
                   "Exportable receipt (full opening) for a tx by txid. For an OUTBOUND send/bridge this is the\n"
                   "PAYMENT output's opening (owner + salt + amount) — hand it to the recipient so they can find and\n"
                   "redeem their coin on this commitment chain. For a received coin, its own opening.\n",
                   {{"txid", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the creating tx's id"}},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::STR_HEX, "txid", ""},
                                 {RPCResult::Type::NUM, "vout", ""},
                                 {RPCResult::Type::NUM, "amount_units", ""},
                                 {RPCResult::Type::STR_HEX, "owner", ""},
                                 {RPCResult::Type::STR_HEX, "salt", ""},
                                 {RPCResult::Type::STR_HEX, "commitment", ""},
                                 {RPCResult::Type::STR, "direction", "'out' (payment receipt) | 'in' (received coin)"},
                             }},
                   RPCExamples{HelpExampleCli("getreceipt", "\"<txid>\"")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     require_unlocked(w);
                     const std::string txid = req.params[0].get_str();
                     for (const auto& e : w.outbound) {
                       if (e.txid != txid)
                         continue;
                       if (e.pay_owner.empty() || e.pay_salt.empty())
                         throw JSONRPCError(
                             RPC_INVALID_ADDRESS_OR_KEY,
                             "this send predates receipt recording (no stored payment opening); only sends made "
                             "by this build can export a receipt");
                       Hash owner{}, salt{}, c{};
                       const std::vector<unsigned char> ob = ParseHex(e.pay_owner), sb = ParseHex(e.pay_salt);
                       if (ob.size() == 48)
                         std::copy(ob.begin(), ob.end(), owner.begin());
                       if (sb.size() == 48)
                         std::copy(sb.begin(), sb.end(), salt.begin());
                       if (specie_commit(e.amount, owner.data(), salt.data(), c.data()) != SPECIE_SIG_VALID)
                         throw JSONRPCError(RPC_MISC_ERROR, "commit failed");
                       UniValue o(UniValue::VOBJ);
                       o.pushKV("txid", txid);
                       o.pushKV("vout", int64_t(0));
                       o.pushKV("amount_units", int64_t(e.amount));
                       o.pushKV("owner", e.pay_owner);
                       o.pushKV("salt", e.pay_salt);
                       o.pushKV("commitment", hexa(c));
                       o.pushKV("direction", "out");
                       return o;
                     }
                     sync_logged(w);
                     for (const auto& c : w.tracker->coins()) {
                       if (hexa(c.txid) != txid)
                         continue;
                       UniValue o(UniValue::VOBJ);
                       o.pushKV("txid", hexa(c.txid));
                       o.pushKV("vout", int64_t(c.vout));
                       o.pushKV("amount_units", int64_t(c.amount));
                       o.pushKV("owner", hexa(c.owner));
                       o.pushKV("salt", hexa(c.salt));
                       o.pushKV("commitment", hexa(c.commitment));
                       o.pushKV("direction", "in");
                       return o;
                     }
                     throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "no receipt for that txid");
                   }};
}

}

UniValue consolidation_status(WalletContext& w) {
  require_unlocked(w);
  const uint64_t tip = sync_logged(w);
  const auto spend = unattended_pool(w, tip);
  ConsolidationPlanner planner(*w.salts);
  ConsolidationBudget budget;
  budget.height = tip;
  budget.base_fee = w.chain ? w.chain->get_base_fee() : 0;
  const ConsolidationPlan plan = planner.plan(spend, w.km->active_root(), budget);
  UniValue r(UniValue::VOBJ);
  r.pushKV("coin_count", int64_t(spend.size()));
  r.pushKV("rounds", int64_t(plan.rounds));
  r.pushKV("txs", int64_t(plan.txs.size()));
  r.pushKV("total_fee_units", int64_t(plan.total_fee));
  r.pushKV("projected_coin_count", int64_t(plan.projected_coin_count));
  return r;
}

namespace {

RPCMethod consolidationstatus() {
  return RPCMethod{"consolidationstatus",
                   "Plan (don't execute) consolidation down to one coin.\n",
                   {},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::NUM, "coin_count", ""},
                                 {RPCResult::Type::NUM, "rounds", ""},
                                 {RPCResult::Type::NUM, "txs", ""},
                                 {RPCResult::Type::NUM, "total_fee_units", ""},
                                 {RPCResult::Type::NUM, "projected_coin_count", ""},
                             }},
                   RPCExamples{HelpExampleCli("consolidationstatus", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     return consolidation_status(EnsureWalletContext(req.context));
                   }};
}

RPCMethod consolidate() {
  return RPCMethod{
      "consolidate",
      "Execute consolidation. Intra-block chaining is prohibited, so each call\n"
      "broadcasts only round 0 (later rounds spend its outputs, live next block). Operates ONLY\n"
      "on the unattended-safe pool (never a withheld-risk / pre-restore coin), so it takes no\n"
      "recovery-risk arming — such coins are consolidated after they clear, via a normal send.\n",
      {},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::NUM, "coin_count", ""},
                    {RPCResult::Type::NUM, "rounds", ""},
                    {RPCResult::Type::NUM, "txs", ""},
                    {RPCResult::Type::NUM, "total_fee_units", ""},
                    {RPCResult::Type::NUM, "projected_coin_count", ""},
                }},
      RPCExamples{HelpExampleCli("consolidate", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        refresh_signing_replicas(w);
        const uint64_t tip = sync_logged(w);
        const auto spend = unattended_pool(w, tip);
        std::map<Hash, std::vector<Coin>> by_commitment;
        for (const auto& c : spend)
          by_commitment[c.commitment].push_back(c);
        ConsolidationPlanner planner(*w.salts);
        ConsolidationBudget budget;
        budget.height = tip;
        budget.base_fee = w.chain ? w.chain->get_base_fee() : 0;
        const ConsolidationPlan plan = planner.plan(spend, w.km->active_root(), budget);
        int sent = 0;
        for (const auto& ct : plan.txs) {
          if (ct.round != 0)
            continue;
          Tx tx;
          bool ok = true;
          for (const auto& ic : ct.input_commitments) {
            auto it = by_commitment.find(ic);
            if (it == by_commitment.end() || it->second.empty()) {
              ok = false;
              break;
            }
            tx.inputs.push_back(TxIn{it->second.back()});
            it->second.pop_back();
          }
          if (!ok)
            continue;
          TxOut out;
          out.amount = ct.output_amount;
          out.owner = w.km->commit_change_address();
          if (auto ip0 = tx.inputs.empty() ? std::nullopt : w.km->locate_owner(tx.inputs[0].coin.owner);
              ip0 && w.signer)
            out.salt = specie::wallet::derive_recipient_salt(w.km->derive_path_seed(ip0->first, ip0->second),
                                                             uint32_t(w.signer->next_leaf_for(ip0->first, ip0->second)),
                                                             0);
          else
            out.salt = w.salts->next();
          w.tracker->watch_owner(out.owner);
          tx.outputs.push_back(out);
          tx.fee = ct.fee;
          tx.expiry_height = tip + EXPIRY_DELTA_BLOCKS;
          specie::walletd::stamp_signing_domain(tx, w.net, tip);
          guard_output_collisions(w, tx);
          guard_inputs_unused(w, tx);
          guard_inputs_not_quarantined(w, tx);
          guard_withheld_risk(w, tx, false);
          guard_inputs_no_pending_spend(w, tx);
          require_sign_freshness(w, tip);
          SignedTx st;
          try {
            st = sign_tx(tx, *w.km, w.digest, w.signer.get());
          } catch (const AlreadyBoundToOther&) {
            throw JSONRPCError(RPC_WALLET_ERROR,
                               "COIN_FROZEN: a consolidation input's one-time key was already bound to a spend "
                               "(re-signing discloses it). Use `rebroadcast` for the original transaction.");
          }
          backup_signed_transaction(w, tx);
          if (w.serialize_signed) {
            const std::vector<uint8_t> wire = w.serialize_signed(st);
            try {
              persist_wire(w, hexa(st.txid), wire);
              w.chain->broadcast(wire);
              ++sent;
              for (const auto& in : tx.inputs)
                w.pending_spends.insert(in.coin.commitment);
            } catch (const std::exception& e) {
              throw JSONRPCError(RPC_TRANSACTION_REJECTED,
                                 std::string("consolidation broadcast rejected: ") + e.what());
            }
          }
        }
        wlog(LogLevel::Info,
             "consolidate",
             "broadcast " + std::to_string(sent) + " round-0 tx(s) of " + std::to_string(plan.txs.size()) + " planned");
        return consolidation_status(w);
      }};
}

// Reserve enough outputs even if a later block charges the minimum realized fee.
uint32_t sweep_output_count(uint64_t value) {
  return uint32_t(std::max<uint64_t>(1, (value + A_MAX - 1) / A_MAX));
}

UniValue sweep_selected(WalletContext& w,
                        const std::vector<Coin>& sel,
                        size_t considered,
                        uint64_t tip,
                        uint64_t base_fee,
                        bool allow_risk) {
  uint64_t sum = 0;
  Tx tx;
  for (const auto& c : sel) {
    tx.inputs.push_back(TxIn{c});
    sum += c.amount;
  }
  const uint32_t outputs = sweep_output_count(sum);
  if (outputs > MAX_OUTPUTS)
    throw JSONRPCError(RPC_WALLET_ERROR, "TWIN_OUTPUT_LIMIT: sweep exceeds the available output capacity");
  tx.fee = fee_ceiling_for(sel.size(), outputs, base_fee) + security_fee_ceiling(sum, tip);
  tx.expiry_height = tip + EXPIRY_DELTA_BLOCKS;
  specie::walletd::stamp_signing_domain(tx, w.net, tip);
  const uint64_t fixed = sum / outputs;
  if (tx.fee > uint64_t(A_MAX) || fixed < tx.fee + uint64_t(FLOOR_UNITS))
    throw JSONRPCError(RPC_WALLET_ERROR, "NOTHING_TO_SWEEP: swept value does not clear fee + FLOOR + security fee");
  const auto owner = w.km->peek_change().owner;
  const auto path = w.km->locate_owner(sel.front().owner);
  for (uint32_t j = 0; j < outputs; ++j) {
    // Give each fixed output one extra unit until the remainder is exhausted. This keeps
    // every output within A_MAX even when the total fills every output to capacity.
    const uint64_t share = fixed + (j < sum % outputs ? 1 : 0);
    TxOut out;
    out.amount = j + 1 == outputs ? share - tx.fee : share;
    out.owner = owner;
    if (path && w.signer)
      out.salt = derive_recipient_salt(w.km->derive_path_seed(path->first, path->second),
                                       uint32_t(w.signer->next_leaf_for(path->first, path->second)),
                                       j);
    else
      out.salt = w.salts->next();
    tx.outputs.push_back(out);
  }

  guard_output_collisions(w, tx);
  guard_inputs_unused(w, tx);
  guard_inputs_not_quarantined(w, tx);
  guard_withheld_risk(w, tx, allow_risk);
  guard_inputs_no_pending_spend(w, tx);
  require_sign_freshness(w, tip);
  w.km->commit_change_address();
  w.tracker->watch_owner(owner);
  SignedTx st;
  try {
    st = sign_tx(tx, *w.km, w.digest, w.signer.get(), true);
  } catch (const AlreadyBoundToOther&) {
    throw JSONRPCError(
        RPC_WALLET_ERROR,
        "COIN_FROZEN: this owner's one-time key was already bound to a different spend. Use rebroadcast.");
  }
  backup_signed_transaction(w, tx);
  if (w.serialize_signed) {
    const std::vector<uint8_t> wire = w.serialize_signed(st);
    try {
      persist_wire(w, hexa(st.txid), wire);
      w.chain->broadcast(wire);
      for (const auto& in : tx.inputs)
        w.pending_spends.insert(in.coin.commitment);
    } catch (const std::exception& e) {
      throw JSONRPCError(RPC_TRANSACTION_REJECTED, std::string("sweep broadcast rejected: ") + e.what());
    }
  }
  wlog(LogLevel::Info,
       "sweepowner",
       "swept " + std::to_string(sel.size()) + " coin(s), " + std::to_string(considered - sel.size()) + " stranded");
  UniValue r(UniValue::VOBJ);
  r.pushKV("txid", hexa(st.txid));
  r.pushKV("swept_coins", int64_t(sel.size()));
  r.pushKV("swept_units", int64_t(sum));
  r.pushKV("stranded_coins", int64_t(considered - sel.size()));
  return r;
}

void sweep_ready_twins(WalletContext& w, uint64_t tip) {
  if (!w.km || !w.signer || !w.serialize_signed || !w.salts || !w.tracker->duplicate_commitments() || backup_pending(w))
    return;
  std::map<Hash, std::vector<Coin>> groups;
  for (const auto& coin : unattended_pool(w, tip))
    if (w.tracker->live_count(coin.commitment) > 1)
      groups[coin.commitment].push_back(coin);
  if (groups.empty())
    return;
  const auto base_fee = w.chain->get_base_fee();
  for (const auto& [commitment, group] : groups) {
    if (group.size() != w.tracker->live_count(commitment) || group.size() > size_t(MAX_INPUTS))
      continue;
    const auto outputs = sweep_output_count(group.front().amount * group.size());
    const auto selected = select_sweep(group, tip, outputs, base_fee);
    if (selected.size() == group.size()) {
      refresh_signing_replicas(w);
      sweep_selected(w, selected, group.size(), tip, base_fee, false);
      return;
    }
  }
}

RPCMethod sweepowner() {
  return RPCMethod{
      "sweepowner",
      "One-shot sweep of a reused/planted address (spec planted). An address handed out more than once\n"
      "may rest several coins under its single one-time key; the ONLY safe multi-coin spend is a single\n"
      "transaction. Rescans, selects the safe subset (depth >= D, deduped, most-valuable subset fitting\n"
      "output capacity, <= MAX_INPUTS), then builds + signs + broadcasts ONE tx to a fresh self address.\n"
      "Coins not included (sub-D, beyond capacity, or planted after signing) remain STRANDED.\n",
      {{"address", RPCArg::Type::STR, RPCArg::Optional::NO, "the reused bech32m address to sweep"},
       {"allow_recovery_risk",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "explicitly arm sweeping a pre-restore, non-vault-cleared coin (withheld-signature race); default false = refuse"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR_HEX, "txid", ""},
                    {RPCResult::Type::NUM, "swept_coins", "inputs included in the sweep"},
                    {RPCResult::Type::NUM, "swept_units", "value recovered (before fee)"},
                    {RPCResult::Type::NUM, "stranded_coins", "coins at the owner NOT swept (sub-D / capacity / dust)"},
                }},
      RPCExamples{HelpExampleCli("sweepowner", "\"rspc1…\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        auto owner = decode_address(w.net, req.params[0].get_str());
        if (!owner)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "INVALID_ADDRESS: not a valid bech32m address");
        refresh_signing_replicas(w);
        const uint64_t tip = sync_logged(w);
        if (auto p = w.km->locate_owner(*owner); p && w.km->leaves_remaining_at(p->first, p->second) == 0)
          throw JSONRPCError(RPC_WALLET_ERROR,
                             "OWNER_EXHAUSTED: this address's key tree is fully spent — no leaf remains to safely "
                             "sign a sweep, so its remaining coins are permanently stranded.");
        std::vector<Coin> at;
        for (const auto& c : w.tracker->coins())
          if (c.owner == *owner && !c.spent && c.height <= tip && !coin_committed(w, c))
            at.push_back(c);
        const uint64_t base_fee = w.chain ? w.chain->get_base_fee() : 0;
        uint32_t outputs = 1;
        std::map<Hash, uint64_t> totals;
        for (const auto& coin : at) {
          totals[coin.commitment] += coin.amount;
          outputs = std::max(outputs, sweep_output_count(totals[coin.commitment]));
        }
        const std::vector<Coin> sel = specie::wallet::select_sweep(at, tip, outputs, base_fee);
        if (sel.empty())
          throw JSONRPCError(RPC_WALLET_ERROR,
                             "NOTHING_TO_SWEEP: no coins at this address clear the confirmation gate at a value worth "
                             "their fee (or none are planted). Coins shallower than D are excluded by design.");

        return sweep_selected(w, sel, at.size(), tip, base_fee, armed_recovery_risk(req, 1));
      }};
}

RPCMethod decodeinvoice() {
  return RPCMethod{"decodeinvoice",
                   "Parse a specie: payment URI into address + amount + salt.\n",
                   {{"uri", RPCArg::Type::STR, RPCArg::Optional::NO, "specie:<addr>?amount=<coins>&salt=<hex>"}},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::STR, "address", ""},
                                 {RPCResult::Type::NUM, "amount_units", ""},
                                 {RPCResult::Type::STR_HEX, "salt", ""},
                             }},
                   RPCExamples{HelpExampleCli("decodeinvoice", "\"specie:rspc1...?amount=1&salt=...\"")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     std::string uri = req.params[0].get_str();
                     const std::string pfx = "specie:";
                     if (uri.rfind(pfx, 0) != 0)
                       throw JSONRPCError(RPC_INVALID_PARAMETER, "not a specie: URI");
                     std::string rest = uri.substr(pfx.size());
                     std::string addr = rest, query;
                     const auto q = rest.find('?');
                     if (q != std::string::npos) {
                       addr = rest.substr(0, q);
                       query = rest.substr(q + 1);
                     }
                     if (!decode_address(w.net, addr))
                       throw JSONRPCError(RPC_INVALID_PARAMETER, "invalid address in URI");
                     std::string amount_str, salt_hex;
                     for (size_t pos = 0; pos < query.size();) {
                       const auto amp = query.find('&', pos);
                       const std::string kv =
                           query.substr(pos, amp == std::string::npos ? std::string::npos : amp - pos);
                       const auto eq = kv.find('=');
                       if (eq != std::string::npos) {
                         const std::string k = kv.substr(0, eq), v = kv.substr(eq + 1);
                         if (k == "amount")
                           amount_str = v;
                         else if (k == "salt") {
                           decode_invoice_salt(v);
                           salt_hex = v;
                         }
                       }
                       if (amp == std::string::npos)
                         break;
                       pos = amp + 1;
                     }
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("address", addr);
                     r.pushKV("amount_units", int64_t(amount_str.empty() ? 0 : coins_to_units(amount_str)));
                     r.pushKV("salt", salt_hex);
                     return r;
                   }};
}

RPCMethod bumpfee() {
  return RPCMethod{"bumpfee",
                   "DISABLED — unsupported for one-time signatures. RBF re-signs the SAME inputs over a new\n"
                   "dig(tx); a one-time WOTS+ key signed twice is recoverable, so bumping a fee would disclose the\n"
                   "key and let the funds be stolen (spec rule wr:rbf). There is also no CPFP: the node's mempool is\n"
                   "non-chaining (membership consults ONLY the confirmed state, never the pool), so a child can't\n"
                   "spend an unconfirmed parent output. To unstick a payment, re-broadcast it unchanged with\n"
                   "`rebroadcast` (safe replay, no re-sign); a tx never gets underpriced into limbo under the\n"
                   "protocol fee policy.\n",
                   {{"txid", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "(ignored)"},
                    {"new_fee", RPCArg::Type::NUM, RPCArg::Optional::NO, "(ignored)"}},
                   RPCResult{RPCResult::Type::OBJ, "", "", {{RPCResult::Type::STR, "error", ""}}},
                   RPCExamples{HelpExampleCli("bumpfee", "\"<txid>\" 100")},
                   [](const RPCMethod&, const JSONRPCRequest&) -> UniValue {
                     throw JSONRPCError(
                         RPC_METHOD_NOT_FOUND,
                         "bumpfee is disabled: RBF would re-sign one-time WOTS+ keys (key disclosure / theft), and "
                         "CPFP is unsupported (the node's mempool is non-chaining). To unstick a payment, re-broadcast "
                         "it unchanged with `rebroadcast` — safe replay, no re-signing.");
                   }};
}

RPCMethod generatemnemonic() {
  return RPCMethod{"generatemnemonic",
                   "Recovery phrase. walletd is seed-configured at launch; reports that.\n",
                   {},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::STR, "mnemonic", ""},
                                 {RPCResult::Type::NUM, "words", ""},
                                 {RPCResult::Type::STR, "note", ""},
                             }},
                   RPCExamples{HelpExampleCli("generatemnemonic", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("mnemonic", "");
                     r.pushKV("words", int64_t(0));
                     r.pushKV("note",
                              "This walletd is provisioned from its configured BIP39 seed; the XMSS key "
                              "was generated at daemon start. No new recovery phrase is created here.");
                     return r;
                   }};
}

RPCMethod startkeygen() {
  return RPCMethod{"startkeygen",
                   "Keygen status. The daemon generates the key at startup, so this reflects it.\n",
                   {{"address_index", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "account address index"}},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::NUM, "job", ""},
                                 {RPCResult::Type::NUM, "progress_bp", "0..10000"},
                                 {RPCResult::Type::BOOL, "done", ""},
                             }},
                   RPCExamples{HelpExampleCli("startkeygen", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     require_keys(w);
                     const bool ready = w.km->has_root(w.km->active_index());
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("job", int64_t(1));
                     r.pushKV("progress_bp", int64_t(ready ? 10000 : 0));
                     r.pushKV("done", ready);
                     return r;
                   }};
}

RPCMethod keygenstatus() {
  return RPCMethod{"keygenstatus",
                   "Poll a keygen job (the daemon's key is generated at startup).\n",
                   {{"job", RPCArg::Type::NUM, RPCArg::Optional::NO, "job id from startkeygen"}},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::NUM, "job", ""},
                                 {RPCResult::Type::NUM, "progress_bp", ""},
                                 {RPCResult::Type::BOOL, "done", ""},
                             }},
                   RPCExamples{HelpExampleCli("keygenstatus", "1")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     require_unlocked(w);
                     const bool ready = w.km->has_root(w.km->active_index());
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("job", req.params[0].isNull() ? int64_t(1) : req.params[0].getInt<int64_t>());
                     r.pushKV("progress_bp", int64_t(ready ? 10000 : 0));
                     r.pushKV("done", ready);
                     return r;
                   }};
}

RPCMethod minetowallet() {
  return RPCMethod{
      "minetowallet",
      "REGTEST. Mine nblocks coinbase blocks to this wallet's ACTIVE change address (demo\n"
      "funding). The blocks share that one address (it advances only at retirement, not per\n"
      "block) — under the 3-coord model that is SAFE: every coinbase is spent from a fresh\n"
      "one-time LEAF of the address's tree, so the coins stay independently spendable.\n",
      {{"nblocks", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "blocks to mine (default 1)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::NUM, "height", "tip height after mining"},
                    {RPCResult::Type::STR_HEX, "owner", "the last owner Word funded"},
                    {RPCResult::Type::ARR,
                     "owners",
                     "owner funded per block (the active change owner; same across blocks until retirement)",
                     {{RPCResult::Type::STR_HEX, "", ""}}},
                    {RPCResult::Type::ARR, "blocks", "mined block hashes", {{RPCResult::Type::STR_HEX, "", ""}}},
                }},
      RPCExamples{HelpExampleCli("minetowallet", "1")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_regtest(w);
        require_keys(w);
        if (!w.km->has_root(w.km->active_index()))
          throw JSONRPCError(RPC_INVALID_REQUEST, "no active address; run keygen");
        const int nblocks = req.params[0].isNull() ? 1 : req.params[0].getInt<int>();
        if (nblocks < 1)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "nblocks must be >= 1");
        if (nblocks > MAX_MINE_PER_CALL)
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "nblocks too large (max " + std::to_string(MAX_MINE_PER_CALL) +
                                 " per call; call again for more)");
        UniValue blocks(UniValue::VARR), owners(UniValue::VARR);
        uint64_t tip = 0;
        std::string last_owner_hex;
        for (int i = 0; i < nblocks; i++) {
          const OwnerRoot owner = w.km->commit_change_address();
          w.tracker->watch_owner(owner);
          last_owner_hex = hexa(owner);
          specie::wallet::MineResult mr;
          try {
            mr = w.chain->mine_to_owner(last_owner_hex, 1);
          } catch (const std::exception& e) {
            wlog(LogLevel::Info, "mine", "FAILED at block " + std::to_string(i) + ": " + e.what());
            throw JSONRPCError(RPC_MISC_ERROR, std::string("mine failed (regtest only): ") + e.what());
          }
          tip = mr.height;
          for (const auto& h : mr.block_hashes)
            blocks.push_back(h);
          owners.push_back(last_owner_hex);
        }
        persist_watchonly(w);
        wlog(LogLevel::Info,
             "mine",
             "nblocks=" + std::to_string(nblocks) + " to the active change address -> new tip " + std::to_string(tip));
        UniValue r(UniValue::VOBJ);
        r.pushKV("height", int64_t(tip));
        r.pushKV("owner", last_owner_hex);
        r.pushKV("owners", owners);
        r.pushKV("blocks", blocks);
        return r;
      }};
}

RPCMethod generatetoaddress() {
  return RPCMethod{
      "generatetoaddress",
      "REGTEST. Mine nblocks paying a bech32m address (Bitcoin-compatible). walletd decodes the\n"
      "address to its owner Word (the node takes Words, not addresses); the first block drains the\n"
      "mempool, so pending sends/bridges settle too.\n",
      {{"address", RPCArg::Type::STR, RPCArg::Optional::NO, "recipient bech32m address"},
       {"nblocks", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "blocks to mine (default 1)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::NUM, "height", "tip after mining"},
                 {RPCResult::Type::STR_HEX, "owner", "the owner Word funded"},
                 {RPCResult::Type::ARR, "blocks", "mined block hashes", {{RPCResult::Type::STR_HEX, "", ""}}}}},
      RPCExamples{HelpExampleCli("generatetoaddress", "\"rspc1…\" 1")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_regtest(w);
        auto owner = decode_address(w.net, req.params[0].get_str());
        if (!owner)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "INVALID_ADDRESS: not a valid bech32m address for this network");
        const std::string owner_hex = hexa(*owner);
        const int nblocks = req.params[1].isNull() ? 1 : req.params[1].getInt<int>();
        if (nblocks < 1 || nblocks > MAX_MINE_PER_CALL)
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "nblocks out of range (1.." + std::to_string(MAX_MINE_PER_CALL) +
                                 " per call; call again for more)");
        specie::wallet::MineResult mr;
        try {
          mr = w.chain->mine_to_owner(owner_hex, nblocks);
        } catch (const std::exception& e) {
          throw JSONRPCError(RPC_MISC_ERROR, std::string("generatetoaddress failed (regtest only): ") + e.what());
        }
        wlog(LogLevel::Info,
             "generate",
             "nblocks=" + std::to_string(nblocks) + " to " + req.params[0].get_str().substr(0, 18) + "… -> tip " +
                 std::to_string(mr.height));
        UniValue blocks(UniValue::VARR);
        for (const auto& h : mr.block_hashes)
          blocks.push_back(h);
        UniValue r(UniValue::VOBJ);
        r.pushKV("height", int64_t(mr.height));
        r.pushKV("owner", owner_hex);
        r.pushKV("blocks", blocks);
        return r;
      }};
}

RPCMethod exportwatchonly() {
  return RPCMethod{"exportwatchonly",
                   "Export the public keychain manifest (watch-only / backup metadata; no secret).\n",
                   {},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::STR, "network", ""},
                                 {RPCResult::Type::NUM, "account", ""},
                                 {RPCResult::Type::NUM, "active_index", ""},
                                 {RPCResult::Type::NUM, "range_lo", ""},
                                 {RPCResult::Type::NUM, "range_hi", ""},
                                 {RPCResult::Type::ARR,
                                  "roots",
                                  "",
                                  {{RPCResult::Type::OBJ,
                                    "",
                                    "",
                                    {{RPCResult::Type::NUM, "index", ""}, {RPCResult::Type::STR_HEX, "owner", ""}}}}},
                                 {RPCResult::Type::STR_HEX, "manifest_hex", "the serialized, checksummed manifest"},
                             }},
                   RPCExamples{HelpExampleCli("exportwatchonly", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     require_keys(w);
                     const KeychainManifest m = w.km->export_manifest(w.net);
                     const std::vector<uint8_t> bytes = serialize_manifest(m);
                     UniValue roots(UniValue::VARR);
                     for (const auto& rt : m.roots) {
                       UniValue o(UniValue::VOBJ);
                       o.pushKV("index", int64_t(rt.index));
                       o.pushKV("owner", hexa(rt.owner));
                       roots.push_back(o);
                     }
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("network", std::string(hrp_for(w.net)));
                     r.pushKV("account", int64_t(m.account));
                     r.pushKV("active_index", int64_t(m.active_index));
                     r.pushKV("range_lo", int64_t(m.range_lo));
                     r.pushKV("range_hi", int64_t(m.range_hi));
                     r.pushKV("roots", roots);
                     r.pushKV("manifest_hex", hex(bytes.data(), bytes.size()));
                     return r;
                   }};
}

RPCMethod walletunlock() {
  return RPCMethod{
      "walletunlock",
      "Decrypt the at-rest seed with the passphrase and unlock signing.\n",
      {{"passphrase", RPCArg::Type::STR, RPCArg::Optional::NO, "the wallet passphrase"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::BOOL, "unlocked", ""}, {RPCResult::Type::STR, "address", "active address"}}},
      RPCExamples{HelpExampleCli("walletunlock", "\"<passphrase>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        if (w.km)
          throw JSONRPCError(RPC_WALLET_ALREADY_UNLOCKED, "wallet already unlocked");
        throw_if_passphrase_cooldown(w);
        std::string err;
        if (!wallet_unlock(w, req.params[0].get_str(), err)) {
          if (specie::walletd::unlock_failure_is_demo_refusal(err) || err.starts_with("SEED_NETWORK_MISMATCH:") ||
              err.starts_with("DEVICE_ENROLMENT_REQUIRED:") || err.starts_with("SIGNER_BUSY:"))
            throw JSONRPCError(RPC_WALLET_ERROR, err);
          note_passphrase_miss(w);
          throw JSONRPCError(RPC_WALLET_PASSPHRASE_INCORRECT, err);
        }
        note_passphrase_ok(w);
        wlog(LogLevel::Info, "unlock", "wallet unlocked");
        UniValue r(UniValue::VOBJ);
        r.pushKV("unlocked", true);
        r.pushKV("address", encode_address(w.net, w.km->active_root()));
        return r;
      }};
}

RPCMethod walletlock() {
  return RPCMethod{"walletlock",
                   "Drop in-memory key material; signing requires walletunlock again.\n",
                   {},
                   RPCResult{RPCResult::Type::OBJ, "", "", {{RPCResult::Type::BOOL, "locked", ""}}},
                   RPCExamples{HelpExampleCli("walletlock", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     NodeIoAbortScope abort_scope;
                     RpcTrace _rpct{req};
                     abort_scope.disarm();
                     auto& w = EnsureWalletContext(req.context);
                     wallet_lock(w);
                     wlog(LogLevel::Info, "lock", "wallet locked (key material dropped)");
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("locked", true);
                     return r;
                   }};
}

RPCMethod walletreconcile() {
  return RPCMethod{
      "walletreconcile",
      "No-op (the per-address leaf cursor is durable and reloads at unlock; a restored wallet reconciles via rescan(restore=true) + the recovery cool-down).\n\n",
      {},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::BOOL,
                  "stateless",
                  "always true — the leaf cursor is durable, so restart needs no reconcile"},
                 {RPCResult::Type::BOOL, "jumped", "always false — the cursor is never moved by this RPC"}}},
      RPCExamples{HelpExampleCli("walletreconcile", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        UniValue r(UniValue::VOBJ);
        r.pushKV("stateless", true);
        r.pushKV("jumped", false);
        return r;
      }};
}

RPCMethod noteactivity() {
  return RPCMethod{
      "noteactivity",
      "Report user presence for the idle auto-lock (--idle-lock). The idle clock otherwise moves only when\n"
      "the keys are used or the wallet is unlocked; background status polls never extend the session.\n"
      "A no-op while locked (it never unlocks).\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {{RPCResult::Type::BOOL, "locked", ""}, {RPCResult::Type::BOOL, "extended", "the idle clock was reset"}}},
      RPCExamples{HelpExampleCli("noteactivity", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        const bool unlocked = w.km != nullptr;
        if (unlocked)
          note_wallet_activity();
        UniValue r(UniValue::VOBJ);
        r.pushKV("locked", !unlocked);
        r.pushKV("extended", unlocked);
        return r;
      }};
}

RPCMethod markbackupdone() {
  return RPCMethod{
      "markbackupdone",
      "Confirm the recovery-phrase backup (the word challenge passed). Clears getinfo.backup_pending\n"
      "so onboarding completes; until then the App keeps the backup step mounted and resumes it after a restart.\n",
      {},
      RPCResult{RPCResult::Type::OBJ, "", "", {{RPCResult::Type::BOOL, "backup_pending", "now false"}}},
      RPCExamples{HelpExampleCli("markbackupdone", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        clear_backup_pending(w);
        UniValue r(UniValue::VOBJ);
        r.pushKV("backup_pending", false);
        return r;
      }};
}

RPCMethod createwallet() {
  return RPCMethod{
      "createwallet",
      "Create a new wallet: generate a BIP39 recovery phrase, seal it under the passphrase, unlock.\n",
      {{"passphrase", RPCArg::Type::STR, RPCArg::Optional::NO, "passphrase that encrypts the seed at rest"},
       {"words", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "phrase length: 12 or 24 (default 24)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::STR, "mnemonic", "the recovery phrase — write it down; shown once"},
                 {RPCResult::Type::NUM, "words", ""},
                 {RPCResult::Type::STR, "address", "active address"}}},
      RPCExamples{HelpExampleCli("createwallet", "\"<passphrase>\" 24")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        if (w.km)
          throw JSONRPCError(RPC_WALLET_ALREADY_UNLOCKED, "a wallet is already unlocked");
        if (w.seed_path.empty())
          throw JSONRPCError(RPC_MISC_ERROR, "legacy --seed-hex mode: no at-rest wallet");
        if (std::filesystem::exists(w.seed_path))
          throw JSONRPCError(RPC_MISC_ERROR, "a wallet already exists; use walletunlock or importmnemonic");
        const std::string passphrase = req.params[0].get_str();
        const std::string pass_warning = vet_new_passphrase(passphrase);
        const int words = req.params[1].isNull() ? 24 : req.params[1].getInt<int>();
        if (words != 12 && words != 24)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "words must be 12 or 24");
        std::string mnemonic = specie::wallet::bip39_generate(words == 12 ? 128 : 256);
        {
          specie::wallet::Bip39Seed cs = specie::wallet::bip39_to_seed(mnemonic);
          std::string cerr;
          bool okc = declare_wallet_creation(w, cs, cerr);
          if (okc)
            okc = declare_backup_pending(w, cs, cerr);
          sodium_memzero(cs.data(), cs.size());
          if (!okc)
            throw JSONRPCError(RPC_MISC_ERROR, cerr);
        }
        std::vector<uint8_t> payload{'M'};
        payload.insert(payload.end(), mnemonic.begin(), mnemonic.end());
        specie::wallet::at_rest_write(w.seed_path, passphrase, payload);
        sodium_memzero(payload.data(), payload.size());
        std::string err;
        if (!wallet_unlock(w, passphrase, err))
          throw JSONRPCError(RPC_MISC_ERROR, err);
        wlog(LogLevel::Info, "createwallet", "new wallet sealed + unlocked (" + std::to_string(words) + " words)");
        UniValue r(UniValue::VOBJ);
        r.pushKV("mnemonic", mnemonic);
        r.pushKV("words", int64_t(words));
        r.pushKV("address", encode_address(w.net, w.km->active_root()));
        if (!pass_warning.empty())
          r.pushKV("warning", pass_warning);
        return r;
      }};
}

RPCMethod importmnemonic() {
  return RPCMethod{
      "importmnemonic",
      "Restore a wallet from a BIP39 recovery phrase (seal under passphrase + unlock).\n",
      {{"mnemonic", RPCArg::Type::STR, RPCArg::Optional::NO, "the 12/24-word recovery phrase"},
       {"passphrase", RPCArg::Type::STR, RPCArg::Optional::NO, "passphrase to encrypt the restored seed"},
       {"overwrite",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "confirm PERMANENTLY overwriting a DIFFERENT wallet already installed here (default false — refused). "
        "Ignored for a same-seed re-import or a fresh restore (never destructive)."},
       {"sole_device",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "confirm this is the ONLY device holding this phrase (default false — refused for a new seed). Without "
        "it, a restore that would claim the whole signing tree is refused (SECOND_DEVICE_UNCONFIRMED) to "
        "prevent two devices double-signing. For a second device, place the existing wallet's vault.bin in the "
        "new wallet directory and retry with its grants on both branches. On a moved sole wallet, this authorizes "
        "reclaiming primary after a full recovery scan against a synced node. Retire all older copies."}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::BOOL, "restored", ""}, {RPCResult::Type::STR, "address", "active address"}}},
      RPCExamples{HelpExampleCli("importmnemonic", "\"word1 word2 … word24\" \"<passphrase>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        if (w.km)
          throw JSONRPCError(RPC_WALLET_ALREADY_UNLOCKED, "lock the wallet before restoring");
        if (w.seed_path.empty())
          throw JSONRPCError(RPC_MISC_ERROR, "legacy --seed-hex mode: cannot restore");
        std::string mnemonic = req.params[0].get_str();
        const std::string passphrase = req.params[1].get_str();
        const std::string pass_warning = vet_new_passphrase(passphrase);
        if (!specie::wallet::bip39_validate(mnemonic))
          throw JSONRPCError(RPC_INVALID_PARAMETER, "invalid recovery phrase (unknown word or bad checksum)");
        const bool overwrite = req.params.size() > 2 && !req.params[2].isNull() && req.params[2].get_bool();
        const bool sole_device = req.params.size() > 3 && !req.params[3].isNull() && req.params[3].get_bool();
        std::string err;
        const bool ok = restore_from_mnemonic(w, mnemonic, passphrase, err, overwrite, sole_device);
        sodium_memzero(mnemonic.data(), mnemonic.size());
        if (!ok)
          throw JSONRPCError(RPC_MISC_ERROR, err);
        UniValue r(UniValue::VOBJ);
        r.pushKV("restored", true);
        r.pushKV("address", encode_address(w.net, w.km->active_root()));
        if (!pass_warning.empty())
          r.pushKV("warning", pass_warning);
        return r;
      }};
}

RPCMethod exportmnemonic() {
  return RPCMethod{
      "exportmnemonic",
      "Reveal the recovery phrase (re-enter the passphrase). Back it up offline.\n",
      {{"passphrase", RPCArg::Type::STR, RPCArg::Optional::NO, "the wallet passphrase (re-auth)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::STR, "mnemonic", "the recovery phrase"}, {RPCResult::Type::NUM, "words", ""}}},
      RPCExamples{HelpExampleCli("exportmnemonic", "\"<passphrase>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        if (w.seed_path.empty())
          throw JSONRPCError(RPC_MISC_ERROR, "this wallet has no recovery phrase (legacy --seed-hex mode)");
        throw_if_passphrase_cooldown(w);
        auto blob = specie::wallet::at_rest_read(w.seed_path, req.params[0].get_str());
        if (!blob) {
          note_passphrase_miss(w);
          throw JSONRPCError(RPC_WALLET_PASSPHRASE_INCORRECT, "wrong passphrase");
        }
        note_passphrase_ok(w);
        std::string mnemonic;
        auto seed_opt = seed_from_blob(*blob, &mnemonic);
        sodium_memzero(blob->data(), blob->size());
        if (seed_opt)
          sodium_memzero(seed_opt->data(), seed_opt->size());
        if (mnemonic.empty())
          throw JSONRPCError(RPC_MISC_ERROR, "this wallet has no recovery phrase (raw-seed wallet)");
        const auto nwords = std::count(mnemonic.begin(), mnemonic.end(), ' ') + 1;
        UniValue r(UniValue::VOBJ);
        r.pushKV("mnemonic", mnemonic);
        r.pushKV("words", int64_t(nwords));
        return r;
      }};
}

RPCMethod vaultstatus() {
  return RPCMethod{
      "vaultstatus",
      "Binding-vault status: bound-key count + vault-key fingerprint.\n",
      {},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::NUM, "bindings", "one-time keys bound (frozen) in the live map"},
                    {RPCResult::Type::BOOL, "vault_key_ready", "the seed-derived vault key is available (unlocked)"},
                    {RPCResult::Type::STR_HEX, "vault_key_fp", "first 4 bytes of the SHA-256 digest of the vault key"},
                }},
      RPCExamples{HelpExampleCli("vaultstatus", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_unlocked(w);
        UniValue r(UniValue::VOBJ);
        r.pushKV("bindings", int64_t(w.signer ? w.signer->size() : 0));
        r.pushKV("vault_key_ready", w.vault_key_ready);
        std::string fingerprint;
        if (w.vault_key_ready) {
          const auto digest = sha256(w.vault_key.data(), w.vault_key.size());
          fingerprint = hex(digest.data(), 4);
        }
        r.pushKV("vault_key_fp", fingerprint);
        r.pushKV("autosaved", !w.vault_path.empty());
        return r;
      }};
}

RPCMethod vaultexport() {
  return RPCMethod{
      "vaultexport",
      "Seal the binding-map replica under the seed-derived vault key. Returns the encrypted\n"
      "blob hex — the CLIENT writes it wherever it wants. Portable only between THIS wallet's own devices\n"
      "(same seed) — the container is ours, but the replay bytes inside are frozen. (No server-side file\n"
      "path: the daemon must not be an arbitrary filesystem write primitive for a cookie holder; configured\n"
      "vault backups go to the retargetable vault_path via autosave.)\n",
      {},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::NUM, "bindings", "records sealed"},
                    {RPCResult::Type::NUM, "blob_bytes", ""},
                    {RPCResult::Type::STR_HEX, "blob_hex", "the sealed vault blob"},
                }},
      RPCExamples{HelpExampleCli("vaultexport", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        if (!w.signer || !w.vault_key_ready)
          throw JSONRPCError(RPC_WALLET_ERROR, "vault unavailable (wallet locked?)");
        VaultContent vc;
        vc.bindings = w.signer->bindings();
        vc.ranges = w.ranges;
        const std::vector<uint8_t> blob = seal_writer_snapshot(w, vc);
        UniValue r(UniValue::VOBJ);
        r.pushKV("bindings", int64_t(vc.bindings.size()));
        r.pushKV("blob_bytes", int64_t(blob.size()));
        r.pushKV("blob_hex", hex(blob.data(), blob.size()));
        wlog(LogLevel::Info, "vault", "exported " + std::to_string(vc.bindings.size()) + " binding(s)");
        return r;
      }};
}

RPCMethod vaultimport() {
  return RPCMethod{
      "vaultimport",
      "Open a binding-vault blob, merge it into the live binding map by SET UNION, and apply\n"
      "the new bindings durably. A same-path/different-dig record is a DOUBLE-SIGN alarm — reported in\n"
      "`conflicts`, never merged (the local binding is KEPT). Supply `blob_hex` (the client reads any file\n"
      "itself — the daemon takes no server-side path, to avoid an arbitrary-read/existence-oracle primitive).\n",
      {{"blob_hex", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the sealed vault blob hex"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::NUM, "added", "new bindings adopted (union)"},
                    {RPCResult::Type::NUM,
                     "range_conflicts",
                     "leaf-range overlaps this merge surfaced (the affected branches are now FROZEN)"},
                    {RPCResult::Type::NUM, "bindings", "live binding count after merge"},
                    {RPCResult::Type::ARR,
                     "conflicts",
                     "DOUBLE-SIGN alarms (same path, different dig)",
                     {{RPCResult::Type::OBJ,
                       "",
                       "",
                       {{RPCResult::Type::NUM, "change", ""},
                        {RPCResult::Type::NUM, "index", ""},
                        {RPCResult::Type::STR_HEX, "local_dig", ""},
                        {RPCResult::Type::STR_HEX, "incoming_dig", ""}}}}},
                }},
      RPCExamples{HelpExampleCli("vaultimport", "\"<blob_hex>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        if (!w.signer || !w.vault_key_ready)
          throw JSONRPCError(RPC_WALLET_ERROR, "vault unavailable (wallet locked?)");
        std::vector<uint8_t> blob;
        if (req.params.empty() || req.params[0].isNull())
          throw JSONRPCError(RPC_INVALID_PARAMETER, "provide blob_hex");
        const std::vector<unsigned char> b = ParseHexV(req.params[0], "blob_hex");
        blob.assign(b.begin(), b.end());
        const VaultImportResult vr = import_vault(w, blob);
        UniValue carr(UniValue::VARR);
        for (const auto& c : vr.conflicts) {
          UniValue o(UniValue::VOBJ);
          o.pushKV("change", int64_t(c.path.change));
          o.pushKV("index", int64_t(c.path.index));
          o.pushKV("leaf", int64_t(c.path.leaf));
          o.pushKV("local_dig", hexa(c.local));
          o.pushKV("incoming_dig", hexa(c.incoming));
          carr.push_back(o);
        }
        UniValue frozen(UniValue::VARR);
        for (const auto& cm : vr.frozen_coins)
          frozen.push_back(hexa(cm));
        UniValue r(UniValue::VOBJ);
        r.pushKV("added", int64_t(vr.added));
        r.pushKV("bindings", int64_t(w.signer->size()));
        r.pushKV("conflicts", carr);
        r.pushKV("range_conflicts", int64_t(vr.range_conflicts));
        r.pushKV("frozen_coins", frozen);
        r.pushKV("restore_tier", int64_t(restore_tier(w)));
        r.pushKV("tier1_enabled", vr.tier1_armed);
        if (!vr.tier1_armed)
          r.pushKV("note", vr.checkpoint_note + " Records merged without advancing recovery authority.");
        wlog(LogLevel::Info,
             "vault",
             "imported: +" + std::to_string(vr.added) + " binding(s), " + std::to_string(vr.conflicts.size()) +
                 " conflict(s)");
        return r;
      }};
}

RPCMethod vaultlocation() {
  return RPCMethod{
      "vaultlocation",
      "Where the encrypted vault auto-saves, plus detected cloud folders you can retarget it to. The\n"
      "vault is encrypted+authenticated under your seed, so syncing it via iCloud / Google Drive / Dropbox\n"
      "is safe — the folder host never sees a spendable secret.\n",
      {},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR, "dir", "the directory vault.bin auto-saves into"},
                    {RPCResult::Type::STR, "path", "the full vault.bin path"},
                    {RPCResult::Type::BOOL, "autosaved", "auto-save is on"},
                    {RPCResult::Type::ARR,
                     "candidates",
                     "detected cloud folders",
                     {{RPCResult::Type::OBJ,
                       "",
                       "",
                       {{RPCResult::Type::STR, "label", ""},
                        {RPCResult::Type::STR, "dir", ""},
                        {RPCResult::Type::BOOL, "current", "this is the active location"}}}}},
                }},
      RPCExamples{HelpExampleCli("vaultlocation", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        const std::string cur_dir =
            w.vault_path.empty() ? std::string() : std::filesystem::path(w.vault_path).parent_path().string();
        UniValue cands(UniValue::VARR);
        for (const auto& [label, dir] : detect_cloud_dirs()) {
          UniValue o(UniValue::VOBJ);
          o.pushKV("label", label);
          o.pushKV("dir", dir);
          o.pushKV("current", dir == cur_dir);
          cands.push_back(o);
        }
        UniValue r(UniValue::VOBJ);
        r.pushKV("dir", cur_dir);
        r.pushKV("path", w.vault_path);
        r.pushKV("autosaved", !w.vault_path.empty());
        r.pushKV("candidates", cands);
        return r;
      }};
}

RPCMethod vaultsetlocation() {
  return RPCMethod{
      "vaultsetlocation",
      "Point the vault auto-save at a directory — e.g. a folder your iCloud / Google Drive / Dropbox\n"
      "client syncs — so the encrypted replica reaches your other devices automatically. Writes this device's replica\n"
      "there immediately. The choice is durable across restarts.\n",
      {{"dir", RPCArg::Type::STR, RPCArg::Optional::NO, "existing backup directory"},
       {"passphrase", RPCArg::Type::STR, RPCArg::Optional::OMITTED, "required for a custom backup directory"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR, "path", "this device's replica path"},
                    {RPCResult::Type::NUM, "bindings", "records written"},
                }},
      RPCExamples{HelpExampleCli("vaultsetlocation", "\"~/Library/Mobile Documents/com~apple~CloudDocs\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        if (!w.vault_key_ready)
          throw JSONRPCError(RPC_WALLET_ERROR, "vault key unavailable (locked?)");
        std::string dir = req.params[0].get_str();
        if (!dir.empty() && dir[0] == '~') {
          const char* home = std::getenv("HOME");
          if (home)
            dir = std::string(home) + dir.substr(1);
        }
        std::error_code ec;
        if (!std::filesystem::is_directory(dir, ec))
          throw JSONRPCError(RPC_INVALID_PARAMETER, "not a directory: " + dir);
        dir = sfs::canonical(dir).string();
        bool approved = dir == sfs::canonical(sfs::path(w.keys_dir).parent_path()) ||
                        dir == sfs::weakly_canonical(sfs::path(w.vault_path).parent_path());
        for (const auto& candidate : detect_cloud_dirs())
          approved |= dir == sfs::weakly_canonical(candidate.second);
        if (!approved) {
          if (req.params.size() < 2 || req.params[1].isNull() || w.seed_path.empty())
            throw JSONRPCError(RPC_INVALID_PARAMETER, "a custom backup location requires the wallet passphrase");
          throw_if_passphrase_cooldown(w);
          auto secret = at_rest_read(w.seed_path, req.params[1].get_str());
          if (!secret) {
            note_passphrase_miss(w);
            throw JSONRPCError(RPC_WALLET_PASSPHRASE_INCORRECT, "wrong passphrase");
          }
          sodium_memzero(secret->data(), secret->size());
          note_passphrase_ok(w);
        }
        const std::string new_path = writer_replica(w, dir).string();
        const std::string selected = dir == sfs::canonical(sfs::path(w.keys_dir).parent_path()) ? "" : dir;
        try {
          specie::wallet::atomic_write(new_path, seal_vault_merged(w, new_path, true));
        } catch (const std::exception& e) {
          throw JSONRPCError(RPC_MISC_ERROR, std::string("could not write the vault to that folder: ") + e.what());
        }
        write_range_state(w, w.vault_sequences, selected);
        w.vault_directory = selected;
        w.vault_path = new_path;
        w.vault_replica_expected = true;
        wlog(LogLevel::Info, "vault", "backup location set to " + dir);
        UniValue r(UniValue::VOBJ);
        r.pushKV("path", new_path);
        r.pushKV("bindings", int64_t(w.signer ? w.signer->size() : 0));
        return r;
      }};
}

}

std::string vault_self_id_path(const WalletContext& w) {
  return w.vault_path.empty() ? std::string{} : w.vault_path + ".self";
}
bool vault_is_own_replica(const WalletContext& w, const std::vector<uint8_t>& blob) {
  if (auto content = Vault::open(w.vault_key, blob); content && content->writer)
    return content->writer->device_id == w.device_id;
  const std::string p = vault_self_id_path(w);
  std::vector<uint8_t> hist;
  if (p.empty() || !specie::wallet::read_file(p, hist) || hist.size() < 32)
    return false;
  const auto h = specie::wallet::sha256(blob);
  for (size_t off = 0; off + 32 <= hist.size(); off += 32)
    if (std::equal(h.begin(), h.end(), hist.begin() + off))
      return true;
  return false;
}
bool vault_authorizes_tier1(const WalletContext& w, const std::vector<uint8_t>& blob) {
  const auto content = Vault::open(w.vault_key, blob);
  return content && vault_checkpoint_issue(w, *content).empty();
}

void autosave_vault(WalletContext& w, bool checkpoint, bool required) {
  if (!w.signer || !w.vault_key_ready || w.vault_path.empty()) {
    if (required)
      throw std::runtime_error("signing-range replica unavailable");
    return;
  }
  try {
    const std::vector<uint8_t> blob = seal_vault_merged(w, w.vault_path);
    specie::wallet::atomic_write(w.vault_path, blob);
    w.vault_replica_expected = true;
    int64_t t = current_tip(w);
    if (checkpoint && t >= 0 && single_device_topology(w, uint64_t(t))) {
      const auto height = std::max(t, w.vault_sync_height);
      persist_vault_fresh(w, uint64_t(height));
      w.vault_sync_height = height;
    }
  } catch (const std::exception& e) {
    if (required)
      throw;
    wlog(LogLevel::Info,
         "vault",
         std::string("autosave failed (non-fatal; bindings.dat is authoritative): ") + e.what());
  }
}

static void save_range_assignment(WalletContext& w, bool checkpoint) {
  try {
    store_ranges(w);
    autosave_vault(w, checkpoint, true);
  } catch (...) {
    wallet_lock(w);
    throw;
  }
}

std::vector<specie::wallet::RangeGrant> enroll_device(WalletContext& w, const std::string& peer, uint64_t leaves) {
  if (peer == w.device_id)
    throw JSONRPCError(RPC_INVALID_PARAMETER, "refusing to enrol THIS device: a device may not assign itself a range");
  std::vector<specie::wallet::RangeGrant> grants;
  if (const std::set<uint32_t> frozen = frozen_branches_of(w); !frozen.empty()) {
    std::string br;
    for (uint32_t b : frozen)
      br += (br.empty() ? "" : ",") + std::to_string(b);
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "enrolment refused: branch(es) " + br +
                           " carry overlapping leaf-range "
                           "claims and are FROZEN — a frozen branch cannot grant (reuse may already have occurred)");
  }
  const std::vector<specie::wallet::RangeRecord> usable = usable_ranges(w);
  try {
    for (uint32_t br = 0; br <= 1; br++) {
      uint64_t next = w.signer->next_leaf_for(br, 0);
      for (uint32_t idx : w.km->allocated_indices(br))
        if (idx != 0)
          next = std::max(next, w.signer->next_leaf_for(br, idx));
      grants.push_back(specie::wallet::carve_range(usable, w.device_id, peer, br, next, leaves));
    }
  } catch (const std::exception& e) {
    throw JSONRPCError(RPC_WALLET_ERROR, std::string("enrolment refused: ") + e.what());
  }
  for (const auto& g : grants)
    w.ranges.push_back(g.grantee);
  save_range_assignment(w, true);
  if (!frozen_branches_of(w).empty())
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "Enrolment claims recorded locally and in the vault. Conflicting claims were found in the "
                       "replica. Signing is FROZEN on the affected branches.");
  return grants;
}

VaultImportResult import_vault(WalletContext& w, const std::vector<uint8_t>& blob) {
  auto incoming = Vault::open(w.vault_key, blob);
  if (!incoming)
    throw JSONRPCError(RPC_INVALID_PARAMETER, "vault open failed (wrong key / tampered / malformed)");
  VaultContent local;
  local.bindings = w.signer->bindings();
  const size_t ranges_before = w.ranges.size();
  local.ranges = w.ranges;
  std::vector<specie::wallet::RangeConflict> rconf;
  VaultImportResult res;
  res.checkpoint_note = vault_checkpoint_issue(w, *incoming);
  res.conflicts = Vault::merge(local, *incoming, &rconf);
  record_vault_conflicts(w, res.conflicts, rconf);
  res.added = w.signer->adopt_bindings(local.bindings);
  w.ranges = local.ranges;
  const bool ranges_changed = w.ranges.size() != ranges_before;
  if (ranges_changed)
    save_range_assignment(w, false);
  if (!rconf.empty())
    freeze_on_conflicts(w, rconf, "importvault");
  res.range_conflicts = rconf.size();
  if (!ranges_changed) {
    // The local write earns a checkpoint only if the merged ranges still prove sole ownership.
    // A candidate for Tier 1 also requires a successful merge with the on-disk replica.
    autosave_vault(w, true, res.checkpoint_note.empty());
  }
  if (incoming->writer && incoming->writer->sequence < last_sequence(w, incoming->writer->device_id))
    res.checkpoint_note = "Vault writer sequence has been superseded.";
  remember_writer(w, *incoming);
  res.tier1_armed = res.checkpoint_note.empty();
  if (res.tier1_armed) {
    const bool evidence = res.added || ranges_changed;
    store_vault_checkpoint(w, evidence ? incoming->writer->scanned_height : -1);
    w.vault_synced = true;
  } else {
    wlog(LogLevel::Info, "vault", res.checkpoint_note + " Records merged without advancing recovery authority.");
  }
  if (!res.conflicts.empty() && w.tracker && w.km) {
    for (const auto& cm : conflicted_owner_coins(w.tracker->coins(), *w.km, res.conflicts))
      if (w.used_coins.insert(cm).second)
        res.frozen_coins.push_back(cm);
    persist_used(w);
    wlog(LogLevel::Info,
         "vault",
         "*** DOUBLE-SIGN ALARM ***: " + std::to_string(res.conflicts.size()) +
             " conflicting binding(s) — a one-time key was signed twice; froze " +
             std::to_string(res.frozen_coins.size()) + " coin(s) at the affected owner(s)");
  }
  return res;
}

static bool unlock_seed_wallet(WalletContext& w, Bip39Seed& seed, std::string& err, DeviceRegistration mode);

struct LocalRestoreState {
  bool verified = false;
  bool failed = false;
  std::string read_error;
};

// A valid MAC identifies records to preserve. Unlock still validates each record's
// format, network and contents before using it. A portable vault belongs to the
// enrolment path and cannot identify the wallet already installed here.
static LocalRestoreState local_restore_state(const WalletContext& w, const Bip39Seed& master) {
  const MarkerSeedFor seed_for = [&](const Path& p) {
    Seed seed{};
    if (specie_derive_seed(master.data(), w.account, p.change, p.index, seed.data()) != 1)
      throw std::runtime_error("cannot derive restore record key");
    return seed;
  };
  LocalRestoreState state;
  const auto bindings = binding_store_seed_matches(w.binding_path, seed_for);
  state.verified = bindings == SeedStoreMatch::Match;
  state.failed = bindings == SeedStoreMatch::Foreign || bindings == SeedStoreMatch::Unreadable;
  if (bindings == SeedStoreMatch::Unreadable)
    state.read_error = "BINDINGS_UNREADABLE: cannot verify bindings.dat; restore the file before importing";

  auto check_record = [&](const sfs::path& path) {
    if (path.empty())
      return;
    std::error_code ec;
    const auto type = sfs::symlink_status(path, ec).type();
    if (type == sfs::file_type::not_found)
      return;
    std::vector<uint8_t> record;
    if (ec || type != sfs::file_type::regular || !read_file(path.string(), record)) {
      state.failed = true;
      if (state.read_error.empty())
        state.read_error = "RESTORE_STATE_UNREADABLE: cannot read " + path.string();
    } else if (wallet_mac_verify_strip(record, seed_for)) {
      state.verified = true;
    } else {
      state.failed = true;
    }
  };
  for (const auto& path : {range_store_path(w),
                           w.highwater_path,
                           w.used_path,
                           w.invoices_path,
                           w.origin_fresh_path,
                           w.recovered_path,
                           w.fence_applied_path,
                           w.vault_synced_path,
                           w.vault_fresh_path,
                           w.backup_pending_path,
                           created_pending_path(w),
                           w.history_path}) {
    check_record(path);
  }
  if (!w.keys_dir.empty() && sfs::exists(w.keys_dir)) {
    check_record(sfs::path(w.keys_dir) / "keychain");
    for (const auto& entry : sfs::directory_iterator(w.keys_dir)) {
      const auto name = entry.path().filename().string();
      if (name.starts_with("tree") && name.size() > 4 && name.find_first_not_of("0123456789_", 4) == std::string::npos)
        check_record(entry.path());
    }
  }
  return state;
}

bool restore_from_mnemonic(WalletContext& w,
                           std::string mnemonic,
                           const std::string& passphrase,
                           std::string& err,
                           bool overwrite,
                           bool sole_device) {
  mnemonic = specie::wallet::bip39_canonicalize(mnemonic);
  ScopeWipe wipe_mnemonic(mnemonic);
  if (!specie::wallet::bip39_validate(mnemonic)) {
    sodium_memzero(mnemonic.data(), mnemonic.size());
    err = "invalid recovery phrase (unknown word or bad checksum)";
    return false;
  }
  std::vector<uint8_t> payload{'M'};
  payload.insert(payload.end(), mnemonic.begin(), mnemonic.end());
  ScopeWipe wipe_payload(payload);
  specie::wallet::Bip39Seed master = specie::wallet::bip39_to_seed(mnemonic);
  specie::wallet::ScopeWipe wipe_master(master);
  const auto state = local_restore_state(w, master);
  const bool sealed_wallet = has_state_file(w.seed_path);
  const bool prior_wallet_exists = sealed_wallet || state.verified || state.failed || datadir_has_history(w);
  std::optional<bool> sealed_match;
  if (sealed_wallet) {
    if (auto blob = at_rest_read(w.seed_path, passphrase)) {
      ScopeWipe wipe_blob(*blob);
      if (auto installed = seed_from_blob(*blob, nullptr)) {
        ScopeWipe wipe_installed(*installed);
        sealed_match = *installed == master;
      }
    }
  }
  if ((state.verified && sealed_match == false) || (state.failed && (state.verified || sealed_match == true))) {
    err = "RESTORE_STATE_CONFLICT: wallet records disagree or could not all be verified with this phrase; "
          "preserve this directory and restore from a consistent backup";
    return false;
  }
  if (!state.read_error.empty())
    throw JSONRPCError(RPC_MISC_ERROR, state.read_error);
  bool enrol_from_vault = false;
  // A copied vault is independent of any wallet already sealed in this directory.
  // Enrolment preserves local state and can resume after an interrupted import.
  const auto keys = sfs::path(w.keys_dir);
  const bool ticket = !keys.empty() && has_state_file((keys / "device.ticket").string());
  const bool pending_import = !sealed_wallet && ticket && has_state_file(restore_pending_path(w));
  // Preserving a cursor does not grant the whole signing tree to a new device.
  const bool installed_device =
      ticket || has_state_file(range_store_path(w)) || (!keys.empty() && has_state_file((keys / "device_id").string()));
  const bool resume_device = state.verified && installed_device && !pending_import;
  if (!resume_device && !sole_device && !sealed_wallet && (!prior_wallet_exists || state.verified || pending_import) &&
      !keys.empty() && !w.signing_installation().empty()) {
    const auto path = sfs::path(w.keys_dir).parent_path() / "vault.bin";
    auto key = derive_vault_key(master);
    ScopeWipe wipe_key(key);
    enrol_from_vault = read_vault_file(path, key, true).has_value();
  }
  // A fingerprint alone can protect files from deletion, but grants no signing authority.
  const bool unmatched = !state.verified && sealed_match != true && !enrol_from_vault;
  const bool replace_local_state = unmatched && (sealed_match == false || !seed_fp_matches(w, master));
  const bool need_overwrite = unmatched && prior_wallet_exists && !overwrite;
  const bool need_sole = !resume_device && !enrol_from_vault && !sole_device;
  if (need_overwrite || need_sole) {
    sodium_memzero(payload.data(), payload.size());
    sodium_memzero(mnemonic.data(), mnemonic.size());
    err.clear();
    if (need_overwrite)
      err += "IMPORT_OVERWRITE_NOT_ARMED: existing wallet state could not be matched to this phrase. Restoring this "
             "phrase will PERMANENTLY overwrite it — any funds in it that you have not backed up become "
             "unrecoverable. A single mistyped word can pass the checksum yet decode to a different wallet, "
             "so double-check the phrase. Back up the existing wallet first (exportmnemonic), then pass "
             "overwrite=true to confirm.";
    if (need_sole)
      err += std::string(need_overwrite ? " " : "") +
             "SECOND_DEVICE_UNCONFIRMED: restoring this phrase will make this device claim the whole signing "
             "tree. That is safe ONLY if this is the ONLY device holding this recovery phrase. If the phrase "
             "is also loaded on another device, do NOT restore here — enrol this device from that one, or "
             "import that device's backup vault, so the two never sign the same keys (which would be theft). "
             "If this is your only device, pass sole_device=true to confirm.";
    return false;
  }
  try {
    if (const auto dir = w.signing_installation(); !dir.empty())
      reserve_wallet_network(dir, master, w.net, replace_local_state ? "" : w.keys_dir);
  } catch (const std::exception& e) {
    err = e.what();
    sodium_memzero(payload.data(), payload.size());
    sodium_memzero(mnemonic.data(), mnemonic.size());
    return false;
  }
  std::error_code ec;
  if (!resume_device && !enrol_from_vault && !w.recovered_path.empty()) {
    try {
      specie::wallet::atomic_write(restore_pending_path(w), std::vector<uint8_t>{'1'});
    } catch (const std::exception& e) {
      sodium_memzero(payload.data(), payload.size());
      sodium_memzero(mnemonic.data(), mnemonic.size());
      err = std::string("RESTORE_INTENT_FAILED: could not record the restore before touching the wallet: ") + e.what();
      return false;
    }
  }
  if (replace_local_state) {
    if (!w.keys_dir.empty()) {
      std::filesystem::remove(range_store_path(w));
      std::filesystem::remove(sfs::path(w.keys_dir) / "device_id");
      std::filesystem::remove(sfs::path(w.keys_dir) / "device.ticket");
      w.device_id.clear();
    }
    std::filesystem::remove(std::filesystem::path(w.keys_dir) / "keychain", ec);
    if (!w.watchonly_path.empty())
      std::filesystem::remove(w.watchonly_path, ec);
    if (!w.binding_path.empty())
      std::filesystem::remove(w.binding_path, ec);
    w.vault_replica_expected = false;
    w.vault_directory.reset();
    if (!w.vault_location_path.empty())
      sfs::remove(w.vault_location_path);
    w.vault_path = (sfs::path(w.keys_dir).parent_path() / "vault.bin").string();
    std::vector<uint8_t> existing_vault;
    if (read_file_status(w.vault_path, existing_vault) == ReadStatus::Ok &&
        !Vault::open(derive_vault_key(master), existing_vault)) {
      MarkerSeedFor seed_for = [&](const Path& p) {
        Seed s{};
        if (specie_derive_seed(master.data(), w.account, p.change, p.index, s.data()) != 1)
          throw std::runtime_error("cannot derive restore record key");
        return s;
      };
      std::vector<uint8_t> data{uint8_t(w.net), 1, 0};
      const auto ranges = Vault::encode_ranges({}, {});
      data.insert(data.end(), ranges.begin(), ranges.end());
      marker_frame_write(range_store_path(w), RANGE_LOCATION_MAGIC, data, seed_for);
    }
    if (!w.vault_synced_path.empty())
      std::filesystem::remove(w.vault_synced_path, ec);
    w.vault_synced = false;
    for (std::filesystem::directory_iterator it(w.keys_dir, ec), end; it != end; it.increment(ec)) {
      const std::string fn = it->path().filename().string();
      if (fn.rfind("tree", 0) == 0)
        std::filesystem::remove(it->path(), ec);
    }
    if (!w.used_path.empty())
      std::filesystem::remove(w.used_path, ec);
    w.used_coins.clear();
    if (!w.invoices_path.empty()) {
      std::filesystem::remove(w.invoices_path, ec);
      std::error_code ex;
      if (std::filesystem::exists(w.invoices_path, ex))
        throw JSONRPCError(
            RPC_MISC_ERROR,
            "WIPE_FAILED: could not delete the seed-keyed invoices.dat for the seed change; refusing to seal "
            "the new seed (it would brick every future unlock). Fix the file's permissions and retry.");
    }
    w.paid_invoices.clear();
    if (!w.recovered_path.empty())
      std::filesystem::remove(w.recovered_path, ec);
    w.recovered_height = -1;
    if (!w.origin_fresh_path.empty())
      std::filesystem::remove(w.origin_fresh_path, ec);
    clear_backup_pending(w);
    if (!w.pending_dir.empty())
      for (std::filesystem::directory_iterator it(w.pending_dir, ec), end; it != end; it.increment(ec))
        std::filesystem::remove(it->path(), ec);
    w.ranges.clear();
    w.frozen_branches.clear();
    if (const std::string fp = seed_fp_path(w); !fp.empty())
      std::filesystem::remove(fp, ec);
    if (!w.highwater_path.empty()) {
      std::filesystem::remove(w.highwater_path, ec);
      std::error_code ex;
      if (std::filesystem::exists(w.highwater_path, ex))
        throw JSONRPCError(
            RPC_MISC_ERROR,
            "WIPE_FAILED: could not delete the seed-keyed keys/highwater for the seed change; refusing to "
            "seal the new seed (it would brick every future unlock). Fix the file's permissions and retry.");
    }
    w.highwater = specie::wallet::HighWater{};
    if (w.tracker)
      w.tracker->reset();
    if (!w.fence_applied_path.empty())
      std::filesystem::remove(w.fence_applied_path, ec);
    w.restore_fence_applied = false;
  } else if (resume_device) {
    wlog(LogLevel::Info,
         "importmnemonic",
         "same-seed re-import — preserving used-key freeze, bindings, cursors, and vault (no wipe)");
  }
  if (replace_local_state)
    specie::wallet::at_rest_write(w.seed_path, passphrase, payload);
  sodium_memzero(mnemonic.data(), mnemonic.size());
  auto unlock_seed = master;
  ScopeWipe wipe_unlock(unlock_seed);
  const auto registration = enrol_from_vault ? DeviceRegistration::Enrol
                            : sole_device    ? DeviceRegistration::Reclaim
                                             : DeviceRegistration::Open;
  if (!unlock_seed_wallet(w, unlock_seed, err, registration))
    return false;
  const bool reclaim = w.installation_device && w.installation_device->reclaiming;
  try {
    if (reclaim) {
      // A backup may carry a valid fence and vault checkpoint from before the move.
      // Recompute the Tier-2 fence and cool-down for this transfer before publishing it.
      w.provenance_unknown = true;
      w.restore_fence_applied = false;
      w.vault_synced = false;
      scan_wallet(w, true);
      if (!w.vault_synced_path.empty())
        sfs::remove(w.vault_synced_path);
      sync_directory(sfs::path(w.recovered_path).parent_path().string());
    }
    if (!replace_local_state)
      specie::wallet::at_rest_write(w.seed_path, passphrase, payload);
    if (reclaim)
      finish_wallet_reclaim(*w.installation_device, w.keys_dir, master, w.net);
  } catch (const UniValue& e) {
    wallet_lock(w);
    err = e["message"].get_str();
    return false;
  } catch (const std::exception& e) {
    wallet_lock(w);
    err = e.what();
    return false;
  }
  if (!reclaim && !resume_device) {
    const int64_t tip = current_tip(w);
    if (tip >= 0) {
      w.recovered_height = tip;
      persist_recovered(w);
    }
    if (!w.origin_fresh_path.empty()) {
      std::error_code ec2;
      std::filesystem::remove(w.origin_fresh_path, ec2);
    }
    if (tip < 0)
      w.provenance_unknown = true;
  }
  wlog(LogLevel::Info,
       "importmnemonic",
       resume_device ? "wallet re-imported (same seed; safety state preserved) + unlocked"
                     : "wallet restored from recovery phrase + unlocked");
  return true;
}

void guard_inputs_not_quarantined(const WalletContext& w, const Tx& tx) {
  const int64_t tip = current_tip(w);
  for (const auto& in : tx.inputs) {
    const bool risky = tip >= 0 ? coin_quarantined(w, in.coin, uint64_t(tip))
                                : (coin_pre_recovery(w, in.coin.height) && !coin_vault_cleared(w, in.coin));
    if (risky)
      throw JSONRPCError(
          RPC_WALLET_ERROR,
          std::string("COIN_SETTLING: this coin is under the post-restore cool-down (a pre-restore spend "
                      "of it may still be in flight). Wait for the cool-down to clear or import this seed's vault "
                      "(Tier-1) before spending it.") +
              (tip < 0 ? " [the node tip is unmeasurable, so the cool-down cannot be confirmed cleared —"
                         " refusing rather than risk re-signing a one-time key. This CANNOT be overridden with"
                         " allow_recovery_risk; bring the node online or import the Tier-1 vault]"
                       : ""));
  }
}

void guard_withheld_risk(const WalletContext& w, const Tx& tx, bool armed) {
  if (armed || !spends_withheld_risk(w, tx))
    return;
  throw JSONRPCError(
      RPC_WALLET_ERROR,
      std::string(
          "RECOVERY_RISK_NOT_ARMED: this spend includes a coin that predates a recovery-phrase "
          "restore and is not cleared by a binding vault. Re-spending it can complete a one-time-key forgery if "
          "a prior spend of it is still in flight (theft) — AND the leaf-safety checks that would catch a reused "
          "leaf (restore fence, chain floor) trust your node's chain view, so a dishonest/eclipsing node can hide "
          "the reuse. This is a deliberate, irreversible race — verify your node's chain independently, then pass "
          "allow_recovery_risk=true to proceed on purpose. ") +
          RECOVERY_WARNING);
}

std::vector<Coin> unattended_pool(const WalletContext& w, uint64_t tip) {
  std::vector<Coin> pool = w.tracker->spendable(tip);
  pool.erase(std::remove_if(pool.begin(),
                            pool.end(),
                            [&](const Coin& c) { return coin_quarantined(w, c, tip) || coin_warns_withheld(w, c); }),
             pool.end());
  return exclude_pending(pool, w);
}

void guard_inputs_no_pending_spend(WalletContext& w, const Tx& tx) {
  if (w.recovered_height < 0)
    return;
  bool any_recovered = false;
  for (const auto& in : tx.inputs)
    if (coin_pre_recovery(w, in.coin.height) && !coin_vault_cleared(w, in.coin)) {
      any_recovered = true;
      break;
    }
  if (!any_recovered)
    return;
  std::set<Hash> spent;
  bool mempool_available = false;
  try {
    for (const auto& mtx : w.chain->get_mempool())
      for (const auto& min : mtx.inputs)
        spent.insert(min.commitment);
    mempool_available = true;
  } catch (...) {
    mempool_available = false;
  }
  if (!mempool_available) {
    wlog(LogLevel::Info,
         "recovery",
         "wr:restore mempool quarantine: node mempool is not queryable — the "
         "targeted pending-spend detector did NOT run; relying on the cool-down + explicit arming");
    return;
  }
  for (const auto& in : tx.inputs)
    if (coin_pre_recovery(w, in.coin.height) && spent.count(in.coin.commitment))
      throw JSONRPCError(
          RPC_WALLET_ERROR,
          "COIN_QUARANTINED: a spend of this recovered coin is already visible in the node mempool — its "
          "one-time key has signed, so re-signing it would disclose the key (theft). This is definitive "
          "and overrides allow_recovery_risk: wait for that spend to confirm (the coin is then genuinely "
          "spent) rather than racing it.");
}

int64_t allocation_gap(const std::vector<Coin>& coins, const KeyManager& km, uint32_t active_index) {
  int64_t highest_paid = -1;
  for (const auto& c : coins)
    if (auto p = km.locate_owner(c.owner); p && p->first == 0 && int64_t(p->second) > highest_paid)
      highest_paid = int64_t(p->second);
  return int64_t(active_index) - highest_paid;
}

bool vault_replica_fresh(int64_t vault_sync_height, uint64_t tip) {
  return vault_sync_height >= 0 && tip <= uint64_t(vault_sync_height) + specie::wallet::FRESHNESS_WINDOW_W;
}

std::vector<specie::wallet::Hash> conflicted_owner_coins(const std::vector<specie::wallet::Coin>& coins,
                                                         const specie::wallet::KeyManager& km,
                                                         const std::vector<specie::wallet::MergeConflict>& conflicts) {
  std::vector<specie::wallet::Hash> out;
  if (conflicts.empty())
    return out;
  std::set<std::pair<uint32_t, uint32_t>> bad_addr;
  for (const auto& c : conflicts)
    bad_addr.insert({c.path.change, c.path.index});
  for (const auto& coin : coins) {
    auto p = km.locate_owner(coin.owner);
    if (p && bad_addr.count(*p))
      out.push_back(coin.commitment);
  }
  return out;
}

bool wallet_unlock(WalletContext& w, const std::string& passphrase, std::string& err) {
  if (w.km)
    return true;
  if (w.seed_path.empty()) {
    err = "no seed at rest (legacy --seed-hex mode)";
    return false;
  }
  auto blob = specie::wallet::at_rest_read(w.seed_path, passphrase);
  if (!blob) {
    err = "wrong passphrase or corrupt seed.enc";
    return false;
  }
  auto seed_opt = seed_from_blob(*blob, nullptr);
  sodium_memzero(blob->data(), blob->size());
  if (!seed_opt) {
    err = "seed.enc malformed (bad recovery phrase or length)";
    return false;
  }
  ScopeWipe wipe_seed(*seed_opt);
  return unlock_seed_wallet(w, *seed_opt, err, DeviceRegistration::Open);
}

static bool unlock_seed_wallet(WalletContext& w, Bip39Seed& seed, std::string& err, DeviceRegistration mode) {
  if (specie::walletd::is_demo_seed(seed.data(), seed.size()) && w.net != specie::wallet::Network::Regtest &&
      !w.allow_insecure_seed) {
    sodium_memzero(seed.data(), seed.size());
    err = std::string(specie::walletd::DEMO_SEED_REFUSED_PREFIX) +
          ": refusing to unlock the compiled-in PUBLIC demo seed on a real network — its addresses are "
          "derivable by anyone and any funds sent to them are sweepable. This seed.enc was sealed from the "
          "demo seed (typically a regtest --passphrase datadir reused on a real network); use a real "
          "--seed-hex / mnemonic wallet, or pass --i-know-this-is-insecure to override.";
    return false;
  }
  const bool creation_state_before_unlock = datadir_in_creation_state(w);
  try {
    if (const auto dir = w.signing_installation(); !dir.empty())
      w.installation_device = register_wallet_device(dir, w.keys_dir, seed, w.net, mode);
    // Keep recovery pending before autoload can consume a peer checkpoint. The
    // ticket is already durable so a failed grant check can retry the same ID.
    if (mode == DeviceRegistration::Enrol && !w.recovered_path.empty())
      atomic_write(restore_pending_path(w), std::vector<uint8_t>{'1'});
    w.km_store =
        std::make_unique<specie::wallet::KeyManager>(specie::wallet::KeyManager::open(w.keys_dir, seed, w.account));
    w.vault_key = specie::wallet::derive_vault_key(seed);
    w.vault_key_ready = true;
    const auto fp = seed_fingerprint(seed);
    sodium_memzero(seed.data(), seed.size());
    w.km_store->mlock_seed();
    w.km = w.km_store.get();
    const uint32_t first_index = w.km->active_index();
    const bool fresh_keygen = !w.km->has_root(first_index);
    build_bind_signer(w, first_index, mode == DeviceRegistration::Enrol);
    if (const std::string fp_path = seed_fp_path(w); !fp_path.empty()) {
      std::vector<uint8_t> old_fp;
      try {
        if (!read_file(fp_path, old_fp) || !std::equal(old_fp.begin(), old_fp.end(), fp.begin(), fp.end()))
          specie::wallet::atomic_write(fp_path, std::vector<uint8_t>(fp.begin(), fp.end()));
      } catch (...) {
      }
    }
    if (w.tracker) {
      const auto roots = w.km_store->all_roots();
      bool added = false;
      for (const auto& o : roots)
        added |= w.tracker->watch_owner(o);
      if (added && w.tracker->last_scanned() >= 0)
        w.tracker->rewind_scan();
      std::set<specie::wallet::OwnerRoot> keep(roots.begin(), roots.end());
      const size_t dropped = w.tracker->retain_owners(keep);
      if (dropped)
        wlog(LogLevel::Info,
             "unlock",
             "watch set reconciled: dropped " + std::to_string(dropped) +
                 " owner(s) not derivable from the seed (a tampered watch-only manifest?)");
    }
    w.km = w.km_store.get();
    bool created_here = false, planted_sentinel = false, replayed_sentinel = false;
    if (fresh_keygen) {
      std::vector<uint8_t> raw;
      if (specie::wallet::read_file(created_pending_path(w), raw) && !raw.empty()) {
        if (!marker_frame_read(raw, CRTD_MAGIC, marker_seed_for(w)))
          planted_sentinel = true;
        else if (!creation_state_before_unlock)
          replayed_sentinel = true;
        else
          created_here = true;
      }
    }
    if (created_here) {
      persist_origin_fresh(w, true, creation_state_before_unlock);
      std::error_code rec;
      std::filesystem::remove(created_pending_path(w), rec);
    }
    persist_watchonly(w);
    load_durable_state(w);
    if (fresh_keygen && !created_here && w.recovered_height < 0) {
      w.provenance_unknown = true;
      wlog(
          LogLevel::Info,
          "unlock",
          std::string("keys/keychain was regenerated with no ") +
              (planted_sentinel
                   ? "VALID creation record (a creation sentinel is present but does not verify under this seed — planted)"
               : replayed_sentinel
                   ? "USABLE creation record (an authentic creation record is present but the datadir is NOT in its creation state — a replay, or lifecycle evidence that could not be read)"
                   : "creation record") +
              " — provenance UNKNOWN (signing refused until a recovery scan re-establishes it)");
    }
  } catch (const std::exception& e) {
    sodium_memzero(seed.data(), seed.size());
    wallet_lock(w);
    w.used_coins.clear();
    err = e.what();
    if (!err.starts_with("SEED_NETWORK_MISMATCH:") && !err.starts_with("DEVICE_ENROLMENT_REQUIRED:") &&
        !err.starts_with("SIGNER_BUSY:") && !err.starts_with("SOLE_DEVICE_CONFLICT:"))
      err = "locked: a safety-critical state file failed its integrity check — " + err;
    return false;
  }
  note_wallet_activity();
  return true;
}

int lock_datadir(const std::string& datadir, std::string& err) {
  const int fd = ::open(datadir.c_str(), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
  if (fd < 0) {
    err = "cannot open datadir '" + datadir + "' for locking: " + std::strerror(errno);
    return -1;
  }
  if (::flock(fd, LOCK_EX | LOCK_NB) != 0) {
    err = "datadir '" + datadir +
          "' is already in use by another specie-walletd (could not acquire the "
          "exclusive lock on the datadir directory). Two processes on one datadir would REUSE one-time keys "
          "(key disclosure). Two DEVICES need enroldevice + disjoint ranges, never a shared datadir.";
    ::close(fd);
    return -1;
  }
  return fd;
}

static void resolve_no_restore_marker(WalletContext& w) {
  if (w.origin_fresh_path.empty() || !w.km)
    return;
  std::vector<uint8_t> raw;
  if (specie::wallet::read_file(w.origin_fresh_path, raw) && !raw.empty()) {
    auto p = read_network_marker(w, raw, FRSH_MAGIC);
    const auto& hw = w.highwater.last_scanned_hash;
    const bool shape_ok = p && p->size() == 1 + hw.size() && (*p)[0] == '1';
    const bool bound_ok = shape_ok && std::equal(p->begin() + 1, p->end(), hw.begin());
    if (bound_ok)
      return;
  }
  w.provenance_unknown = true;
  wlog(LogLevel::Info,
       "unlock",
       "provenance UNKNOWN: no valid recovered.marker and no valid origin.fresh — treating this as a restored "
       "wallet whose restore marker was removed; signing requires a recovery scan through a synced tip.");
}
void load_recovered(WalletContext& w) {
  w.recovered_height = -1;
  w.provenance_unknown = false;
  if (w.recovered_path.empty())
    return;
  std::vector<uint8_t> raw;
  const bool have_marker = specie::wallet::read_file(w.recovered_path, raw) && !raw.empty();
  if (w.km) {
    if (have_marker) {
      auto payload = read_network_marker(w, raw, RCVR_MAGIC);
      if (payload) {
        const std::string s(payload->begin(), payload->end());
        try {
          w.recovered_height = std::stoll(s);
          return;
        } catch (...) {
          w.recovered_height = -1;
        }
      }
      wlog(LogLevel::Info,
           "unlock",
           "ignoring an unauthenticated or mis-domained recovered.marker (bad MAC or wrong magic)");
    }
    if (std::error_code ec; std::filesystem::exists(restore_pending_path(w), ec)) {
      w.provenance_unknown = true;
      wlog(LogLevel::Info,
           "restore",
           "restore.pending sentinel present with no authenticated marker — provenance UNKNOWN (run a recovery scan)");
      return;
    }
    resolve_no_restore_marker(w);
    return;
  }
  if (have_marker) {
    const std::string s = marker_cosmetic_payload(raw, RCVR_MAGIC);
    try {
      w.recovered_height = std::stoll(s);
    } catch (...) {
      w.recovered_height = -1;
    }
  }
}

void load_vault_synced(WalletContext& w) {
  w.vault_synced = false;
  w.vault_sync_height = -1;
  if (w.vault_synced_path.empty())
    return;
  std::vector<uint8_t> raw;
  if (!specie::wallet::read_file(w.vault_synced_path, raw) || raw.empty())
    return;
  std::string str;
  if (w.km) {
    auto payload = read_network_marker(w, raw, VSYN_MAGIC);
    if (!payload) {
      wlog(LogLevel::Info,
           "unlock",
           "ignoring an unauthenticated or mis-domained vault.synced (bad MAC or wrong magic) — staying Tier-2");
      return;
    }
    str.assign(payload->begin(), payload->end());
  } else {
    str = marker_cosmetic_payload(raw, VSYN_MAGIC);
  }
  w.vault_synced = true;
  w.vault_sync_height = (str == "1") ? -1 : std::strtoll(str.c_str() + (str.starts_with("h") ? 1 : 0), nullptr, 10);
}

void load_fence_applied(WalletContext& w) {
  w.restore_fence_applied = false;
  if (w.fence_applied_path.empty() || !w.km)
    return;
  std::vector<uint8_t> raw;
  if (!specie::wallet::read_file(w.fence_applied_path, raw) || raw.empty())
    return;
  auto payload = read_network_marker(w, raw, FENC_MAGIC);
  if (!payload || *payload != std::vector<uint8_t>{'1'}) {
    wlog(
        LogLevel::Info,
        "unlock",
        "ignoring an unauthenticated or mis-domained fence.applied marker (bad MAC, wrong magic, or bad payload) — fence pending");
    return;
  }
  w.restore_fence_applied = true;
}

// A legacy locator is usable for migration only with an authentic vault at that location.
static std::optional<sfs::path> legacy_vault_directory(const WalletContext& w) {
  if (w.vault_location_path.empty())
    return {};
  std::vector<uint8_t> raw;
  const auto status = read_file_status(w.vault_location_path, raw);
  if (status == ReadStatus::Absent)
    return {};
  if (status != ReadStatus::Ok || raw.empty())
    throw std::runtime_error("configured vault location is unreadable");
  std::string dir(raw.begin(), raw.end());
  while (!dir.empty() && (dir.back() == '\n' || dir.back() == '\r'))
    dir.pop_back();
  if (dir.empty() || dir.find('\0') != std::string::npos)
    throw std::runtime_error("configured vault location is invalid");
  return sfs::canonical(dir);
}

static bool whole_tree_claim(const RangeRecord& r, const std::string& owner) {
  return r.device_id == owner && r.range.lo == 0 && r.range.hi == LEAF_CAPACITY;
}

void build_bind_signer(WalletContext& w, uint32_t initial_receive_index, bool require_grants) {
  if (!w.km_store)
    return;
  load_used(w);
  load_invoices(w);
  specie::wallet::KeyManager* kmp = w.km_store.get();
  WalletContext* wp = &w;
  auto seed_for = [kmp](const specie::wallet::Path& p) { return kmp->derive_path_seed(p.change, p.index); };
  if (!w.highwater_path.empty()) {
    if (auto h = specie::wallet::highwater_load(w.highwater_path, seed_for)) {
      w.highwater = *h;
      w.chain_check_pending = (h->last_scanned_hash != specie::wallet::Hash{});
      w.chain_diverged = false;
    }
  }
  w.signer = std::make_unique<specie::wallet::BindOnceSigner>(seed_for, w.binding_path);
  w.signer->set_tree_provider(
      [kmp](uint32_t change, uint32_t index) -> specie::wallet::XmssTree& { return kmp->tree_for(change, index); },
      [kmp, wp](uint32_t change, uint32_t index, const std::vector<uint8_t>& st) {
        kmp->persist_tree_state(change, index, st);
        const uint64_t cursor = kmp->tree_for(change, index).cursor();
        HighWater next = wp->highwater;
        if (next.raise(change, index, cursor))
          checkpoint_highwater(*wp, std::move(next));
      },
      [kmp](uint32_t change, uint32_t index) {
        const auto& owners = kmp->allocated_roots(change);
        const auto it = owners.find(index);
        if (it != owners.end())
          return it->second;
        // A vault can restore a binding before this address has been rediscovered locally.
        const auto seed = kmp->derive_path_seed(change, index);
        return specie::wallet::XmssTree::owner_root_for_seed(seed);
      });
  if (w.vault_path.empty() && !w.keys_dir.empty())
    w.vault_path = (sfs::path(w.keys_dir).parent_path() / "vault.bin").string();
  const std::string idp = w.keys_dir.empty() ? std::string() : w.keys_dir + "/device_id";
  if (has_state_file(idp) && !has_state_file(range_store_path(w)))
    throw std::runtime_error("local signing-range and vault writer record is missing");
  const bool current_format = load_ranges(w);
  const bool previously_enrolled = !w.ranges.empty() || !w.vault_sequences.empty() || has_state_file(idp) ||
                                   w.signer->size() != 0 || has_state_file(w.vault_synced_path) ||
                                   has_state_file(w.vault_location_path) || has_state_file(vault_self_id_path(w));
  if (!w.signing_installation().empty() && !w.installation_device)
    throw std::runtime_error("wallet installation identity is unavailable");
  bool save_device_id = w.installation_device.has_value();
  bool changed_ticket = false;
  if (w.installation_device)
    w.device_id = w.installation_device->id;
  else if (w.device_id.empty()) {
    std::vector<uint8_t> raw;
    if (!idp.empty() && specie::wallet::read_file(idp, raw) && !raw.empty()) {
      w.device_id.assign(raw.begin(), raw.end());
    } else {
      std::array<uint8_t, 16> rnd{};
      randombytes_buf(rnd.data(), rnd.size());
      w.device_id = hexa(rnd);
      save_device_id = !idp.empty();
    }
  }
  const auto local_dir = sfs::path(w.keys_dir).parent_path();
  const auto legacy_dir = current_format ? std::nullopt : legacy_vault_directory(w);
  if (legacy_dir)
    w.vault_directory = legacy_dir->string();
  const auto dir = w.vault_directory && !w.vault_directory->empty() ? sfs::path(*w.vault_directory) : local_dir;
  w.vault_path = (w.vault_directory ? writer_replica(w, dir) : dir / "vault.bin").string();
  if (!sfs::is_directory(dir))
    throw std::runtime_error("configured signing-range vault is missing: " + w.vault_path);
  auto replicas = read_replicas(w, w.vault_path);
  if (legacy_dir) {
    std::vector<uint8_t> old;
    const auto src = *legacy_dir / "vault.bin";
    auto prior = read_file_status(src.string(), old) == ReadStatus::Ok ? Vault::open(w.vault_key, old) : std::nullopt;
    if (!prior)
      throw std::runtime_error("restore the authentic legacy vault at " + src.string());
    // Install a recoverable copy before any sequence or grant write upgrades the local record.
    if (!replicas.own) {
      atomic_write(w.vault_path, old);
      replicas.own = true;
    }
    replicas.contents.push_back(std::move(*prior));
  }
  w.vault_replica_expected = replicas.own;
  if (w.installation_device) {
    auto& identity = *w.installation_device;
    if (identity.reclaiming) {
      if (w.highwater_path.empty() || w.recovered_path.empty() || w.fence_applied_path.empty() || !w.tracker)
        throw std::runtime_error("wallet reclaim requires durable recovery state");
      // Preserve the writer ID on immutable claims and bindings. Only a sole
      // whole-tree owner may pass its authority to a new installation ticket.
      auto check_owner = [&](const std::vector<RangeRecord>& records) {
        for (const auto& r : records) {
          if (identity.range_owner.empty())
            identity.range_owner = r.device_id;
          if (!whole_tree_claim(r, identity.range_owner))
            throw std::runtime_error("SOLE_DEVICE_CONFLICT: recorded device grants require enrolment");
        }
      };
      check_owner(w.ranges);
      for (const auto& replica : replicas.contents)
        check_owner(replica.ranges);
      if (identity.range_owner.empty()) {
        std::array<uint8_t, 16> writer{};
        randombytes_buf(writer.data(), writer.size());
        identity.range_owner = hexa(writer);
      }
    }
    w.device_id = identity.range_owner.empty() ? identity.id : identity.range_owner;
    std::vector<uint8_t> display_id;
    const auto status = read_file_status(idp, display_id);
    if (status == ReadStatus::Unreadable)
      throw std::runtime_error("wallet device_id is unreadable");
    changed_ticket = status != ReadStatus::Ok || std::string(display_id.begin(), display_id.end()) != w.device_id;
    if (identity.primary && status == ReadStatus::Ok && changed_ticket)
      throw std::runtime_error("wallet device_id does not match the registered primary signer");
    if (require_grants || (!identity.primary && !identity.reclaiming)) {
      auto granted = [&](const std::vector<RangeRecord>& records) {
        return !effective_ranges(records, w.device_id, 0).empty() && !effective_ranges(records, w.device_id, 1).empty();
      };
      // An enrolled copy can retain its grants in the authenticated local range record.
      // A new identity needs a grant before autoload may modify the shared replica.
      if (!granted(w.ranges)) {
        if (std::none_of(replicas.contents.begin(), replicas.contents.end(), [&](const auto& replica) {
              return granted(replica.ranges);
            }))
          throw std::runtime_error("DEVICE_ENROLMENT_REQUIRED: enrol device " + w.device_id +
                                   " from an active wallet using enroldevice, place its authenticated vault at " +
                                   w.vault_path +
                                   (require_grants ? " and retry importmnemonic. " : " and retry unlock. ") +
                                   "If this is the only surviving wallet, "
                                   "use importmnemonic with sole_device=true and a synced node to reclaim it.");
      }
    }
  }
  const bool reclaiming = w.installation_device && w.installation_device->reclaiming;
  // A move changes the file's ticket suffix even when a sole-device reclaim keeps its old range owner.
  const bool new_writer = reclaiming || (w.installation_device && !w.installation_device->primary && changed_ticket);
  if (!replicas.own && previously_enrolled && (!new_writer || replicas.contents.empty()))
    throw std::runtime_error("configured signing-range vault is missing: restore this wallet's vault at " +
                             w.vault_path);
  load_vault_synced(w);
  load_vault_fresh(w);
  load_replica_set(w, replicas);
  const bool needs_grant = require_grants || (w.installation_device && !w.installation_device->primary && !reclaiming);
  // Enrolment checks every allocated signing tree before issuing the first ranges.
  // Make the initial receive root visible to that check after authenticating the vaults.
  if (!w.km->has_root(initial_receive_index))
    w.km->generate(initial_receive_index);
  if (!ensure_device_enrolled(w, previously_enrolled || needs_grant) && (needs_grant || reclaiming))
    throw std::runtime_error("DEVICE_ENROLMENT_REQUIRED: no usable grant for device " + w.device_id);
  if (reclaiming && !std::all_of(w.ranges.begin(), w.ranges.end(), [&](const RangeRecord& r) {
        return whole_tree_claim(r, w.device_id);
      }))
    throw std::runtime_error("SOLE_DEVICE_CONFLICT: recorded device grants require enrolment");
  if (!w.vault_replica_expected || legacy_dir ||
      (!replicas.contents.empty() && (replicas.contents.front().bindings.size() < w.signer->size() ||
                                      replicas.contents.front().ranges.size() < w.ranges.size())))
    autosave_vault(w, false, true);
  if (save_device_id) {
    if (!current_format)
      store_ranges(w);
    const std::vector<uint8_t> id(w.device_id.begin(), w.device_id.end());
    std::vector<uint8_t> old;
    if (!specie::wallet::read_file(idp, old) || old != id)
      specie::wallet::atomic_write(idp, id);
  }
  {
    WalletContext* wr = &w;
    w.signer->set_device(w.device_id, [wr]() { return usable_ranges(*wr); });
  }
  w.signer->set_freshness([wp]() -> bool {
    int64_t tip = current_tip(*wp);
    if (tip < 0)
      return true;
    if (wp->vault_sync_height < 0) {
      wp->vault_sync_height = tip;
      persist_vault_fresh(*wp, uint64_t(tip));
      return true;
    }
    if (single_device_topology(*wp, uint64_t(tip))) {
      wp->vault_sync_height = std::max(wp->vault_sync_height, tip);
      return true;
    }
    return vault_replica_fresh(wp->vault_sync_height, uint64_t(tip));
  });
  HighWater next = w.highwater;
  if (w.tracker && raise_observed_floors(w, *w.tracker, next))
    checkpoint_highwater(w, std::move(next));
  w.signer->set_floor_provider([wp, kmp](uint32_t change, uint32_t index, bool) -> uint64_t {
    const auto floor = wp->highwater.high_water_for(change, index);
    if (!wp->tracker)
      return floor;
    const auto& owner = kmp->tree_for(change, index).root();
    if (wp->tracker->has_unindexed_spend(owner))
      throw std::runtime_error("Missing or invalid leaf_index for a confirmed wallet spend. Rescan before signing.");
    return std::max(floor,
                    wp->tracker->observed_leaf_floor(owner, effective_ranges(wp->ranges, wp->device_id, change)));
  });
}

void persist_watchonly(WalletContext& w) {
  if (!w.km || w.watchonly_path.empty())
    return;
  const std::vector<uint8_t> bytes = specie::wallet::serialize_manifest(w.km->export_manifest(w.net));
  try {
    specie::wallet::atomic_write(w.watchonly_path, bytes);
  } catch (const std::exception& e) {
    wlog(LogLevel::Info, "watchonly", std::string("persist failed (non-fatal): ") + e.what());
  }
}

size_t load_watchonly(WalletContext& w) {
  if (w.watchonly_path.empty() || !w.tracker)
    return 0;
  std::ifstream f(w.watchonly_path, std::ios::binary);
  if (!f)
    return 0;
  const std::vector<uint8_t> bytes((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
  auto m = specie::wallet::deserialize_manifest(bytes);
  if (!m) {
    wlog(LogLevel::Info,
         "watchonly",
         "watchonly.dat is malformed or contains a non-canonical owner root — refusing to load");
    return 0;
  }
  for (const auto& r : m->roots) {
    w.tracker->watch_owner(r.owner);
    if (r.index == m->active_index)
      w.pub_active_root = r.owner;
  }
  return m->roots.size();
}

void wallet_lock(WalletContext& w) {
  w.km = nullptr;
  w.km_store.reset();
  w.signer.reset();
  w.installation_device.reset();
  sodium_memzero(w.vault_key.data(), w.vault_key.size());
  w.vault_key_ready = false;
}

void wallet_idle_lock_tick(WalletContext& w, int64_t idle_ms) {
  std::unique_lock<std::mutex> lk(g_wallet_mtx, std::try_to_lock);
  if (!lk.owns_lock() || !w.km)
    return;
  const auto idle =
      std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - g_last_activity).count();
  if (idle < idle_ms)
    return;
  wallet_lock(w);
  wlog(LogLevel::Info, "lock", "auto-locked after idle (" + std::to_string(idle / 1000) + "s)");
}

void load_durable_state(WalletContext& w) {
  load_outbound(w);
  recover_paid_from_bindings(w);
  for (const auto& e : w.outbound) {
    const std::vector<unsigned char> ob = ParseHex(e.pay_owner), sb = ParseHex(e.pay_salt);
    if (ob.size() != 48 || sb.size() != 48)
      continue;
    specie::wallet::Hash c{};
    if (specie_commit(e.amount, ob.data(), sb.data(), c.data()) == SPECIE_SIG_VALID)
      w.paid_invoices.insert(c);
  }
  load_fence_applied(w);
  load_recovered(w);
  wlog(LogLevel::Info,
       "load",
       "durable state loaded: used=" + std::to_string(w.used_coins.size()) +
           " paid_invoices=" + std::to_string(w.paid_invoices.size()) +
           " vault_synced=" + (w.vault_synced ? "1" : "0") + " fence_applied=" + (w.restore_fence_applied ? "1" : "0") +
           " recovered_height=" + std::to_string(w.recovered_height) +
           (w.provenance_unknown ? " provenance=UNKNOWN" : ""));
}

void throw_if_passphrase_cooldown(const WalletContext& w) {
  const auto now = std::chrono::steady_clock::now();
  if (now < w.unlock_cooldown_until) {
    const auto secs = std::chrono::duration_cast<std::chrono::seconds>(w.unlock_cooldown_until - now).count();
    throw JSONRPCError(RPC_WALLET_PASSPHRASE_INCORRECT,
                       "too many failed unlock attempts — wait " + std::to_string(secs + 1) + "s before retrying");
  }
}
void note_passphrase_miss(WalletContext& w) {
  w.unlock_fails++;
  if (w.unlock_fails >= 3) {
    const long secs = std::min<long>(300, 1L << std::min<unsigned>(w.unlock_fails - 2, 9));
    w.unlock_cooldown_until = std::chrono::steady_clock::now() + std::chrono::seconds(secs);
  }
}
void note_passphrase_ok(WalletContext& w) {
  w.unlock_fails = 0;
  w.unlock_cooldown_until = {};
}

bool wallet_sync_tick(WalletContext& w, int64_t interval_ms) {
  const auto now = std::chrono::steady_clock::now();
  if (now < w.sync_tick_next)
    return false;
  std::unique_lock<std::mutex> lk(g_wallet_mtx, std::try_to_lock);
  if (!lk.owns_lock())
    return false;
  if (!w.chain || !w.tracker)
    return false;
  w.sync_tick_next = now + std::chrono::milliseconds(interval_ms);
  const uint64_t before = w.highwater.last_scanned_height;
  try {
    const uint64_t reached = sync_logged(w, SYNC_TICK_BUDGET);
    const uint64_t node_count = w.tracker->last_node_count();
    const bool capped = node_count > 0 && reached < node_count - 1;
    if (capped)
      w.sync_tick_next = std::chrono::steady_clock::now() +
                         std::chrono::milliseconds(std::min<int64_t>(interval_ms, SYNC_TICK_CATCHUP_GAP_MS));
    if (!capped) {
      try {
        sweep_ready_twins(w, reached);
      } catch (const UniValue& err) {
        wlog(LogLevel::Debug, "sweep", err.write());
      }
    }
    if (reached > before + 100)
      wlog(LogLevel::Info,
           "sync",
           "catch-up: scanned " + std::to_string(before) + " -> " + std::to_string(reached) + " (" +
               std::to_string(reached - before) + " blocks this tick" + (capped ? "; more to do" : "") + ")");
  } catch (const std::exception& e) {
    w.sync_tick_next = now + std::chrono::milliseconds(SYNC_TICK_BACKOFF_MS);
    wlog(LogLevel::Debug, "sync", std::string("tick: node unavailable, backing off: ") + e.what());
  }
  return true;
}

void RegisterWalletRpc(CRPCTable& t) {
  static const CRPCCommand commands[]{
      {"wallet", &getinfo},           {"wallet", &getaddress},       {"wallet", &getnewaddress},
      {"wallet", &rotateaddress},     {"wallet", &enroldevice},      {"wallet", &getbalance},
      {"wallet", &listcoins},         {"wallet", &createinvoice},    {"wallet", &send},
      {"wallet", &bridgelock},        {"wallet", &estimatefee},      {"wallet", &buildtx},
      {"wallet", &listmaturing},      {"wallet", &gethistory},       {"wallet", &getreceipt},
      {"wallet", &markbackupdone},    {"wallet", &noteactivity},     {"wallet", &consolidationstatus},
      {"wallet", &consolidate},       {"wallet", &sweepowner},       {"wallet", &decodeinvoice},
      {"wallet", &bumpfee},           {"wallet", &generatemnemonic}, {"wallet", &startkeygen},
      {"wallet", &keygenstatus},      {"wallet", &minetowallet},     {"wallet", &exportwatchonly},
      {"wallet", &generatetoaddress}, {"wallet", &walletunlock},     {"wallet", &walletlock},
      {"wallet", &walletreconcile},   {"wallet", &createwallet},     {"wallet", &importmnemonic},
      {"wallet", &exportmnemonic},    {"wallet", &rescan},           {"wallet", &rebroadcast},
      {"wallet", &listpending},       {"wallet", &vaultstatus},      {"wallet", &vaultexport},
      {"wallet", &vaultimport},       {"wallet", &vaultlocation},    {"wallet", &vaultsetlocation},
  };
  for (const auto& c : commands)
    t.appendCommand(c.name, &c);
}

}
