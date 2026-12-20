// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Store payment history and paid commitments, and reconcile bindings with observed spends.
#include "wallet_payments.hpp"
#include "wallet_state_files.hpp"
#include "node_tx.hpp"
#include "wallet_scan.hpp"

#include "wallet_log.hpp"
#include "wallet_replay.hpp"
#include "wallet_rpc.hpp"
#include "specie/wallet/abi.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/specie_wallet.h"
#include "specie/wallet/wallet_mac.h"

#include <crypto/hex_base.h>
#include <rpc/protocol.h>
#include <rpc/request.h>

#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <cstring>
#include <sstream>
#include <stdexcept>
#include <utility>

namespace specie::walletd {
using namespace specie::wallet;

static constexpr char HIST_MAGIC[8] = {'S', 'P', 'C', 'H', 'I', 'S', 'T', '1'};

static void persist_outbound(const WalletContext& w) {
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
    if (p.size() != 7)
      throw std::runtime_error("invalid wallet history record");
    OutboundTx e;
    e.txid = p[0];
    e.amount = std::strtoull(p[1].c_str(), nullptr, 10);
    e.kind = p[2];
    e.counterparty = p[3];
    e.time = std::strtoll(p[4].c_str(), nullptr, 10);
    e.pay_owner = p[5];
    e.pay_salt = p[6];
    w.outbound.push_back(std::move(e));
  }
}

void record_outbound(WalletContext& w,
                     const std::string& txid,
                     uint64_t amount,
                     const std::string& kind,
                     const std::string& counterparty,
                     const std::string& pay_owner,
                     const std::string& pay_salt) {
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
  // The committed binding is already durable. Rebuild the in-memory invoice
  // index without making a second disk write for each recovered payment.
  std::set<Hash> seen;
  for (const auto& [path, binding] : w.signer->bindings()) {
    if (!seen.insert(binding.dig).second)
      continue;
    const auto& outputs = binding.replay.outputs;
    for (size_t i = 0; i + 1 < outputs.size(); ++i) {
      const auto& output = outputs[i];
      Hash commitment{};
      if (specie_commit(output.amount, output.owner.data(), output.salt.data(), commitment.data()) == SPECIE_SIG_VALID)
        w.paid_invoices.insert(commitment);
    }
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

struct PaymentObservations {
  std::map<Hash, std::vector<Coin>> by_commit;
  std::map<Hash, uint64_t> included;

  explicit PaymentObservations(const CoinTracker& tracker) {
    auto include = [&](const Hash& txid, uint64_t height) {
      auto [it, inserted] = included.emplace(txid, height);
      if (!inserted)
        it->second = std::min(it->second, height);
    };
    for (const auto& coin : tracker.coins()) {
      by_commit[coin.commitment].push_back(coin);
      include(coin.txid, coin.height);
      if (coin.spent)
        include(coin.spent_txid, coin.spent_height);
    }
  }
};

static PaymentStatus classify_payment(const Binding& b,
                                      const PaymentObservations& observations,
                                      const std::optional<std::set<std::string>>& mempool_txids,
                                      uint64_t tip,
                                      bool cached_wire) {
  const auto& rb = b.replay;
  PaymentStatus ps;
  ps.expiry_height = rb.expiry_height;
  if ((rb.version != 1 && rb.version != 2) || rb.inputs.empty()) {
    ps.status = "unknown";
    return ps;
  }
  if (auto found = observations.included.find(b.dig); found != observations.included.end()) {
    ps.height = found->second;
    ps.depth = tip >= ps.height ? tip - ps.height : 0;
    ps.status = ps.depth >= CONFIRM_DEPTH_D ? "settled" : "confirming";
    return ps;
  }

  // A later twin can be the only coin we see. Only the recorded slot identifies the original input.
  bool complete = !b.input_slots.empty();
  for (size_t i = 0; i < b.input_slots.size(); ++i) {
    auto it = observations.by_commit.find(rb.inputs.at(i));
    if (it == observations.by_commit.end()) {
      complete = false;
      continue;
    }
    bool spent = false, live = false;
    for (const Coin& coin : it->second) {
      if (coin.slot != b.input_slots[i])
        continue;
      spent |= coin.spent;
      live |= !coin.spent;
    }
    if (spent && !live) {
      ps.status = "replaced";
      return ps;
    }
    complete &= live;
  }
  const bool expired = rb.expiry_height && tip >= rb.expiry_height;
  if (complete && expired) {
    ps.status = "expired";
    ps.release_height = rb.expiry_height + EXPIRY_RELEASE_MARGIN_BLOCKS;
    return ps;
  }
  ps.resendable = tip < rb.expiry_height && (cached_wire || complete);
  if (mempool_txids && mempool_txids->contains(HexStr(b.dig))) {
    ps.status = "pending";
    ps.in_mempool = 1;
  } else if (!complete) {
    ps.status = "recorded";
  } else if (mempool_txids) {
    ps.status = "dropped";
    ps.in_mempool = 0;
  } else {
    ps.status = "pending";
  }
  return ps;
}

std::optional<std::set<std::string>> mempool_ids(ChainClient& chain) {
  try {
    std::set<std::string> ids;
    for (const auto& tx : chain.get_mempool())
      ids.insert(HexStr(tx.txid));
    return ids;
  } catch (const std::exception&) {
    return std::nullopt;
  }
}

std::vector<RecordedRecoveryPayment> recorded_recovery_payments(const WalletContext& w,
                                                                const AddressRecoveryRecords& records,
                                                                const std::vector<WTx>& mempool,
                                                                uint64_t tip) {
  std::vector<RecordedRecoveryPayment> out;
  if (records.bindings.empty())
    return out;
  const PaymentObservations observations(*w.tracker);
  std::optional<std::set<std::string>> ids(std::in_place);
  for (const auto& tx : mempool)
    ids->insert(HexStr(tx.txid));
  for (const auto& [leaf, binding] : records.bindings) {
    const auto& replay = binding.replay;
    if (replay.version != 1 || replay.inputs.empty() || replay.outputs.empty() || !replay.expiry_height ||
        replay.network_id != signing_network_id(w.net) || !height_where_fork_applies(replay.network_id, replay.fork_id))
      continue;
    RecordedRecoveryPayment payment{leaf, binding.dig, {}, classify_payment(binding, observations, ids, tip, false)};
    if (payment.observation.status == "dropped")
      payment.observation.status = "unobserved";
    for (const auto& output : replay.outputs)
      payment.destinations.insert(output.owner);
    out.push_back(std::move(payment));
  }
  return out;
}

PaymentStatus observe_payment(const WalletContext& w, const Binding& binding) {
  const PaymentStatus recorded{"recorded", 0, 0, binding.replay.expiry_height};
  if (!w.chain || !w.tracker)
    return recorded;
  try {
    const auto node = w.chain->node_status();
    if (!node.known || node.chain != node_chain_name(w.net) || node.blocks < 0 || !w.chain->node_network_synced())
      return recorded;
    // Query a snapshot: observing a payment must not release inputs or persist any signing state.
    auto snapshot = *w.tracker;
    const auto tip = snapshot.sync(*w.chain, SYNC_CHUNK_BLOCKS, std::chrono::steady_clock::now() + SYNC_WALL_BUDGET);
    if (tip != uint64_t(node.blocks))
      return recorded;
    const auto mempool = mempool_ids(*w.chain);
    if (w.chain->get_block_count() != tip + 1 || snapshot.scanned_hash_at(tip) != w.chain->get_block_hash(tip))
      return recorded;
    auto ps = classify_payment(binding, PaymentObservations(snapshot), mempool, tip, false);
    if (ps.status == "pending" && !mempool)
      return recorded;
    if (ps.status == "dropped")
      ps.status = "unobserved";
    return ps;
  } catch (const std::exception&) {
    return recorded;
  }
}

std::map<std::string, PaymentStatus> outbound_payment_statuses(
    WalletContext& w,
    uint64_t tip,
    const std::optional<std::set<std::string>>& mempool_txids) {
  std::map<std::string, PaymentStatus> out;
  if (!w.signer || !w.tracker)
    return out;
  const PaymentObservations observations(*w.tracker);
  std::set<std::string> wires;
  for (const auto& [txid, wire] : load_pending_wires(w)) {
    (void)wire;
    wires.insert(txid);
  }
  const auto domain = prospective_signing_domain(w.net, tip);
  const auto frozen_branches = frozen_branches_of(w);
  for (const auto& payment : group_replay_reservations(w.signer->bindings())) {
    const std::string txid = HexStr(payment.binding.dig);
    const bool cached = !w.signer->recovery_destination() && wires.contains(txid);
    auto status = classify_payment(payment.binding, observations, mempool_txids, tip, cached);
    const auto& replay = payment.binding.replay;
    const bool frozen = std::any_of(payment.owners.begin(), payment.owners.end(), [&](const auto& entry) {
      const auto& path = entry.second;
      return frozen_branches.contains(path.change) || w.signer->owner_conflicted(path.change, path.index);
    });
    if (frozen || replay.network_id != domain.network_id || replay.fork_id != domain.fork_id ||
        (w.signer->recovery_destination() && (!w.km || !payment.permitted_by(*w.signer, *w.km))))
      status.resendable = false;
    if (status.resendable && !cached)
      status.resendable = w.km && resolve_replay_inputs(*w.km, payment, observations.by_commit).has_value();
    out.emplace(txid, std::move(status));
  }
  return out;
}
}
