// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Store payment history and paid commitments, and reconcile bindings with observed spends.
#include "wallet_payments.hpp"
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

static PaymentStatus classify_payment(const Binding& b,
                                      const std::map<Hash, std::vector<Coin>>& by_commit,
                                      const std::optional<std::set<std::string>>& mempool_txids,
                                      uint64_t tip,
                                      bool cached_wire) {
  const std::string txid = HexStr(b.dig);
  const ReplayBlob& rb = b.replay;
  PaymentStatus ps;
  ps.expiry_height = rb.expiry_height;
  if ((rb.version != 1 && rb.version != 2) || rb.inputs.empty()) {
    ps.status = "unknown";
    return ps;
  }
  bool by_this = false, by_other = false;
  uint64_t h = 0;
  for (size_t i = 0; i < rb.inputs.size(); ++i) {
    auto it = by_commit.find(rb.inputs[i]);
    if (it == by_commit.end())
      continue;
    bool spent_elsewhere = false, live = false;
    for (const Coin& coin : it->second) {
      if (coin.spent && coin.spent_txid == b.dig) {
        h = by_this ? std::min(h, coin.spent_height) : coin.spent_height;
        by_this = true;
      }
      if (!b.input_slots.empty() && coin.slot.value_or(0) != b.input_slots.at(i))
        continue;
      spent_elsewhere |= coin.spent && coin.spent_txid != b.dig;
      live |= !coin.spent;
    }
    by_other |= spent_elsewhere && !live;
  }
  if (by_this) {
    ps.height = h;
    ps.depth = tip >= h ? tip - h : 0;
    ps.status = (ps.depth >= CONFIRM_DEPTH_D) ? "settled" : "confirming";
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
    ps.resendable = cached_wire || std::all_of(rb.inputs.begin(), rb.inputs.end(), [&](const Hash& input) {
                      return by_commit.count(input) != 0;
                    });
  }
  return ps;
}

static std::map<Hash, std::vector<Coin>> group_coins(const CoinTracker& tracker) {
  std::map<Hash, std::vector<Coin>> grouped;
  for (const auto& c : tracker.coins())
    grouped[c.commitment].push_back(c);
  return grouped;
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
    auto ps = classify_payment(binding, group_coins(snapshot), mempool, tip, false);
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
  const auto by_commit = group_coins(*w.tracker);
  std::set<std::string> wires;
  for (const auto& [txid, wire] : load_pending_wires(w)) {
    (void)wire;
    wires.insert(txid);
  }
  std::set<std::string> seen;
  for (const auto& [path, b] : w.signer->bindings()) {
    (void)path;
    const std::string txid = HexStr(b.dig);
    if (!seen.insert(txid).second)
      continue;
    out[txid] = classify_payment(b, by_commit, mempool_txids, tip, wires.count(txid));
  }
  return out;
}
}
