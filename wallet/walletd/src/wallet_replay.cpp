// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Recover the exact wire of a bound payment and replay it when eligible on the active chain.
#include "wallet_replay.hpp"

#include "node_tx.hpp"
#include "wallet_log.hpp"
#include "wallet_rpc.hpp"
#include "specie/wallet/atomic_file.h"

#include <crypto/hex_base.h>
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <util/strencodings.h>

#include <algorithm>
#include <filesystem>
#include <fstream>
#include <iterator>

namespace specie::walletd {
using namespace specie::wallet;
namespace sfs = std::filesystem;

static std::string pending_path(const WalletContext& w, const std::string& txid_hex) {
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

std::vector<ReplayReservation> group_replay_reservations(std::map<Path, Binding> bindings) {
  std::vector<ReplayReservation> out;
  std::map<Msg, size_t> by_digest;
  for (auto& [path, binding] : bindings) {
    const auto [it, first] = by_digest.try_emplace(binding.dig, out.size());
    if (first)
      out.push_back({std::move(binding), {}, true});
    auto& payment = out[it->second];
    if (!first) {
      auto& prior = payment.binding;
      if (!(prior.replay == binding.replay) ||
          (!prior.input_slots.empty() && !binding.input_slots.empty() && prior.input_slots != binding.input_slots))
        payment.consistent = false;
      if (prior.input_slots.empty())
        prior.input_slots = std::move(binding.input_slots);
    }
    if (!payment.owners.emplace(std::pair{path.change, path.index}, path).second)
      payment.consistent = false;
  }
  return out;
}

std::optional<std::vector<ReservedReplayInput>> resolve_replay_inputs(const KeyManager& km,
                                                                      const ReplayReservation& payment,
                                                                      const std::map<Hash, std::vector<Coin>>& coins) {
  const auto& binding = payment.binding;
  const auto& inputs = binding.replay.inputs;
  if (!payment.consistent || inputs.empty() || binding.input_slots.size() != inputs.size())
    return std::nullopt;
  std::vector<ReservedReplayInput> resolved;
  std::set<uint32_t> matched_slots;
  std::set<Path> matched_paths;
  for (size_t i = 0; i < inputs.size(); ++i) {
    const auto entry = coins.find(inputs[i]);
    if (entry == coins.end())
      return std::nullopt;
    const auto& candidates = entry->second;
    const auto slot = binding.input_slots[i];
    if (!matched_slots.insert(slot).second)
      return std::nullopt;
    const auto matches = [slot](const Coin& c) { return c.slot == slot; };
    const auto coin = std::find_if(candidates.begin(), candidates.end(), matches);
    if (coin == candidates.end() || std::any_of(std::next(coin), candidates.end(), matches))
      return std::nullopt;
    const auto address = km.locate_owner(coin->owner);
    if (!address)
      return std::nullopt;
    const auto path = payment.owners.find(*address);
    if (path == payment.owners.end())
      return std::nullopt;
    matched_paths.insert(path->second);
    resolved.push_back({*coin, path->second});
  }
  if (matched_paths.size() != payment.owners.size())
    return std::nullopt;
  return resolved;
}

bool ReplayReservation::permitted_by(const BindOnceSigner& signer, const KeyManager& km) const {
  const auto& destination = signer.recovery_destination();
  if (!destination)
    return true;
  return consistent && !owners.empty() && !km.locate_owner(*destination) &&
         std::all_of(owners.begin(), owners.end(), [&](const auto& owner) {
           return signer.permits_replay(owner.second, binding.replay);
         });
}

static std::optional<std::vector<uint8_t>> reconstruct_wire(WalletContext& w,
                                                            const ReplayReservation& payment,
                                                            const std::map<Hash, std::vector<Coin>>& coins) {
  const auto& rb = payment.binding.replay;
  if (rb.version != 1 && rb.version != 2)
    return std::nullopt;
  const auto inputs = resolve_replay_inputs(*w.km, payment, coins);
  if (!inputs)
    return std::nullopt;
  Tx tx;
  tx.version = rb.version;
  tx.fee = rb.fee_max;
  tx.expiry_height = rb.expiry_height;
  tx.network_id = rb.network_id;
  tx.fork_id = rb.fork_id;
  tx.outputs = rb.outputs;
  if (rb.version == 2) {
    tx.chain_id = rb.chain_id;
    tx.a_lock = rb.a_lock;
    tx.mint_selector = rb.mint_selector;
    tx.dest = rb.dest;
    tx.nonce = rb.nonce;
  }
  for (const auto& input : *inputs)
    tx.inputs.push_back(TxIn{input.coin});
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
  if (got != payment.binding.dig)
    return std::nullopt;
  SignedTx st;
  st.tx = tx;
  st.txid = got;
  for (const auto& input : *inputs) {
    try {
      st.sigs.push_back(w.signer->resign(input.path));
    } catch (...) {
      return std::nullopt;
    }
  }
  auto wire = w.serialize_signed(st);
  record_paid_outputs(w, tx.outputs);
  return wire;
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

static std::set<std::string> settled_spend_txids(WalletContext& w, uint64_t tip) {
  std::set<std::string> out;
  if (!w.signer || !w.tracker)
    return out;
  std::set<Hash> confirmed;
  for (const auto& coin : w.tracker->coins())
    if (coin.spent && tip >= coin.spent_height && tip - coin.spent_height >= CONFIRM_DEPTH_D)
      confirmed.insert(coin.spent_txid);
  for (const auto& [path, binding] : w.signer->bindings()) {
    if (!binding.replay.inputs.empty() && confirmed.contains(binding.dig))
      out.insert(HexStr(binding.dig));
  }
  return out;
}

std::set<std::string> settled_spend_txids_for_test(WalletContext& w, uint64_t tip) {
  return settled_spend_txids(w, tip);
}

std::vector<ReplayResult> replay_payments(WalletContext& w, uint64_t tip, std::optional<std::string> requested_txid) {
  std::set<std::string> included;
  for (const auto& coin : w.tracker->coins()) {
    included.insert(HexStr(coin.txid));
    if (coin.spent)
      included.insert(HexStr(coin.spent_txid));
  }
  if (!w.signer && (has_recovery_ticket(w.keys_dir) || has_handoff_receiver_ticket(w.keys_dir)))
    throw JSONRPCError(RPC_WALLET_UNLOCK_NEEDED, "Open the wallet to verify its signing role and the recorded batch");
  // A loose signed wire cannot establish its journal paths or the fixed destination.
  const bool recovering = w.signer && w.signer->recovery_destination();
  auto targets = recovering ? decltype(load_pending_wires(w)){} : load_pending_wires(w);
  if (requested_txid) {
    *requested_txid = ToLower(*requested_txid);
    std::erase_if(targets, [&](const auto& wire) { return wire.first != *requested_txid; });
  }
  const bool needs_journal =
      !requested_txid || (targets.empty() && requested_txid->size() == 2 * Msg{}.size() && IsHex(*requested_txid));
  if (needs_journal && w.signer && w.km && w.digest && w.serialize_signed) {
    std::set<std::string> have;
    for (const auto& wire : targets)
      have.insert(wire.first);
    std::map<Hash, std::vector<Coin>> coins;
    for (const auto& coin : w.tracker->coins())
      coins[coin.commitment].push_back(coin);
    auto bindings = w.signer->bindings();
    if (requested_txid) {
      const auto wanted = ParseHex(*requested_txid);
      std::erase_if(bindings, [&](const auto& entry) { return !std::ranges::equal(entry.second.dig, wanted); });
    }
    for (const auto& payment : group_replay_reservations(std::move(bindings))) {
      const auto txid = HexStr(payment.binding.dig);
      if (recovering && !payment.permitted_by(*w.signer, *w.km))
        continue;
      if (have.contains(txid))
        continue;
      if (auto wire = reconstruct_wire(w, payment, coins))
        targets.emplace_back(txid, std::move(*wire));
    }
  }
  if (requested_txid && targets.empty())
    throw JSONRPCError(RPC_INVALID_PARAMETER,
                       "no pending wire for that txid, and the wallet could not reconstruct it from the binding.");
  const std::set<std::string> settled = settled_spend_txids(w, tip);
  std::vector<ReplayResult> results;
  for (const auto& [txid, wire] : targets) {
    const auto prospective = check_replay_wire(wire, w.net, tip + 1);
    const bool applicable = prospective && HexStr(prospective->txid) == txid;
    const char* local_status = nullptr;
    if (!applicable) {
      local_status = "domain-not-applicable";
    } else if (included.count(txid)) {
      local_status = "confirming";
      if (settled.count(txid)) {
        prune_wire(w, txid);
        local_status = "confirmed";
      }
    } else if (!prospective->signatures_valid) {
      local_status = "signature-verification-failed";
    } else if (tip >= prospective->expiry_height) {
      local_status = "expired";
    }
    if (local_status) {
      results.push_back({txid, local_status, wire.size(), std::nullopt});
      continue;
    }
    if (w.signer && !recovering)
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
    ReplayResult result{txid, status, wire.size(), std::nullopt};
    if (o == ReplayOutcome::Failed || o == ReplayOutcome::Abandoned)
      result.error = msg;
    results.push_back(std::move(result));
    wlog(LogLevel::Info, "rebroadcast", txid.substr(0, 16) + "… -> " + status);
  }
  return results;
}

}
