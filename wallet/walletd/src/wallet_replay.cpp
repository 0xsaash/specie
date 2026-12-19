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

static std::optional<std::vector<uint8_t>> reconstruct_wire(WalletContext& w, const Msg& dig) {
  if (!w.signer || !w.km || !w.tracker || !w.digest || !w.serialize_signed)
    return std::nullopt;
  const auto bindings = w.signer->bindings();
  const Binding* record = nullptr;
  for (const auto& [path, binding] : bindings) {
    if (binding.dig != dig)
      continue;
    if (record &&
        (!(record->replay == binding.replay) ||
         (!record->input_slots.empty() && !binding.input_slots.empty() && record->input_slots != binding.input_slots)))
      return std::nullopt;
    if (!record || record->input_slots.empty())
      record = &binding;
  }
  if (!record)
    return std::nullopt;
  const auto& rb = record->replay;
  if (rb.version != 1 && rb.version != 2)
    return std::nullopt;

  std::map<Hash, std::vector<Coin>> by_commit;
  for (const auto& c : w.tracker->coins())
    by_commit[c.commitment].push_back(c);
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
  for (size_t i = 0; i < rb.inputs.size(); ++i) {
    auto entry = by_commit.find(rb.inputs[i]);
    if (entry == by_commit.end() || entry->second.empty())
      return std::nullopt;
    auto& candidates = entry->second;
    auto coin = candidates.begin();
    if (record->input_slots.empty()) {
      if (candidates.size() != 1)
        return std::nullopt;
    } else {
      coin = std::find_if(candidates.begin(), candidates.end(), [&](const Coin& c) {
        return c.slot.value_or(0) == record->input_slots.at(i);
      });
      if (coin == candidates.end())
        return std::nullopt;
    }
    tx.inputs.push_back(TxIn{*coin});
    candidates.erase(coin);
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
    for (const auto& [path, b] : bindings)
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
  std::map<Hash, std::vector<Coin>> by_commit;
  for (const auto& c : w.tracker->coins())
    by_commit[c.commitment].push_back(c);
  std::set<std::string> seen;
  for (const auto& [path, b] : w.signer->bindings()) {
    (void)path;
    const std::string txid = HexStr(b.dig);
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

std::set<std::string> settled_spend_txids_for_test(WalletContext& w, uint64_t tip) {
  return settled_spend_txids(w, tip);
}

std::vector<ReplayResult> replay_payments(WalletContext& w,
                                          uint64_t tip,
                                          const std::optional<std::string>& requested_txid) {
  std::set<std::string> included;
  for (const auto& coin : w.tracker->coins()) {
    included.insert(HexStr(coin.txid));
    if (coin.spent)
      included.insert(HexStr(coin.spent_txid));
  }
  std::vector<std::pair<std::string, std::vector<uint8_t>>> targets;
  if (requested_txid) {
    const std::string& want = *requested_txid;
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
      throw JSONRPCError(RPC_INVALID_PARAMETER,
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
        const std::string txid = HexStr(b.dig);
        if (have.count(txid))
          continue;
        if (auto wire = reconstruct_wire(w, b.dig))
          targets.push_back({txid, *wire});
      }
    }
  }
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
    ReplayResult result{txid, status, wire.size(), std::nullopt};
    if (o == ReplayOutcome::Failed || o == ReplayOutcome::Abandoned)
      result.error = msg;
    results.push_back(std::move(result));
    wlog(LogLevel::Info, "rebroadcast", txid.substr(0, 16) + "… -> " + status);
  }
  return results;
}

}
