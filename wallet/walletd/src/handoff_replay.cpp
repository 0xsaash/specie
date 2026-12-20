// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Check cached payments against the original journal without regenerating or broadcasting signatures.
#include "handoff_state.hpp"
#include "node_tx.hpp"
#include "wallet_payments.hpp"
#include "wallet_rpc.hpp"
#include "specie/wallet/atomic_file.h"
#include <crypto/hex_base.h>
#include <filesystem>
#include <tx/transaction.hpp>

namespace specie::walletd {
using namespace specie::wallet;
namespace {
[[noreturn]] void incomplete(const char* detail) {
  throw std::runtime_error(std::string("HANDOFF_SOURCE_INCOMPLETE: ") + detail);
}

struct BoundPayment {
  const Binding* binding;
  std::map<OwnerRoot, uint32_t> leaves;
  std::optional<PaymentRequest> request;
};

void check_wire(const std::vector<uint8_t>& wire, const BoundPayment& payment, Network net) {
  const auto& binding = *payment.binding;
  const auto& rb = binding.replay;
  specie::tx::SpecieTransaction tx;
  if (!specie::tx::Deserialize(wire, tx) || tx.inputs.empty() || tx.inputs.size() != rb.inputs.size() ||
      tx.outputs.empty() || tx.outputs.size() != rb.outputs.size())
    incomplete("invalid cached payment");
  const auto height = height_where_fork_applies(rb.network_id, rb.fork_id);
  Hash id;
  if (rb.network_id != signing_network_id(net) || !height || !specie::tx::Txid(tx, rb.network_id, *height, id) ||
      id != binding.dig)
    incomplete("cached payment does not match the recorded transaction ID and signing domain");

  ReplayBlob replay;
  replay.version = tx.version;
  replay.network_id = rb.network_id;
  replay.fork_id = rb.fork_id;
  replay.expiry_height = tx.expiry_height;
  replay.fee_max = tx.fee_max;
  replay.chain_id = tx.chain_id;
  replay.a_lock = tx.a_lock;
  replay.mint_selector = tx.mint_selector;
  replay.dest = tx.dest;
  replay.nonce = tx.nonce;
  uint64_t input_total = 0, output_total = 0;
  std::set<OwnerRoot> signed_owners;
  for (size_t i = 0; i < tx.inputs.size(); ++i) {
    const auto& input = tx.inputs[i];
    Hash commitment;
    if (!specie::tx::Commitment(input.amount, input.owner, input.salt, commitment) ||
        (!binding.input_slots.empty() && binding.input_slots.at(i) != input.index))
      incomplete("cached input disagrees with the original reservation");
    const auto leaf = payment.leaves.find(input.owner);
    if (leaf == payment.leaves.end())
      incomplete("cached payment lacks a binding for its input owner");
    verify_signed_leaf(input.owner, id, leaf->second, input.sig, input.sig.size());
    signed_owners.insert(input.owner);
    replay.inputs.push_back(commitment);
    input_total += input.amount;
  }
  for (const auto& output : tx.outputs) {
    if (output.index != 0)
      incomplete("cached payment has a different output placement from the wallet wire");
    replay.outputs.push_back({output.amount, output.owner, output.salt});
    output_total += output.amount;
  }
  // The digest omits the provisional final amount and placement. Check the original wallet form as well.
  if (!(replay == rb) || signed_owners.size() != payment.leaves.size() ||
      input_total != output_total + tx.fee_max + tx.a_lock)
    incomplete("cached payment disagrees with the bound replay intent");
}
}

std::map<Hash, std::vector<uint8_t>> collect_handoff_wires(const WalletContext& w,
                                                           const SigningJournalSnapshot& journal) {
  std::map<std::string, BoundPayment> payments;
  std::map<std::array<uint8_t, 32>, Hash> ids;
  std::set<Hash> reserved_inputs;
  for (const auto& [path, binding] : journal.bindings) {
    const auto& replay = binding.replay;
    if (replay.inputs.empty() && !binding.request)
      continue;  // A standalone leaf reservation still travels in the journal.
    if (replay.inputs.empty() || replay.outputs.empty() || replay.network_id != signing_network_id(w.net) ||
        !height_where_fork_applies(replay.network_id, replay.fork_id))
      incomplete("a payment has no usable replay intent in this wallet's signing domain");
    reserved_inputs.insert(replay.inputs.begin(), replay.inputs.end());
    auto [it, inserted] = payments.try_emplace(HexStr(binding.dig), BoundPayment{&binding, {}, {}});
    auto& payment = it->second;
    const auto& prior = *payment.binding;
    if (!(prior.replay == replay) ||
        (!prior.input_slots.empty() && !binding.input_slots.empty() && prior.input_slots != binding.input_slots))
      incomplete("bindings for the same payment disagree");
    if (prior.input_slots.empty())
      payment.binding = &binding;
    if (binding.request) {
      auto [id, fresh] = ids.emplace(binding.request->id, binding.dig);
      if ((!fresh && id->second != binding.dig) || (payment.request && payment.request != binding.request))
        incomplete("payment IDs disagree across signing reservations");
      payment.request = binding.request;
    }
    const auto& owner = w.km->allocated_roots(path.change).at(path.index);
    if (!payment.leaves.emplace(owner, path.leaf).second)
      incomplete("a payment has multiple reserved leaves for one owner");
  }
  for (const auto& pending : w.pending_spends)
    if (!reserved_inputs.contains(pending))
      incomplete("a pending input has no signing reservation");

  std::map<Hash, std::vector<uint8_t>> wires;
  namespace fs = std::filesystem;
  if (!w.pending_dir.empty()) {
    const auto dir = fs::symlink_status(w.pending_dir);
    if (fs::exists(dir) && !fs::is_directory(dir))
      incomplete("the pending payment store is not a directory");
    if (fs::is_directory(dir)) {
      for (const auto& entry : fs::directory_iterator(w.pending_dir)) {
        const auto& path = entry.path();
        if (path.extension() != ".wire")
          continue;
        const auto it = payments.find(path.stem().string());
        if (it == payments.end() || !fs::is_regular_file(entry.symlink_status()))
          incomplete("a cached payment is unreadable or has no signing reservation");
        std::vector<uint8_t> bytes;
        if (read_file_status(path.string(), bytes) != ReadStatus::Ok)
          incomplete("a cached payment could not be read");
        check_wire(bytes, it->second, w.net);
        wires.emplace(it->second.binding->dig, std::move(bytes));
      }
    }
  }
  for (const auto& [id, payment] : payments)
    if (payment.binding->input_slots.empty() && !wires.contains(payment.binding->dig) &&
        observe_payment(w, *payment.binding).status != "settled")
      incomplete("a payment without original input slots needs its exact replay wire or verified settlement");
  return wires;
}
}
