// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Builds unsigned send, coin-controlled send and bridge-lock transactions from coins.
// Enforces the consensus limits client-side (fee floor, dust floor, per-output and aggregate caps),
// so the wallet never signs a transaction the node would reject or that could never be included.
// Payments use a fixed recipient output followed by a floating self-change output that the node
// recomputes; the security fee is folded into the signed fee ceiling.

#include "specie/wallet/tx_builder.h"

#include <algorithm>

#include "specie/wallet/consts.h"
#include "specie/wallet/fee_model.h"
#include "specie/wallet/specie_wallet.h"

namespace specie::wallet {

namespace {
void check_capacity_2out(uint64_t sum, uint64_t amount, uint64_t fee) {
  if (fee > uint64_t(A_MAX))
    throw BuildError("fee_max exceeds A_max");
  if (amount > uint64_t(A_MAX))
    throw BuildError("recipient amount exceeds A_max");
  if (sum - amount > uint64_t(A_MAX))
    throw BuildError("self-change can exceed A_max at low fee — split the payment across outputs");
  if (sum > uint64_t(2) * uint64_t(A_MAX) + fee)
    throw BuildError("aggregate inputs exceed capacity (2*A_max + fee)");
}
}

Tx TxBuilder::build(const std::vector<Coin>& spendable, const BuildRequest& req) {
  uint64_t fee = req.fee == 0 ? uint64_t(F_FEE_UNITS) : req.fee;
  if (fee < uint64_t(F_FEE_UNITS))
    throw BuildError("fee below F_FEE floor");
  if (req.amount < uint64_t(FLOOR_UNITS))
    throw BuildError("amount below FLOOR");

  const uint64_t target = req.amount + fee;
  // The node recomputes the last output, so the recipient must not be last: always fund a
  // self-change output of at least the floor, and fail rather than fold dust into the fee.
  const uint64_t need = target + uint64_t(FLOOR_UNITS);

  std::vector<Coin> coins = spendable;
  std::stable_sort(coins.begin(), coins.end(), [](const Coin& a, const Coin& b) {
    if (a.amount != b.amount)
      return a.amount > b.amount;
    return a.commitment < b.commitment;
  });

  std::vector<TxIn> selected;
  uint64_t sum = 0;
  for (auto first = coins.begin(); first != coins.end() && sum < need + sec_fee_at_height(sum, req.height);) {
    auto end = std::find_if(first, coins.end(), [&](const Coin& c) { return c.commitment != first->commitment; });
    if (selected.size() + size_t(end - first) > size_t(MAX_INPUTS)) {
      if (end - first > 1)
        throw BuildError("TWIN_INPUT_LIMIT: equal-commitment coins must fit together within MAX_INPUTS");
      break;
    }
    for (; first != end; ++first) {
      selected.push_back(TxIn{*first});
      sum += first->amount;
    }
  }
  if (sum < target) {
    uint64_t total = 0;
    for (const auto& c : coins)
      total += c.amount;
    if (total < target)
      throw BuildError("insufficient funds");
    throw BuildError("funds need more than MAX_INPUTS inputs; consolidate first");
  }

  const uint64_t sec = sec_fee_at_height(sum, req.height);
  const uint64_t fee_max = fee + sec;
  const uint64_t change_pre = sum - target;
  if (change_pre < uint64_t(FLOOR_UNITS) + sec)
    throw BuildError("dust change: the selected coins leave sub-FLOOR change after the security fee — add "
                     "inputs, lower the amount, or sweep to self (a payment needs a self-change output ≥ "
                     "FLOOR; the recipient cannot be the node-recomputed floating output)");
  const uint64_t change = change_pre - sec;
  check_capacity_2out(sum, req.amount, fee_max);

  Salt rsalt = req.recipient_salt ? *req.recipient_salt : salts_.next();
  Tx tx;
  tx.inputs = std::move(selected);
  tx.outputs.push_back(TxOut{req.amount, req.recipient, rsalt});
  tx.outputs.push_back(TxOut{change, req.change_owner, req.change_salt ? *req.change_salt : salts_.next()});
  tx.fee = fee_max;
  tx.expiry_height = req.height + EXPIRY_DELTA_BLOCKS;

  if (!tx.conserves())
    throw BuildError("internal: value not conserved");
  return tx;
}

Tx TxBuilder::build_autosized(const std::vector<Coin>& spendable, const BuildRequest& req_in, uint64_t base_fee) {
  BuildRequest req = req_in;
  if (!req.recipient_salt)
    req.recipient_salt = Salt{};
  if (!req.change_salt)
    req.change_salt = Salt{};
  size_t prev = 0;
  req.fee = fee_ceiling_for(1, 2, base_fee);
  Tx tx = build(spendable, req);
  while (tx.inputs.size() != prev) {
    prev = tx.inputs.size();
    req.fee = fee_ceiling_for(prev, 2, base_fee);
    tx = build(spendable, req);
  }
  return tx;
}

Tx TxBuilder::build_from(const std::vector<Coin>& selected, const BuildRequest& req) {
  uint64_t fee = req.fee == 0 ? uint64_t(F_FEE_UNITS) : req.fee;
  if (fee < uint64_t(F_FEE_UNITS))
    throw BuildError("fee below F_FEE floor");
  if (req.amount < uint64_t(FLOOR_UNITS))
    throw BuildError("amount below FLOOR");
  if (selected.empty())
    throw BuildError("no coins selected");
  if (selected.size() > size_t(MAX_INPUTS))
    throw BuildError("selection exceeds MAX_INPUTS; consolidate first");

  std::vector<TxIn> ins;
  uint64_t sum = 0;
  for (const auto& c : selected) {
    ins.push_back(TxIn{c});
    sum += c.amount;
  }
  const uint64_t target = req.amount + fee;
  if (sum < target)
    throw BuildError("selected coins do not cover amount + fee");

  const uint64_t sec = sec_fee_at_height(sum, req.height);
  const uint64_t fee_max = fee + sec;
  const uint64_t change_pre = sum - target;
  if (change_pre < uint64_t(FLOOR_UNITS) + sec)
    throw BuildError("dust change: the selected coins leave sub-FLOOR change after the security fee — pick "
                     "coins that leave a self-change output ≥ FLOOR, or lower the amount");
  const uint64_t change = change_pre - sec;
  check_capacity_2out(sum, req.amount, fee_max);

  Salt rsalt = req.recipient_salt ? *req.recipient_salt : salts_.next();
  Tx tx;
  tx.inputs = std::move(ins);
  tx.outputs.push_back(TxOut{req.amount, req.recipient, rsalt});
  tx.outputs.push_back(TxOut{change, req.change_owner, req.change_salt ? *req.change_salt : salts_.next()});
  tx.fee = fee_max;
  tx.expiry_height = req.height + EXPIRY_DELTA_BLOCKS;

  if (!tx.conserves())
    throw BuildError("internal: value not conserved");
  return tx;
}

Tx TxBuilder::build_bridge_lock(const std::vector<Coin>& selected, const BridgeLockRequest& req) {
  uint64_t fee = req.fee == 0 ? fee_ceiling_for(selected.size(), 1, req.base_fee, 2) : req.fee;
  if (fee < uint64_t(F_FEE_UNITS))
    throw BuildError("fee below F_FEE floor");
  if (req.a_lock < uint64_t(FLOOR_UNITS) + uint64_t(F_FEE_UNITS))
    throw BuildError("lock amount below the lock-amount equality minimum (F_FEE + FLOOR)");
  if (selected.empty())
    throw BuildError("no coins selected");
  if (selected.size() > size_t(MAX_INPUTS))
    throw BuildError("selection exceeds MAX_INPUTS; consolidate first");

  Hash mc{};
  specie_mint_commitment(req.chain_id.data(), req.mint_selector, req.dest.data(), req.nonce.data(), mc.data());
  if (mc == Hash{})
    throw BuildError("mint_commitment is zero (malformed)");

  std::vector<TxIn> ins;
  uint64_t sum = 0;
  for (const auto& c : selected) {
    ins.push_back(TxIn{c});
    sum += c.amount;
  }
  const uint64_t target = req.a_lock + fee;
  if (sum < target)
    throw BuildError("selected coins do not cover lock amount + fee");
  const uint64_t change = sum - target;
  // spec: rule:validtx
  const uint64_t sec = sec_fee_at_height(sum, req.height);
  // The lock's only output is floating change and must be at least FLOOR after the security fee.
  if (change < uint64_t(FLOOR_UNITS) + sec)
    throw BuildError("bridge-lock leaves sub-FLOOR floating change after the security fee "
                     "(every output must be >= FLOOR); add inputs or lower a_lock so "
                     "change - sec >= FLOOR");
  if (fee > uint64_t(A_MAX))
    throw BuildError("fee_max exceeds A_max");
  if (req.a_lock > uint64_t(A_MAX))
    throw BuildError("lock amount exceeds A_max");
  if (sum - req.a_lock > uint64_t(A_MAX))
    throw BuildError("floating change can exceed A_max at low fee — reduce inputs");
  if (sum > uint64_t(A_MAX) + req.a_lock + fee)
    throw BuildError("aggregate inputs exceed capacity (A_max + a_lock + fee)");

  Tx tx;
  tx.version = TX_VERSION_V2;
  tx.chain_id = req.chain_id;
  tx.a_lock = req.a_lock;
  tx.mint_selector = req.mint_selector;
  tx.dest = req.dest;
  tx.nonce = req.nonce;
  tx.inputs = std::move(ins);
  tx.fee = fee + sec;
  tx.expiry_height = req.height + EXPIRY_DELTA_BLOCKS;
  tx.outputs.push_back(TxOut{change - sec, req.change_owner, req.change_salt ? *req.change_salt : salts_.next()});

  if (!tx.conserves())
    throw BuildError("internal: value not conserved");
  return tx;
}

}
