// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Signs a built transaction through a bind-once signer.
// Each input's address is bound to the transaction digest before any signature is released, so a
// one-time key is never used for two different messages. Inputs sharing an address share one leaf
// and re-sign the same digest; reserve leaves are only usable by an address sweep.

#include <utility>

#include "specie/wallet/address.h"
#include "specie/wallet/tx_sign.h"

#include <stdexcept>

namespace specie::wallet {

SignedTx sign_tx(const Tx& tx,
                 KeyManager& km,
                 const TxDigester& digest,
                 BindOnceSigner* signer,
                 bool allow_reserve,
                 const SigningReservation& reservation) {
  for (const auto& out : tx.outputs)
    if (!canonical_word(out.owner) || !canonical_word(out.salt))
      throw std::invalid_argument("sign_tx: noncanonical output owner or salt");
  Binding binding;
  for (const auto& in : tx.inputs)
    binding.input_slots.push_back(in.coin.placement_slot());
  Msg dig = digest(tx);

  SignedTx st;
  st.tx = tx;
  st.txid = dig;

  if (!signer)
    throw std::runtime_error("sign_tx requires a BindOnceSigner");
  binding.dig = dig;
  binding.request = reservation.request;
  auto& rb = binding.replay;
  rb.version = uint8_t(tx.version);
  rb.network_id = tx.network_id;
  rb.fork_id = tx.fork_id;
  rb.fee_max = tx.fee;
  rb.expiry_height = tx.expiry_height;
  rb.chain_id = tx.chain_id;
  rb.a_lock = tx.a_lock;
  rb.mint_selector = tx.mint_selector;
  rb.dest = tx.dest;
  rb.nonce = tx.nonce;
  rb.outputs = tx.outputs;

  std::vector<std::pair<uint32_t, uint32_t>> addresses;
  for (const auto& in : tx.inputs) {
    auto loc = km.locate_owner(in.coin.owner);
    if (!loc)
      throw std::runtime_error("sign_tx: unknown owner root");
    addresses.push_back(*loc);
    rb.inputs.push_back(in.coin.commitment);
  }
  std::optional<uint32_t> sweep_change_index;
  if (allow_reserve) {
    const auto target = tx.outputs.empty() ? std::nullopt : km.locate_owner(tx.outputs.front().owner);
    if (!target || target->first != 1)
      throw AddressSweepOnly();
    sweep_change_index = target->second;
  }
  if (reservation.delegation) {
    if (allow_reserve || tx.version != 1 || tx.a_lock || tx.outputs.size() != 2)
      throw std::invalid_argument("DELEGATED_PAYMENT_REQUIRED: delegation only authorizes ordinary payments");
    const auto change = km.locate_owner(tx.outputs.back().owner);
    if ((!change || change->first != 1) && km.peek_change().owner != tx.outputs.back().owner)
      throw std::invalid_argument("DELEGATED_CHANGE_INVALID: change must belong to this wallet");
  }
  st.sigs = signer->bind_inputs(addresses, binding, sweep_change_index, reservation);
  return st;
}

}
