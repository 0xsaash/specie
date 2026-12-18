// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Signs a built transaction through a bind-once signer.
// Each input's address is bound to the transaction digest before any signature is released, so a
// one-time key is never used for two different messages. Inputs sharing an address share one leaf
// and re-sign the same digest; reserve leaves are only usable by an address sweep.

#include <map>
#include <utility>

#include "specie/wallet/address.h"
#include "specie/wallet/tx_sign.h"

#include <stdexcept>

namespace specie::wallet {

SignedTx sign_tx(const Tx& tx, KeyManager& km, const TxDigester& digest, BindOnceSigner* signer, bool allow_reserve) {
  for (const auto& out : tx.outputs)
    if (!canonical_word(out.owner) || !canonical_word(out.salt))
      throw std::invalid_argument("sign_tx: noncanonical output owner or salt");
  Msg dig = digest(tx);

  SignedTx st;
  st.tx = tx;
  st.txid = dig;
  st.sigs.reserve(tx.inputs.size());

  if (signer) {
    ReplayBlob rb;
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
    for (const auto& in : tx.inputs)
      rb.inputs.push_back(in.coin.commitment);
    rb.outputs = tx.outputs;

    const bool static_mode = signer->static_addressing();
    std::map<std::pair<uint32_t, uint32_t>, uint64_t> leaf_of_addr;
    std::vector<Path> paths;
    paths.reserve(tx.inputs.size());
    for (const auto& in : tx.inputs) {
      auto loc = km.locate_owner(in.coin.owner);
      if (!loc)
        throw std::runtime_error("sign_tx: unknown owner root");
      Path path;
      path.change = loc->first;
      path.index = loc->second;
      if (static_mode) {
        const auto key = std::make_pair(path.change, path.index);
        auto lit = leaf_of_addr.find(key);
        if (lit == leaf_of_addr.end()) {
          const uint64_t nl = signer->next_leaf_for(path.change, path.index);
          if (!allow_reserve && leaf_in_reserve(nl))
            throw AddressSweepOnly();
          lit = leaf_of_addr.emplace(key, nl).first;
        }
        path.leaf = uint32_t(lit->second);
      } else {
        path.leaf = 0;
      }
      paths.push_back(path);
    }
    bool any_new = false;
    for (const auto& path : paths)
      if (!signer->is_bound(path)) {
        any_new = true;
        break;
      }
    // Freshness is decided once, before any durable binding, so a block arriving mid-signing
    // cannot leave a multi-input transaction partially bound.
    if (any_new && !signer->freshness_ok())
      throw StaleFreshness();
    for (const auto& path : paths)
      st.sigs.push_back(signer->bind_and_sign(path, dig, rb, true));
  } else {
    throw std::runtime_error("sign_tx requires a BindOnceSigner; the raw leaf-0 path is "
                             "sign_tx_rawleaf (test/fixture-only)");
  }
  return st;
}

}
