// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Plan a bridge lock from eligible coins at the synchronized tip.
#include "wallet_bridge_plan.hpp"

#include "node_tx.hpp"
#include "wallet_coins.hpp"
#include "wallet_payment_plan.hpp"
#include "wallet_payments.hpp"
#include "wallet_rpc.hpp"
#include "specie/wallet/fee_model.h"
#include "specie/wallet/kdf_derive.h"
#include "specie/wallet/specie_wallet.h"

#include <rpc/protocol.h>
#include <rpc/request.h>

#include <algorithm>
#include <utility>

namespace specie::walletd {
using namespace specie::wallet;

BridgeLockPlan plan_bridge_lock(WalletContext& w, BridgeLockRequest br, uint64_t tip, bool change_is_own) {
  br.height = tip;
  br.base_fee = required_base_fee(w);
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
    br.nonce = specie::wallet::derive_bridge_nonce(w.km->derive_path_seed(np->first, np->second), uint32_t(tx_leaf));
  }
  if (change_is_own)
    if (auto np0 = w.km->locate_owner(picked[0].owner))
      br.change_salt =
          specie::wallet::derive_recipient_salt(w.km->derive_path_seed(np0->first, np0->second), uint32_t(tx_leaf), 0);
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

  Hash derived_commitment{};
  specie_mint_commitment(tx.chain_id.data(),
                         tx.mint_selector,
                         tx.dest.data(),
                         tx.nonce.data(),
                         derived_commitment.data());

  guard_output_collisions(w, tx);
  return {std::move(tx), derived_commitment, tx_leaf};
}
}
