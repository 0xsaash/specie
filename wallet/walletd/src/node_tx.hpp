// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// node_tx: serializer and digest bridge between the wallet and the node.
// Maps the wallet's Tx onto the node's consensus transaction (specie::tx::SpecieTransaction) and uses
// the node's own canonical Serialize and Txid; the wallet never reimplements either.
// dig(tx) is specie::tx::Txid, the consensus commitment-fold checked by the node's VerifyTxSignatures,
// and the wire bytes are specie::tx::Serialize, used for broadcast.
// It lives in wallet/walletd because it links the node tx code.

#ifndef SPECIE_WALLETD_NODE_TX_HPP
#define SPECIE_WALLETD_NODE_TX_HPP

#include <cstdint>
#include <optional>
#include <vector>

#include "specie/wallet/address.h"
#include "specie/wallet/tx.h"
#include "specie/wallet/tx_sign.h"

namespace specie::walletd {

// The (network_id, fork_id) pair that every transaction digest is bound to.
struct SigningDomain {
  uint32_t network_id = 0;
  uint32_t fork_id = 0;
};
// Returns the designated network id: mainnet 1, testnet 2, regtest 3.
uint32_t signing_network_id(specie::wallet::Network net);
// Returns the chain name the node reports for that network: main, test or regtest.
const char* node_chain_name(specie::wallet::Network net);
// Finds a height for checking a payment in its recorded signing domain, including after a fork.
std::optional<uint64_t> height_where_fork_applies(uint32_t network_id, uint32_t fork_id);
// Returns the pair for a tx built at tip, using the fork in force at height tip+1.
SigningDomain prospective_signing_domain(specie::wallet::Network net, uint64_t tip);
void stamp_signing_domain(specie::wallet::Tx& tx, specie::wallet::Network net, uint64_t tip);

// Computes the node's consensus digest of tx under the pair it carries; throws if unstamped.
specie::wallet::Hash node_digest(const specie::wallet::Tx& tx);

struct ReplayWireCheck {
  specie::wallet::Hash txid;
  uint64_t expiry_height;
  bool signatures_valid;
};
// Checks a pending wire under the signing domain of its prospective inclusion block.
std::optional<ReplayWireCheck> check_replay_wire(const std::vector<uint8_t>& wire,
                                                 specie::wallet::Network net,
                                                 uint64_t inclusion_height);

// Returns the canonical wire bytes of a signed tx, as accepted by sendrawtransaction.
std::vector<uint8_t> node_serialize(const specie::wallet::SignedTx& st);

}

#endif
