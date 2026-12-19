// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Seam between wallet transactions and the node's consensus transaction type.
// Converts a wallet Tx to the node SpecieTransaction (wallet and node Words are both 48-byte
// width-24 Words, so fields copy directly), computes the signing digest, and serializes signed txs.
// The digest is bound to the (network_id, fork_id) pair the Tx carries, stamped at build time or
// restored from its stored binding on re-emission.

#include "node_tx.hpp"

#include "specie/wallet/address.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/fee_model.h"

#include <consensus/ledger.hpp>
#include <tx/transaction.hpp>
#include <consensus/signing_domain.hpp>

#include <algorithm>
#include <cstring>
#include <optional>
#include <stdexcept>
#include <string>

namespace specie::walletd {

namespace {

static_assert(specie::wallet::FEE_BASE_VBYTES == specie_core::WIRE_FIXED);
static_assert(specie::wallet::FEE_INPUT_VBYTES == specie_core::WIRE_PER_INPUT);
static_assert(specie::wallet::FEE_OUTPUT_VBYTES == specie_core::WIRE_PER_OUTPUT);
static_assert(specie::wallet::FEE_V2_EXTRA_VBYTES == specie_core::WIRE_V2_EXTRA);
static_assert(specie::wallet::FEE_V3_EXTRA_VBYTES == specie_core::WIRE_V3_EXTRA);
static_assert(specie::wallet::VSIZE_REF == specie_core::VSIZE_REF);

static specie::tx::Word W48(const std::array<uint8_t, 48>& w) {
  specie::tx::Word out{};
  std::memcpy(out.data(), w.data(), 48);
  return out;
}
static specie::tx::Word CanonicalW48(const std::array<uint8_t, 48>& w, const char* what) {
  if (!specie::wallet::canonical_word(w))
    throw std::runtime_error(std::string("to_node_tx: non-canonical ") + what + " word (limb >= field prime)");
  return W48(w);
}
specie::tx::SpecieTransaction to_node_tx(const specie::wallet::Tx& tx, const std::vector<std::vector<uint8_t>>* sigs) {
  // Zero is the coinbase sentinel, expired at every height; the wallet never builds coinbase,
  // so a zero here is a build-path bug caught at this single chokepoint.
  if (tx.expiry_height == 0)
    throw std::runtime_error("to_node_tx: expiry_height unset (every wallet build path must set tip + "
                             "EXPIRY_DELTA_BLOCKS; 0 is the coinbase sentinel)");
  if (sigs && sigs->size() != tx.inputs.size())
    throw std::runtime_error("to_node_tx: signature count (" + std::to_string(sigs->size()) + ") != input count (" +
                             std::to_string(tx.inputs.size()) + ")");
  specie::tx::SpecieTransaction nt;
  nt.version = tx.version;
  nt.fee_max = tx.fee;
  nt.expiry_height = tx.expiry_height;
  if (tx.version == specie::wallet::TX_VERSION_V2) {
    if (tx.mint_selector >= specie::wallet::WORD_FIELD_PRIME)
      throw std::runtime_error("to_node_tx: non-canonical mint_selector (>= field prime)");
    nt.chain_id = CanonicalW48(tx.chain_id, "chain_id");
    nt.a_lock = tx.a_lock;
    nt.mint_selector = tx.mint_selector;
    nt.dest = CanonicalW48(tx.dest, "dest");
    nt.nonce = CanonicalW48(tx.nonce, "nonce");
  } else {
    nt.chain_id = W48(tx.chain_id);
    nt.a_lock = tx.a_lock;
    nt.mint_selector = tx.mint_selector;
    nt.dest = W48(tx.dest);
    nt.nonce = W48(tx.nonce);
  }
  nt.inputs.reserve(tx.inputs.size());
  for (size_t i = 0; i < tx.inputs.size(); ++i) {
    specie::tx::TxInput in;
    in.amount = tx.inputs[i].coin.amount;
    in.index = tx.inputs[i].coin.slot.value_or(0);
    in.owner = CanonicalW48(tx.inputs[i].coin.owner, "input owner");
    in.salt = CanonicalW48(tx.inputs[i].coin.salt, "input salt");
    if (sigs && i < sigs->size())
      in.sig = (*sigs)[i];
    nt.inputs.push_back(std::move(in));
  }
  for (const auto& o : tx.outputs) {
    specie::tx::TxOutput out;
    out.amount = o.amount;
    out.owner = CanonicalW48(o.owner, "output owner");
    out.salt = CanonicalW48(o.salt, "output salt");
    nt.outputs.push_back(out);
  }
  return nt;
}

static std::optional<uint64_t> height_where_fork_applies(uint32_t network_id, uint32_t fork_id) {
  size_t n = 0;
  const specie_core::ForkEntry* s = specie_core::fork_schedule_of(network_id, &n);
  for (size_t i = 0; i < n; ++i)
    if (s[i].fork_id == fork_id)
      return s[i].height;
  return std::nullopt;
}
static bool designated_network(uint32_t id) {
  return id == specie_core::NET_MAINNET || id == specie_core::NET_TESTNET || id == specie_core::NET_REGTEST;
}

}

// Maps a wallet network to the consensus network id used in the signing domain.
uint32_t signing_network_id(specie::wallet::Network net) {
  switch (net) {
  case specie::wallet::Network::Mainnet:
    return specie_core::NET_MAINNET;
  case specie::wallet::Network::Testnet:
    return specie_core::NET_TESTNET;
  default:
    return specie_core::NET_REGTEST;
  }
}

// Returns the chain string the node reports in getblockchaininfo for the network.
const char* node_chain_name(specie::wallet::Network net) {
  switch (net) {
  case specie::wallet::Network::Mainnet:
    return "main";
  case specie::wallet::Network::Testnet:
    return "test";
  default:
    return "regtest";
  }
}

// Returns the signing domain in force at height tip+1, the prospective inclusion height.
SigningDomain prospective_signing_domain(specie::wallet::Network net, uint64_t tip) {
  SigningDomain d;
  d.network_id = signing_network_id(net);
  d.fork_id = specie_core::fork_id_at(d.network_id, tip + 1);
  return d;
}

// Stamps the prospective network id and fork id onto the transaction.
void stamp_signing_domain(specie::wallet::Tx& tx, specie::wallet::Network net, uint64_t tip) {
  const SigningDomain d = prospective_signing_domain(net, tip);
  tx.network_id = d.network_id;
  tx.fork_id = d.fork_id;
}

// Computes the node's signing digest for a stamped Tx; throws if the domain is unknown.
specie::wallet::Hash node_digest(const specie::wallet::Tx& tx) {
  auto nt = to_node_tx(tx, nullptr);
  // Refuse an unstamped tx: network 0 is no designated network, and signing it would burn a
  // one-time leaf on a signature the node must reject.
  if (!designated_network(tx.network_id))
    throw std::runtime_error("node_digest: tx carries no designated signing-domain network_id (" +
                             std::to_string(tx.network_id) +
                             ") — unstamped build path, or a binding from an "
                             "unknown network; refusing to digest");
  const std::optional<uint64_t> h = height_where_fork_applies(tx.network_id, tx.fork_id);
  if (!h)
    throw std::runtime_error("node_digest: stored fork_id " + std::to_string(tx.fork_id) +
                             " is not in this build's "
                             "schedule for network " +
                             std::to_string(tx.network_id) + " — refusing to digest");
  specie::tx::Word d{};
  if (!specie::tx::Txid(nt, tx.network_id, *h, d))
    throw std::runtime_error("node_digest: specie::tx::Txid failed");
  specie::wallet::Hash h48{};
  std::copy(d.begin(), d.end(), h48.begin());
  return h48;
}

std::optional<ReplayWireCheck> check_replay_wire(const std::vector<uint8_t>& wire,
                                                 specie::wallet::Network net,
                                                 uint64_t inclusion_height) {
  specie::tx::SpecieTransaction tx;
  specie::tx::Word id{};
  if (!specie::tx::Deserialize(wire, tx) || !specie::tx::Txid(tx, signing_network_id(net), inclusion_height, id))
    return std::nullopt;
  return ReplayWireCheck{id,
                         tx.expiry_height,
                         !tx.inputs.empty() &&
                             specie::tx::VerifyTxSignatures(tx, signing_network_id(net), inclusion_height)};
}

// Serializes a signed transaction to the node wire format.
std::vector<uint8_t> node_serialize(const specie::wallet::SignedTx& st) {
  auto nt = to_node_tx(st.tx, &st.sigs);
  return specie::tx::Serialize(nt);
}

}
