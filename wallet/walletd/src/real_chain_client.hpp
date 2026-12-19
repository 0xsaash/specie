// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// RealChainClient: the live ChainClient that talks to the node over JSON-RPC.
//
// Reads the node's datadir cookie, authenticates with HTTP Basic and posts JSON-RPC via libevent.
// Covers block count and hash, coin lookup, waiting for new blocks, block-body scanning (getblock
// raw placement and verbosity 1 metadata), broadcast, and regtest mining to an owner.
// get_block_count returns the block count (height + 1), per the ChainClient contract.
// Also declares the pure parse-and-decide helpers so adversarial node responses can be tested
// without a live node.

#ifndef SPECIE_WALLETD_REAL_CHAIN_CLIENT_HPP
#define SPECIE_WALLETD_REAL_CHAIN_CLIENT_HPP

#include <cstdint>
#include <functional>
#include <optional>
#include <string>

#include "specie/wallet/chain_client.h"

class UniValue;

namespace specie::walletd {

class RealChainClient : public specie::wallet::ChainClient {
public:
  // Connects to host:port; the cookie is re-read per call, min_peers is the signing sync floor.
  RealChainClient(std::string host, int port, std::string cookie_path, int min_peers = 3);

  uint64_t get_block_count() override;
  specie::wallet::Hash get_best_block_hash() override;
  uint64_t get_base_fee() override;
  bool node_network_synced() override;
  specie::wallet::NodeStatus node_status() override;
  specie::wallet::Hash get_block_hash(uint64_t height) override;
  uint64_t node_prune_height() override;
  specie::wallet::WBlock get_block(uint64_t height) override;
  specie::wallet::CoinStatus get_coin(const specie::wallet::Hash& commitment) override;
  uint64_t wait_for_new_block(int timeout_ms) override;
  specie::wallet::Hash broadcast(const std::vector<uint8_t>& raw_tx) override;
  specie::wallet::MineResult mine_to_owner(const std::string& owner_word_hex, int nblocks) override;
  std::vector<specie::wallet::WTx> get_mempool() override;

  std::string endpoint() const { return host_ + ":" + std::to_string(port_); }

private:
  UniValue rpc_call(const std::string& method, const std::string& params_json, int timeout_s = -1);
  std::string host_;
  int port_;
  std::string cookie_path_;
  int min_peers_;
};

// Makes further node calls throw and breaks an in-flight call within about 200 ms.
void request_node_io_abort();
// Clears the cooperative abort flag; has no effect on a requested shutdown.
void clear_node_io_abort();
// True if an abort or a shutdown of node I/O has been requested.
bool node_io_abort_requested();
// Begin a new RPC server lifetime after the previous instance has joined its workers.
void start_node_io_session();
// Abort node I/O for the remainder of this RPC server lifetime.
void request_node_io_shutdown();
// Sets the wall-clock limit of one node call in seconds, clamped to at least 1.
void set_node_call_timeout_s(int seconds);
// Upper bound on the size of one node response body.
inline constexpr size_t NODE_RESPONSE_MAX_BYTES = size_t(128) << 20;
// Block count for a tip height; nullopt for a negative or overflowing height.
std::optional<uint64_t> block_count_from_height(int64_t height);

// RAII abort of node I/O for handlers that must not queue behind a wedged node.
struct NodeIoAbortScope {
  NodeIoAbortScope() { request_node_io_abort(); }
  ~NodeIoAbortScope() {
    if (armed_)
      clear_node_io_abort();
  }
  void disarm() {
    clear_node_io_abort();
    armed_ = false;
  }
  NodeIoAbortScope(const NodeIoAbortScope&) = delete;
  NodeIoAbortScope& operator=(const NodeIoAbortScope&) = delete;

private:
  bool armed_ = true;
};

// Decides signing readiness from node info; false on any missing or mistyped field.
bool node_network_synced_from_info(const UniValue& info, const UniValue& conns, int min_peers);
// Parses node status; known is false unless every field is present and well-typed.
specie::wallet::NodeStatus node_status_from_info(const UniValue& info, const UniValue& conns);

// Parses an untrusted verbose tx into a WTx; false to skip, throws on a malformed tx.
bool parse_tx_obj(const UniValue& t, specie::wallet::WTx& wt);

// Read every transaction named in the mempool response, or throw without returning a partial view.
std::vector<specie::wallet::WTx> read_mempool(const UniValue& ids,
                                              const std::function<UniValue(const std::string&)>& lookup);

// Wire version byte of a BRIDGE_LOCK tx, mirroring the node consensus constant.
inline constexpr uint8_t WALLET_TX_VERSION_BRIDGE_LOCK = 2;

// True only for a v2 BRIDGE_LOCK, whose lock amount makes the fee-rate check misfire.
bool broadcast_disables_fee_check(const std::vector<uint8_t>& raw_tx);

// Returns the tip header's base fee or throws for a missing or invalid field.
uint64_t base_fee_from_header(const UniValue& hdr);

// Throws unless the served block has exactly the requested hash and height.
void verify_block_identity(const UniValue& b, const std::string& requested_hash_hex, uint64_t requested_height);

}

#endif
