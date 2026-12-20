// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// HTTP JSON-RPC server lifecycle for the wallet daemon.
// Starts and stops the HTTP server and cookie-authenticated RPC layer from the vendored node
// framework, registers the wallet methods (see wallet_rpc), and routes the WalletContext to
// every request. The wallet daemon is its own process, so it owns the framework globals
// (the RPC table and the HTTP server) and does not collide with the node.

#ifndef SPECIE_WALLETD_WALLET_SERVER_HPP
#define SPECIE_WALLETD_WALLET_SERVER_HPP

#include "specie/wallet/binding.h"
#include <string>
#include <string_view>

namespace specie::walletd {

struct WalletContext;

inline constexpr std::string_view delegated_user = "wallet-delegate";
std::optional<wallet::DelegatedLimits> parse_delegated_limits(std::string_view value);

struct WalletServerOptions {
  std::string datadir;
  std::string chaintype{"regtest"};
  std::string bind{"127.0.0.1"};
  int port{0};
  int rpc_threads{0};
  bool observer_cookie{false};
  std::optional<wallet::DelegatedLimits> delegated_limits;
};

// Starts the RPC server bound to ctx; returns false on failure.
bool StartWalletRpcServer(WalletContext& ctx, const WalletServerOptions& opts);
// Stops the RPC server and removes the credentials issued for this run.
void StopWalletRpcServer();

}

#endif
