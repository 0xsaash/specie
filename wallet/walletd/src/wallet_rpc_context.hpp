// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet RPC serialization and shared access checks.
#ifndef SPECIE_WALLETD_WALLET_RPC_CONTEXT_HPP
#define SPECIE_WALLETD_WALLET_RPC_CONTEXT_HPP

#include <any>
#include <chrono>
#include <cstddef>
#include <functional>
#include <mutex>
#include <string>

class JSONRPCRequest;

namespace specie::walletd {
struct WalletContext;

// Holds the daemon wallet lock for the lifetime of an RPC invocation.
class RpcTrace {
public:
  explicit RpcTrace(const JSONRPCRequest& req);
  ~RpcTrace();
  // Release the wallet during human input. The caller must recheck the session and quote afterwards.
  void wait_without_wallet_lock(const std::function<void()>& wait);

private:
  std::unique_lock<std::mutex> lk_;
  std::string method;
  std::chrono::steady_clock::time_point t0;
};

WalletContext& EnsureWalletContext(const std::any& context);
void require_unlocked(WalletContext& w);
void require_keys(WalletContext& w);
bool armed_recovery_risk(const JSONRPCRequest& req, size_t idx);
}

#endif
