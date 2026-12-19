// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Compare a recovery quote and collect one decision on the operator's foreground terminal.
#ifndef SPECIE_WALLETD_WALLET_RECOVERY_REVIEW_HPP
#define SPECIE_WALLETD_WALLET_RECOVERY_REVIEW_HPP

#include "specie/wallet/recovery_approval.h"
#include <atomic>
#include <cstdint>
#include <mutex>
#include <string>

class UniValue;
namespace specie::walletd {
struct WalletContext;

UniValue current_recovery_quote(WalletContext& w,
                                const std::string& source,
                                const std::string& destination,
                                const UniValue& expected,
                                wallet::Tx* reviewed = nullptr);

class RecoveryConsole : private wallet::RecoveryOperator {
public:
  RecoveryConsole();
  ~RecoveryConsole();
  RecoveryConsole(const RecoveryConsole&) = delete;
  uint64_t session() const { return session_.load(); }
  void cancel() { ++session_; }
  void require_current(uint64_t session) const;
  // Only terminal input can attest first recovery or acknowledge a blind repeat.
  std::string review(const UniValue& quote, uint64_t session);
  wallet::RecoveryApproval confirm_spend(const wallet::BindOnceSigner* signer,
                                         wallet::RecoveryUse use,
                                         const UniValue& quote,
                                         const wallet::Tx& tx,
                                         const wallet::Hash& digest,
                                         uint64_t tip,
                                         const wallet::RecoveryHash& request,
                                         uint64_t session);
  void confirm_destination(const std::string& network, uint32_t account, const std::string& address, uint64_t session);

private:
  std::string prompt(const std::string& message, const std::string& first, const std::string& second, uint64_t session);
  int fd_;
  std::atomic<uint64_t> session_{0};
  std::mutex prompt_;
};
}

#endif
