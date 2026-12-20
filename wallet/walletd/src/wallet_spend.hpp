// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Signing and required backup for new wallet spends.
#ifndef SPECIE_WALLETD_WALLET_SPEND_HPP
#define SPECIE_WALLETD_WALLET_SPEND_HPP

#include "specie/wallet/tx_sign.h"

#include <optional>

namespace specie::walletd {
struct WalletContext;
enum class SpendKind { Payment, BridgeLock, Consolidation, OwnerSweep };

enum class ChangeTarget { Wallet, Supplied };

// A fresh spend whose inputs are frozen and whose required backup has completed.
// Serialize during preparation so a failure remains distinguishable from a node rejection.
class PreparedSpend {
public:
  static PreparedSpend sign(WalletContext& w,
                            const wallet::Tx& tx,
                            SpendKind kind,
                            uint64_t tip,
                            bool allow_recovery_risk,
                            ChangeTarget change = ChangeTarget::Wallet,
                            const std::optional<wallet::PaymentRequest>& request = std::nullopt,
                            const std::optional<wallet::DelegatedLimits>& delegation = std::nullopt);
  static PreparedSpend recovery(WalletContext& w,
                                const wallet::Tx& tx,
                                uint64_t tip,
                                wallet::RecoveryApproval&& approval);
  // Returns false if this wallet has no serializer. Storage and node failures propagate.
  bool broadcast() const;
  const wallet::Hash& txid() const { return signed_tx_.txid; }
  size_t signature_count() const { return signed_tx_.sigs.size(); }
  size_t wire_size() const { return wire_ ? wire_->size() : 0; }

private:
  PreparedSpend(WalletContext& w, wallet::SignedTx tx);
  WalletContext& wallet_;
  wallet::SignedTx signed_tx_;
  std::optional<std::vector<uint8_t>> wire_;
};

// Also checked during payment planning so a preview cannot select only part of a group.
void guard_complete_inputs(const WalletContext& w, const wallet::Tx& tx);

}

#endif
