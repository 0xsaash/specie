// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Outbound history, paid invoice commitments, and status of bound payments.
#ifndef SPECIE_WALLETD_WALLET_PAYMENTS_HPP
#define SPECIE_WALLETD_WALLET_PAYMENTS_HPP

#include "specie/wallet/tx.h"

#include <cstdint>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace specie::wallet {
struct Binding;
struct AddressRecoveryRecords;
class ChainClient;
}

namespace specie::walletd {
struct WalletContext;

struct OutboundTx {
  std::string txid;
  uint64_t amount = 0;
  std::string kind;
  std::string counterparty;
  int64_t time = 0;
  std::string pay_owner;
  std::string pay_salt;
};

void load_outbound(WalletContext& w);
void record_outbound(WalletContext& w,
                     const std::string& txid,
                     uint64_t amount,
                     const std::string& kind,
                     const std::string& counterparty,
                     const std::string& pay_owner = {},
                     const std::string& pay_salt = {});

void record_paid_outputs(WalletContext& w, const std::vector<specie::wallet::TxOut>& outs);

void recover_paid_from_bindings(WalletContext& w);
void guard_duplicate_invoice(const WalletContext& w, const wallet::Hash& commitment);
void guard_output_collisions(const WalletContext& w, const wallet::Tx& tx);

struct PaymentStatus {
  std::string status;
  uint64_t height = 0;
  uint64_t depth = 0;
  uint64_t expiry_height = 0;
  uint64_t release_height = 0;
  int in_mempool = -1;
  bool resendable = false;
};
std::optional<std::set<std::string>> mempool_ids(wallet::ChainClient& chain);
struct RecordedRecoveryPayment {
  uint32_t leaf;
  wallet::Hash txid;
  std::set<wallet::OwnerRoot> destinations;
  PaymentStatus observation;
};
std::vector<RecordedRecoveryPayment> recorded_recovery_payments(const WalletContext& w,
                                                                const wallet::AddressRecoveryRecords& records,
                                                                const std::vector<wallet::WTx>& mempool,
                                                                uint64_t tip);
PaymentStatus observe_payment(const WalletContext& w, const wallet::Binding& binding);
std::map<std::string, PaymentStatus> outbound_payment_statuses(
    WalletContext& w,
    uint64_t tip,
    const std::optional<std::set<std::string>>& mempool_txids);
}

#endif
