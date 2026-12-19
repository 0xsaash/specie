// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Account signing state captured during a read-only source review.
#ifndef SPECIE_WALLETD_HANDOFF_STATE_HPP
#define SPECIE_WALLETD_HANDOFF_STATE_HPP

#include "specie/wallet/highwater.h"
#include "specie/wallet/vault.h"
#include <set>

namespace specie::walletd {
struct WalletContext;
class ExclusiveSource;

struct HandoffAccountState {
  wallet::VaultScope scope;
  std::string source, destination;
  bool receiver_verified;
  std::optional<wallet::OwnerRoot> recovery_destination;
  bool recovery_started = false;
  uint32_t active_receive, active_change;
  std::array<std::map<uint32_t, wallet::OwnerRoot>, 2> roots;
  wallet::HighWater floors;
  wallet::SigningJournalSnapshot journal;
  std::set<wallet::Hash> used_coins, pending_spends, paid_invoices;
  std::map<wallet::Hash, std::vector<uint8_t>> cached_wires;
};

void require_handoff_participants(WalletContext& w,
                                  const std::string& destination,
                                  const std::optional<std::string>& request);
// Complete the operation under the same seed-wide lease that verified the snapshot.
void with_handoff_source(WalletContext& w,
                         const std::string& destination,
                         const std::optional<std::string>& request,
                         const std::function<void(HandoffAccountState, const ExclusiveSource&)>& consume);

// The caller holds the daemon wallet lock. Inspect under an exclusive seed lease.
// The returned account state describes this instant and grants no activation authority.
HandoffAccountState inspect_handoff_source(WalletContext& w,
                                           const std::string& destination,
                                           const std::optional<std::string>& request);
std::map<wallet::Hash, std::vector<uint8_t>> collect_handoff_wires(const WalletContext& w,
                                                                   const wallet::SigningJournalSnapshot& journal);
}

#endif
