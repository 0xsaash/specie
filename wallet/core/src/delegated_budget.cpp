// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Account for each delegated payment once in its original reservation window.
#include "binding_record.hpp"
#include <stdexcept>

namespace specie::wallet {
DelegatedCharge check_delegated_budget(const std::map<Path, Binding>& records,
                                       const DelegatedLimits& limits,
                                       uint64_t units,
                                       uint64_t now) {
  if (!limits.valid() || units == 0 || !now)
    throw std::invalid_argument("DELEGATION_UNAVAILABLE: a configured limit and a valid clock are required");
  if (units > limits.per_payment)
    throw DelegatedPaymentError("DELEGATED_PAYMENT_LIMIT: the payment and maximum fee exceed the per-payment cap");

  uint64_t remaining = limits.per_window - units;
  std::map<std::array<uint8_t, 32>, const Binding*> charged;
  for (const auto& [path, record] : records) {
    if (!record.request || !record.request->charge)
      continue;
    const auto& charge = *record.request->charge;
    if (charge.reserved_at > now)
      throw DelegatedPaymentError("DELEGATED_CLOCK_REGRESSED: the clock is behind a recorded reservation");
    if (now - charge.reserved_at >= limits.window_seconds)
      continue;
    const auto [it, first] = charged.emplace(record.request->id, &record);
    if (!first) {
      if (record.dig != it->second->dig || record.request != it->second->request)
        throw DelegatedPaymentError("DELEGATED_HISTORY_CONFLICT: inconsistent charge for a payment ID");
      continue;
    }
    if (charge.units > remaining)
      throw DelegatedPaymentError("DELEGATED_WINDOW_LIMIT: the rolling spending cap would be exceeded");
    remaining -= charge.units;
  }
  return {units, now};
}
}
