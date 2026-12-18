// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Native economic gate for bridge releases, sitting above the vendored release state layer.
//
// specie_core::apply_releases only mutates state (registry debit, nullifier splice, atomicity).
// This gate owns the fee split and the dust floor, which nothing below it would notice.
// The reserve is debited `gross`; the fee is release_fee(height, gross) and is credited to the
// coinbase (rule:coinbase). The released coin is minted from net = gross minus that fee.
//
// The proof is verified in-circuit by the fold aggregate (rule:aggproof), never here: nothing in this
// file can tell a real burn from a fabricated one. Registry state rejects live in apply_releases.
#ifndef SPECIE_CONSENSUS_BRIDGE_RELEASE_GATE_HPP
#define SPECIE_CONSENSUS_BRIDGE_RELEASE_GATE_HPP

#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>
#include <tx/transaction.hpp>
#include <consensus/poseidon2_w24.hpp>
#include <ledger/word_codec.h>

#include <cstdint>

namespace specie::consensus {

// Reasons the release gate rejects; ordinals are stable and map to reject reasons.
enum class ReleaseGateError {
  Ok,
  BelowFee,
  AmountRange,
  AmountLimitExceeded,
};

// Materialised effects of one release: recipient amount, reserve debit and the minted coin.
struct ReleaseEffect {
  uint64_t net{0};
  uint64_t fee{0};
  uint64_t gross{0};
  specie::tx::Word coin{};
};

// Derives the salt for the public opening of a released coin.
inline specie::tx::Word ReleaseSalt(const specie::tx::Word& nf) {
  uint32_t n[12], salt[12];
  specie::ledger::WordFromBytes(nf.data(), n);
  specie_core::bridge_derived_salt_12(n, salt);
  specie::tx::Word out{};
  specie::ledger::WordToBytes(salt, out.data());
  return out;
}

// Derives the released coin commitment from net, destination and nullifier, with no policy checks.
inline specie::tx::Word DeriveReleasedCoin(uint64_t net, const specie::tx::Word& dest, const specie::tx::Word& nf) {
  uint32_t d[12], n[12], c[12];
  specie::ledger::WordFromBytes(dest.data(), d);
  specie::ledger::WordFromBytes(nf.data(), n);
  specie_core::bridge_released_coin_12(net, d, n, c);
  specie::tx::Word out{};
  specie::ledger::WordToBytes(c, out.data());
  return out;
}

// Checks a release against floor, fee, and max gross; writes net and fee into out.
inline ReleaseGateError CheckRelease(const specie::tx::BlockRelease& r, uint64_t height, ReleaseEffect& out) {
  static_assert(MAX_RELEASE_AMOUNT_UNITS <= A_MAX,
                "MAX_RELEASE_AMOUNT must not exceed the in-circuit A_MAX amount bound");
  static_assert(MAX_RELEASE_AMOUNT_UNITS >= MIN_LOCK_AMOUNT_UNITS,
                "MAX_RELEASE_AMOUNT must admit at least one minimum release");
  if (r.gross > static_cast<uint64_t>(specie::tx::A_MAX))
    return ReleaseGateError::AmountRange;
  // Gross must not exceed MAX_RELEASE_AMOUNT.
  if (r.gross > static_cast<uint64_t>(MAX_RELEASE_AMOUNT_UNITS))
    return ReleaseGateError::AmountLimitExceeded;

  const uint64_t fee = specie_release_fee(height, r.gross);
  // Net (gross minus fee) must be at least FLOOR.
  if (r.gross < fee || r.gross - fee < static_cast<uint64_t>(FLOOR_UNITS))
    return ReleaseGateError::BelowFee;

  out.gross = r.gross;
  out.fee = fee;
  out.net = r.gross - fee;
  out.coin = DeriveReleasedCoin(out.net, r.dest, r.nf);
  return ReleaseGateError::Ok;
}

}

#endif
