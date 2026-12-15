// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Validation gate for BRIDGE_REGISTER (op-5) transactions: decides whether a registration may exist.
//
// A registration is the root of trust for every later release from that chain. It names its verifier
// by profile and commitment: `envelope_version` selects one genesis-frozen verifier profile, and
// `release_vk_commit` binds the chain's actual verifier (folded into chain_id). A release is checked
// against that commitment (rule:bridgein.1), so envelope conformance (rule:bridgeregister.2) is only
// the envelope_version membership test.
//
// Precedence is consensus: envelope, then duplicate, then fee (rule:bridgeregister .2/.3/.4).
// The gate is pure: it decides validity and touches no state; the caller applies the result.
#ifndef SPECIE_CONSENSUS_BRIDGE_REGISTER_GATE_HPP
#define SPECIE_CONSENSUS_BRIDGE_REGISTER_GATE_HPP

#include <consensus/consensus_constants.h>
#include <tx/transaction.hpp>

#include <cstdint>

namespace specie::consensus {

// Outcome of the registration gate; the first failing check in precedence order.
enum class RegistrationError {
  Ok,
  EnvelopeViolation,
  Duplicate,
  FeeInsufficient,
};

// True if the envelope version names a genesis-frozen verifier profile.
inline bool IsSupportedEnvelopeVersion(uint32_t v) {
  return v == 1u;
}

// spec: rule:bridgein, rule:bridgeregister
// View-independent envelope check, shared with mempool admission so the two cannot drift.
inline RegistrationError CheckRegistrationEnvelope(const specie::tx::SpecieTransaction::RegParams& p) {
  if (!IsSupportedEnvelopeVersion(p.envelope_version))
    return RegistrationError::EnvelopeViolation;
  return RegistrationError::Ok;
}

// Full registration gate: envelope, then duplicate, then fee, with no state access.
inline RegistrationError CheckRegistration(const specie::tx::SpecieTransaction::RegParams& p,
                                           uint64_t fee_burned,
                                           bool already_registered) {
  // An unsupported envelope is invalid even if the chain_id collides or the fee is short.
  const RegistrationError env = CheckRegistrationEnvelope(p);
  if (env != RegistrationError::Ok)
    return env;

  if (already_registered)
    return RegistrationError::Duplicate;

  if (fee_burned < static_cast<uint64_t>(REGISTRATION_FEE_UNITS))
    return RegistrationError::FeeInsufficient;

  return RegistrationError::Ok;
}

}

#endif
