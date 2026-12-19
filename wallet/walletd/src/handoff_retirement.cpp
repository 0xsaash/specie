// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Authenticate a pinned retirement before producing the receiver's activation record.
#include "handoff_retirement.hpp"
#include "handoff_request.hpp"
#include "wallet_rpc.hpp"
#include "specie/wallet/abi.h"
#include "specie/wallet/wallet_mac.h"
#include <streams.h>

namespace specie::walletd {
using namespace specie::wallet;
namespace {
std::vector<uint8_t> authority_body(const VaultScope& scope,
                                    const std::string& source,
                                    const std::string& destination,
                                    const std::string& id) {
  constexpr std::array<uint8_t, 8> domain{'S', 'P', 'C', 'H', 'N', 'D', 'A', 'U'};
  std::vector<uint8_t> body;
  VectorWriter(body, 0, domain, scope.fingerprint, uint8_t(scope.network), scope.account, source, destination, id);
  return body;
}
}

bool verify_handoff_authority(const std::vector<uint8_t>& authority,
                              const VaultScope& scope,
                              const std::string& source,
                              const std::string& destination,
                              const std::string& id,
                              const std::function<Seed(const Path&)>& seed_for) {
  if (!valid_destination_id(source) || !valid_destination_id(destination) || source == destination || id.size() != 64 ||
      id.find_first_not_of("0123456789abcdef") != std::string::npos)
    return false;
  auto expected = authority_body(scope, source, destination, id);
  if (authority.size() != expected.size() + WALLET_MAC_LEN)
    return false;
  auto record = authority;
  return wallet_mac_verify_strip(record, seed_for) && record == expected;
}

RetiredHandoff redeliver_retired_handoff(const WalletContext& w,
                                         const Bip39Seed& seed,
                                         const std::string& destination,
                                         const std::string& id) {
  const auto source =
      retired_handoff_source(w.signing_installation(), w.keys_dir, seed, w.net, w.account, destination, id);
  const VaultScope scope{seed_fingerprint(seed), w.net, w.account};
  const auto seed_for = [&](const Path& path) {
    SecretSeed derived;
    if (specie_derive_seed(seed.data(), w.account, path.change, path.index, derived.data()) != 1)
      throw std::runtime_error("cannot derive handoff account key");
    return derived.array();
  };
  auto transfer = read_pinned_handoff(w.keys_dir, id);
  (void)open_staged_handoff(transfer.bytes, scope, source, destination, seed_for);
  auto authority = authority_body(scope, source, destination, id);
  wallet_mac_append(authority, seed_for);
  return {source, destination, std::move(transfer), std::move(authority)};
}

RetiredHandoff retire_handoff(WalletContext& w,
                              const Bip39Seed& seed,
                              const std::string& destination,
                              const std::string& request,
                              const std::string& id) {
  bool committing = false;
  try {
    with_handoff_source(w, destination, request, [&](HandoffAccountState state, const ExclusiveSource& lease) {
      if (state.scope.fingerprint != seed_fingerprint(seed))
        throw std::runtime_error("HANDOFF_SOURCE_REQUIRED: the seed does not match the open wallet");
      require_current_stage(w, state, id);
      // A reported storage failure can occur on either side of rename. Close the signer
      // before releasing the daemon lock and let the authenticated record decide on restart.
      committing = true;
      lease.retire(w.keys_dir, seed, w.net, destination, id);
    });
  } catch (...) {
    if (committing)
      wallet_lock(w);
    throw;
  }
  wallet_lock(w);
  return redeliver_retired_handoff(w, seed, destination, id);
}
}
