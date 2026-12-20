// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Save one reviewed, destination-bound snapshot and redeliver the saved ciphertext after a retry.
#include "handoff_stage.hpp"
#include "handoff_request.hpp"
#include "wallet_rpc.hpp"
#include "wallet_state_files.hpp"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/wallet_mac.h"
#include <crypto/hex_base.h>
#include <streams.h>

namespace specie::walletd {
using namespace specie::wallet;
namespace {
using Bytes = std::vector<uint8_t>;
constexpr std::array<uint8_t, 8> MAGIC{'S', 'P', 'C', 'H', 'N', 'D', 'S', 'T'};

constexpr std::array<uint8_t, 8> RECOVERY_MAGIC{'S', 'P', 'C', 'H', 'N', 'D', 'R', 'S'};

Bytes scope_header(const VaultScope& scope, const std::string& source, const std::string& destination, bool recovery) {
  if (!valid_destination_id(source) || !valid_destination_id(destination) || source == destination)
    throw std::invalid_argument("invalid handoff participants");
  Bytes header;
  VectorWriter(header,
               0,
               recovery ? RECOVERY_MAGIC : MAGIC,
               scope.fingerprint,
               uint8_t(scope.network),
               scope.account,
               source,
               destination);
  return header;
}

std::optional<Bytes> open_body(const Bytes& file, const Bytes& header, const MarkerSeedFor& seed_for) {
  if (file.size() < MAGIC.size() || !std::equal(header.begin(), header.begin() + MAGIC.size(), file.begin()))
    return std::nullopt;
  return wallet_open(Bytes(file.begin() + MAGIC.size(), file.end()), seed_for, header);
}

void encode_snapshot(Bytes& body, const HandoffAccountState& s) {
  VectorWriter out(body, 0);
  if (s.recovery_destination)
    out << *s.recovery_destination << uint8_t(s.recovery_started);
  out << s.active_receive << s.active_change << s.roots[0] << s.roots[1] << s.floors.birthday
      << s.floors.last_scanned_height << s.floors.last_scanned_hash << s.floors.hw << s.used_coins << s.pending_spends
      << s.paid_invoices << s.cached_wires;
  s.journal.append_to(body);
}

Bytes read_stage(const std::filesystem::path& path) {
  const auto type = std::filesystem::symlink_status(path).type();
  if (type == std::filesystem::file_type::not_found)
    return {};
  Bytes file;
  if (type != std::filesystem::file_type::regular || read_file_status(path.string(), file) != ReadStatus::Ok)
    throw std::runtime_error("HANDOFF_STAGE_UNREADABLE: cannot read the saved transfer");
  return file;
}
}

HandoffAccountState open_staged_handoff(const Bytes& file,
                                        const VaultScope& scope,
                                        const std::string& source,
                                        const std::string& destination,
                                        const MarkerSeedFor& seed_for) {
  const bool recovery =
      file.size() >= RECOVERY_MAGIC.size() && std::equal(RECOVERY_MAGIC.begin(), RECOVERY_MAGIC.end(), file.begin());
  auto body = open_body(file, scope_header(scope, source, destination, recovery), seed_for);
  if (!body)
    throw std::runtime_error("HANDOFF_STAGE_MISMATCH: the saved transfer does not match the requested handoff");
  ScopeWipe wipe(*body);
  HandoffAccountState s{};
  s.scope = scope;
  s.source = source;
  s.destination = destination;
  s.receiver_verified = true;
  SpanReader in{std::span<const uint8_t>(*body)};
  if (recovery) {
    uint8_t started{};
    in >> s.recovery_destination.emplace() >> started;
    if (!canonical_word(*s.recovery_destination) || started > 1)
      throw std::runtime_error("HANDOFF_STAGE_MISMATCH: invalid recovery role");
    s.recovery_started = started != 0;
  }
  in >> s.active_receive >> s.active_change >> s.roots[0] >> s.roots[1] >> s.floors.birthday >>
      s.floors.last_scanned_height >> s.floors.last_scanned_hash >> s.floors.hw >> s.used_coins >> s.pending_spends >>
      s.paid_invoices >> s.cached_wires;
  s.journal = decode_signing_journal(std::span<const uint8_t>(*body).last(in.size()));
  return s;
}

StagedHandoff read_pinned_handoff(const std::filesystem::path& keys, const std::string& id) {
  if (keys.empty())
    throw std::runtime_error("HANDOFF_SOURCE_INCOMPLETE: a wallet directory is required");
  const auto path = handoff_stage_path(keys);
  auto saved = read_stage(path);
  if (saved.empty() || HexStr(sha256(saved)) != id)
    throw std::runtime_error("HANDOFF_STAGE_MISMATCH: no saved transfer matches this ID");
  sync_directory(path.parent_path().string());
  return {id, std::move(saved)};
}

void require_current_stage(const WalletContext& w, const HandoffAccountState& state, const std::string& id) {
  const auto saved = read_pinned_handoff(w.keys_dir, id);
  auto prior =
      open_body(saved.bytes,
                scope_header(state.scope, state.source, state.destination, state.recovery_destination.has_value()),
                marker_seed_for(w));
  if (!prior)
    throw std::runtime_error("HANDOFF_STAGE_MISMATCH: package scope differs");
  ScopeWipe wipe_prior(*prior);
  Bytes current;
  ScopeWipe wipe_current(current);
  encode_snapshot(current, state);
  if (current != *prior)
    throw std::runtime_error("HANDOFF_STAGE_STALE: stage the current account and review its new transfer ID");
}

StagedHandoff stage_handoff(WalletContext& w,
                            const std::string& destination,
                            const std::string& request,
                            const std::optional<std::string>& id) {
  // A retry by ID only reads the pinned bytes. Rebuilding the current state could change their meaning.
  if (id)
    require_handoff_participants(w, destination, request);
  if (w.keys_dir.empty())
    throw std::runtime_error("HANDOFF_SOURCE_INCOMPLETE: a wallet directory is required");
  const auto path = handoff_stage_path(w.keys_dir);
  StagedHandoff result;
  if (id) {
    auto saved = read_pinned_handoff(w.keys_dir, *id);
    (void)open_staged_handoff(saved.bytes, w.vault_scope(), w.installation_device->id, destination, marker_seed_for(w));
    return saved;
  }
  with_handoff_source(w, destination, request, [&](HandoffAccountState state, const ExclusiveSource&) {
    const auto header = scope_header(state.scope, state.source, destination, state.recovery_destination.has_value());
    const auto seed_for = marker_seed_for(w);
    Bytes body;
    ScopeWipe wipe(body);
    encode_snapshot(body, state);
    auto saved = read_stage(path);
    auto prior = open_body(saved, header, seed_for);
    if (prior) {
      ScopeWipe wipe_prior(*prior);
      if (*prior == body) {
        // A previous attempt may have renamed the file and failed to sync its directory.
        sync_directory(path.parent_path().string());
        result = {HexStr(sha256(saved)), std::move(saved)};
        return;
      }
    }
    const auto sealed = wallet_seal(body, seed_for, header);
    Bytes package(header.begin(), header.begin() + MAGIC.size());
    package.insert(package.end(), sealed.begin(), sealed.end());
    atomic_write(path.string(), package);
    result = {HexStr(sha256(package)), std::move(package)};
  });
  return result;
}
}
