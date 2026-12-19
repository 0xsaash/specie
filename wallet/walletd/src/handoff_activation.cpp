// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Materialize a retired transfer with the receiver closed to all signing until publication.
#include "handoff_activation.hpp"
#include "installation_storage.hpp"
#include "wallet_replay.hpp"
#include "wallet_rpc.hpp"
#include "wallet_state_files.hpp"
#include "specie/wallet/abi.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/recovery_scan.h"
#include <crypto/hex_base.h>
#include <rpc/protocol.h>
#include <rpc/request.h>

namespace specie::walletd {
using namespace specie::wallet;

static fs::path receiver_vault_path(const WalletContext& w) {
  const auto local = fs::path(w.keys_dir).parent_path() / "vault.bin";
  if (w.vault_directory || (!w.vault_path.empty() && fs::path(w.vault_path) != local))
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_VAULT_LOCATION: use the receiving wallet directory's vault.bin");
  return local;
}

void require_empty_handoff_receiver(const WalletContext& w) {
  const auto installation = w.signing_installation();
  if (installation.empty() || w.keys_dir.empty() || has_state_file(receiver_vault_path(w).string()) ||
      !datadir_in_creation_state(w) || has_state_file(w.watchonly_path) || has_state_file(w.vault_location_path) ||
      has_state_file(w.invoices_path) || has_state_file(w.backup_pending_path) ||
      has_state_file(created_pending_path(w)) || has_state_file(w.vault_fresh_path))
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_DESTINATION_IN_USE: prepare a new wallet directory");
  for (const auto& entry : fs::directory_iterator(w.keys_dir))
    if (entry.path().filename() != "device.ticket")
      throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_DESTINATION_IN_USE: existing wallet keys must be preserved");
}

namespace {
uint64_t require_synced_chain(const WalletContext& w) {
  const auto count = w.chain ? w.chain->get_block_count() : 0;
  if (!count || !w.chain->node_network_synced() || w.chain->node_prune_height() > 0)
    throw std::runtime_error("HANDOFF_CHAIN_UNAVAILABLE: activation requires a synced node with full block history");
  require_wallet_network(w);
  return count - 1;
}

void require_checkpoint_height(const HighWater& floors, uint64_t tip) {
  if (tip < floors.last_scanned_height)
    throw std::runtime_error("HANDOFF_CHAIN_BEHIND: wait for the node to reach the transferred checkpoint");
}

void require_checkpoint_hash(const HighWater& floors, const std::optional<Hash>& hash) {
  if ((floors.last_scanned_height != 0 || floors.last_scanned_hash != Hash{}) && hash != floors.last_scanned_hash)
    throw std::runtime_error("NODE_FORKED: the receiving chain differs from the transferred checkpoint at height " +
                             std::to_string(floors.last_scanned_height));
}

void materialize(WalletContext& w, const Bip39Seed& seed, HandoffAccountState& state) {
  if (w.km || w.signer || w.binding_path.empty() || w.highwater_path.empty() || w.used_path.empty() ||
      w.invoices_path.empty() || w.pending_dir.empty() || w.origin_fresh_path.empty())
    throw std::runtime_error("HANDOFF_DESTINATION_IN_USE: a locked receiver with local signing storage is required");
  const auto vault = receiver_vault_path(w);
  const auto tip = require_synced_chain(w);
  const auto transferred_coverage =
      state.recovery_started ? std::optional{recovery_coverage(state.journal.recovery_leaves, state.journal.bindings)}
                             : std::nullopt;
  auto& floors = state.floors;
  std::optional<ScanRecoveryView> snapshot;
  auto scan = [&] {
    snapshot.emplace(*w.chain, floors.last_scanned_height);
    require_checkpoint_height(floors, snapshot->tip_height());
    require_checkpoint_hash(floors, snapshot->checkpoint_hash());
  };
  if (state.recovery_destination) {
    require_checkpoint_height(floors, tip);
    require_checkpoint_hash(floors, w.chain->get_block_hash(floors.last_scanned_height));
  } else {
    scan();
  }
  auto km = KeyManager::open(w.keys_dir, seed, w.account);
  km.mlock_seed();
  if (state.recovery_destination) {
    // Checking all transferred roots can span several blocks. Pin the scan tip after this work.
    km.adopt_handoff_addresses(state.roots, state.active_receive, state.active_change);
    scan();
  }
  const auto& view = *snapshot;
  const auto seed_for = [&](const Path& p) { return km.derive_path_seed(p.change, p.index); };
  if (auto previous = highwater_load(w.highwater_path, seed_for); previous && !state.recovery_destination)
    for (const auto& [address, floor] : previous->hw)
      floors.raise(address.first, address.second, floor);
  for (uint32_t branch : {0u, 1u}) {
    for (const auto& [index, owner] : state.roots[branch]) {
      if (!floors.hw.contains({branch, index}) || view.spent_without_leaf_index(owner))
        throw std::runtime_error("HANDOFF_STATE_INCOMPLETE: cannot establish the cursor floor for an address");
      if (!state.recovery_destination) {
        if (auto leaf = view.highest_leaf_used(owner))
          floors.raise(branch, index, *leaf + 1);
      }
      for (auto leaf : view.recovery_leaves(owner))
        state.journal.recovery_leaves[{branch, index}].set(leaf - DISASTER_LEAF_BEGIN);
    }
  }
  for (auto& [address, floor] : floors.hw) {
    if (address.first > 1 || !state.roots[address.first].contains(address.second) || floor > LEAF_CAPACITY)
      throw std::runtime_error("HANDOFF_STATE_INCOMPLETE: invalid transferred address floor");
    if (state.recovery_destination)
      floor = 0;
    else if (floor)
      km.apply_leaf_fence(address.first, address.second, floor);
  }
  floors.last_scanned_height = view.tip_height();
  floors.last_scanned_hash = view.tip_hash();
  highwater_store(w.highwater_path, floors, seed_for);
  if (!state.recovery_destination)
    km.adopt_handoff_addresses(state.roots, state.active_receive, state.active_change);
  const auto head = state.recovery_destination
                        ? installation::recovery_head_path(w.signing_installation(), state.destination)
                        : fs::path{};
  BindOnceSigner signer(seed_for, w.binding_path, state.recovery_destination, head);
  signer.adopt_bindings(state.journal.bindings, state.journal.recovery_leaves);
  signer.freeze_conflicts(state.journal.freezes.branches, state.journal.freezes.owners);
  signer.checkpoint_journal();
  if (transferred_coverage) {
    // Only the pinned retirement supplies authority for this exact source reservation history.
    RecoveryJournal control(head, *state.recovery_destination, seed_for);
    control.reconcile(w.binding_path);
    std::vector<uint8_t> bytes;
    if (!read_file(w.binding_path, bytes))
      throw std::runtime_error("HANDOFF_STATE_INCOMPLETE: cannot verify the installed journal");
    control.commit(w.binding_path, bytes, transferred_coverage);
  }
  // Use the ordinary authenticated file writers without installing a live signer in the RPC context.
  WalletContext local;
  local.net = w.net;
  local.account = w.account;
  local.km = &km;
  local.keys_dir = w.keys_dir;
  local.used_path = w.used_path;
  local.invoices_path = w.invoices_path;
  local.origin_fresh_path = w.origin_fresh_path;
  local.highwater = floors;
  local.device_id = state.destination;
  if (!state.recovery_destination) {
    local.ranges = {{state.destination, 0, {0, LEAF_CAPACITY}}, {state.destination, 1, {0, LEAF_CAPACITY}}};
    local.vault_sequences.emplace(state.destination, 1);
  }
  store_ranges(local);
  local.paid_invoices = state.paid_invoices;
  persist_invoices(local);
  persist_used(local, state.used_coins);
  for (const auto& [id, wire] : state.cached_wires)
    persist_wire(w, HexStr(id), wire);
  if (state.recovery_destination) {
    if (w.recovered_path.empty() || w.fence_applied_path.empty())
      throw std::runtime_error("HANDOFF_STATE_INCOMPLETE: the receiver requires recovery markers");
    local.recovered_path = w.recovered_path;
    local.fence_applied_path = w.fence_applied_path;
    local.recovered_height = view.tip_height();
    persist_recovered(local);
    persist_fence_applied(local);
  } else {
    const auto journal = signer.journal_snapshot();
    const VaultWriter writer{state.destination, 1, int64_t(view.tip_height()), view.tip_hash()};
    const VaultContent backup{journal.bindings, {}, local.ranges, writer, journal.recovery_leaves, journal.freezes};
    auto vault_key = derive_vault_key(seed);
    ScopeWipe wipe_key(vault_key);
    atomic_write(vault.string(), Vault::seal(vault_key, state.scope, backup));
    persist_origin_fresh(local, false);
  }
  sync_directory(fs::absolute(vault).parent_path().string());
  if (require_synced_chain(w) != view.tip_height() || w.chain->get_block_hash(view.tip_height()) != view.tip_hash())
    throw std::runtime_error("HANDOFF_CHAIN_CHANGED: retry activation against the current tip");
}
}

bool activate_handoff(WalletContext& w, const Bip39Seed& seed, const RetiredHandoff& delivery) {
  const auto& [source, destination, transfer, authority] = delivery;
  const VaultScope scope{seed_fingerprint(seed), w.net, w.account};
  const auto seed_for = [&](const Path& p) {
    SecretSeed derived;
    if (specie_derive_seed(seed.data(), w.account, p.change, p.index, derived.data()) != 1)
      throw std::runtime_error("cannot derive handoff account key");
    return derived.array();
  };
  if (transfer.id != HexStr(sha256(transfer.bytes)) ||
      !verify_handoff_authority(authority, scope, source, destination, transfer.id, seed_for))
    throw std::runtime_error("HANDOFF_AUTHORITY_INVALID: retirement does not authorize this transfer");
  auto state = open_staged_handoff(transfer.bytes, scope, source, destination, seed_for);
  return install_retired_handoff(
      w.signing_installation(),
      w.keys_dir,
      seed,
      w.net,
      w.account,
      source,
      destination,
      transfer.id,
      state.recovery_destination,
      [&] { require_empty_handoff_receiver(w); },
      [&] { materialize(w, seed, state); });
}
}
