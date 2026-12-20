// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The bind-once signer: a stateful oracle over a grow-only map from derivation path to
// (digest, replay blob), with at most one record per path. It centralizes one-time-key discipline:
// the map is the persisted form of every signature.
// Signing is deterministic, so signatures are never stored; they are regenerated on demand.
// Bindings are write-once and unordered, so merging two maps is set union.
// Signer rules, with no override: an unbound path is bound durably before sigma is emitted;
// a bound path with the same digest regenerates the identical sigma;
// a bound path with a different digest is refused, since re-signing discloses a one-time key.

#ifndef SPECIE_WALLET_BINDING_H
#define SPECIE_WALLET_BINDING_H

#include <cstdint>
#include <functional>
#include <map>
#include <mutex>
#include <optional>
#include <set>
#include <span>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

#include "specie/wallet/signer.h"
#include "specie/wallet/recovery_leaves.h"
#include "specie/wallet/recovery_approval.h"
#include "specie/wallet/xmss_tree.h"
#include "specie/wallet/tx.h"

namespace specie::wallet {

// A derivation coordinate (change, index, leaf): (change, index) picks the address tree.
struct Path {
  uint32_t change = 0;
  uint32_t index = 0;
  uint32_t leaf = 0;
  bool valid() const { return change <= 1 && leaf < LEAF_CAPACITY; }
  bool operator<(const Path& o) const { return std::tie(change, index, leaf) < std::tie(o.change, o.index, o.leaf); }
  bool operator==(const Path& o) const { return change == o.change && index == o.index && leaf == o.leaf; }
};

// Frozen data for rebuilding a v1 or v2 (bridge lock) wire; the last output amount is omitted.
struct ReplayBlob {
  uint8_t version = 1;
  uint32_t network_id = 0;
  uint32_t fork_id = 0;
  uint64_t fee_max = 0;
  uint64_t expiry_height = 0;
  Hash chain_id{};
  uint64_t a_lock = 0;
  uint32_t mint_selector = 0;
  Hash dest{};
  Hash nonce{};
  std::vector<Hash> inputs;
  std::vector<TxOut> outputs;

  std::vector<uint8_t> serialize() const;
  static std::optional<ReplayBlob> deserialize(const std::vector<uint8_t>& b);
  bool operator==(const ReplayBlob& o) const;
};

class DelegatedPaymentError : public std::runtime_error {
public:
  using std::runtime_error::runtime_error;
};

struct DelegatedLimits {
  uint64_t per_payment{};
  uint64_t per_window{};
  uint64_t window_seconds{};
  bool valid() const { return per_payment && per_payment <= per_window && window_seconds; }
};

struct DelegatedCharge {
  uint64_t units{};
  uint64_t reserved_at{};  // UTC seconds at reservation, independent of chain position.
  bool operator==(const DelegatedCharge&) const = default;
};

struct PaymentRequest {
  std::array<uint8_t, 32> id{};
  std::array<uint8_t, 32> terms{};
  std::optional<DelegatedCharge> charge{};
  bool operator==(const PaymentRequest&) const = default;
};

// One bound path record: the signed digest and the replay blob that reproduces its transaction.
struct Binding {
  Msg dig{};
  ReplayBlob replay;
  // Wire indices in input order. Direct bindings without a built transaction have no placement record.
  std::vector<uint32_t> input_slots{};
  std::optional<PaymentRequest> request{};
  bool operator==(const Binding&) const = default;
};

// Recovery evidence for one address. An observed leaf need not have a payment binding.
struct AddressRecoveryRecords {
  RecoveryLeafSet leaves;
  std::map<uint32_t, Binding> bindings;
  bool account_has_recovery_history = false;
};

// Same path bound to two different digests across replicas: a double-sign that discloses the key.
struct MergeConflict {
  Path path;
  Msg local;
  Msg incoming;
};

// Conflicts permanently close the affected branch or individual address to signing.
struct SigningFreezes {
  std::set<uint32_t> branches;
  std::set<std::pair<uint32_t, uint32_t>> owners;
  bool valid() const {
    return (branches.empty() || *branches.rbegin() <= 1) && (owners.empty() || owners.rbegin()->first <= 1);
  }
};

// A rejected payment metadata merge may still contain independent signing alarms.
struct VaultReplayConflict : std::runtime_error {
  SigningFreezes freezes;
  RecoveryLeafMap recovery_leaves;
  VaultReplayConflict()
      : std::runtime_error(
            "VAULT_REPLAY_CONFLICT: authenticated records disagree on the same payment; preserve both copies") {}
};

// All durable signing records from one instant, suitable for an encrypted backup.
struct SigningJournalSnapshot {
  std::map<Path, Binding> bindings;
  RecoveryLeafMap recovery_leaves;
  SigningFreezes freezes;
  void append_to(std::vector<uint8_t>& bytes) const;
};

// Fingerprint all known disaster indices and their recorded digests independently of ordinary signing state.
RecoveryHash recovery_coverage(const RecoveryLeafMap& leaves, const std::map<Path, Binding>& bindings);

// Decode an authenticated journal body using the local signing-store format.
SigningJournalSnapshot decode_signing_journal(std::span<const uint8_t> body);

// Thrown when a path is already bound to a different digest; carries the prior digest.
struct AlreadyBoundToOther : std::runtime_error {
  Msg other;
  explicit AlreadyBoundToOther(const Msg& d)
      : std::runtime_error("bind_and_sign: path already bound to a different dig (one-time-key reuse refused)"),
        other(d) {}
};
// Thrown by resign when the path has no binding.
struct Unbound : std::runtime_error {
  Unbound() : std::runtime_error("resign: path is not bound") {}
};
// Thrown when a wire version other than v1 or v2 is presented for binding.
struct UnbindableVersion : std::runtime_error {
  UnbindableVersion() : std::runtime_error("bind_and_sign: only v1/v2 wires bind") {}
};
// Thrown when a new binding is refused because the vault replica is stale.
struct StaleFreshness : std::runtime_error {
  StaleFreshness() : std::runtime_error("bind_and_sign: vault replica is stale (freshness gate)") {}
};

// Result of checking a binding store against a seed: Match, Foreign, Absent or Unreadable.
enum class SeedStoreMatch {
  Match,
  Foreign,
  Absent,
  Unreadable,
};
// Match requires a valid seed-keyed MAC and the expected fingerprint.
SeedStoreMatch binding_store_seed_matches(const std::string& path, const std::function<Seed(const Path&)>& seed_for);

class KeyManager;
struct SignedTx;
struct SigningReservation;

// Signer that binds each path to one digest durably before emitting its signature.
class BindOnceSigner {
public:
  // Takes a per-path seed function and the map file (empty means in-memory); loads existing bindings.
  BindOnceSigner(std::function<Seed(const Path&)> seed_for,
                 std::string store_path,
                 std::optional<OwnerRoot> recovery_destination = std::nullopt,
                 std::filesystem::path recovery_head = {},
                 RecoveryBackend recovery_backend = nullptr);
  const std::optional<OwnerRoot>& recovery_destination() const { return recovery_destination_; }

  RecoveryUse recovery_use() const;
  SignedTx sign_recovery_leaf(const Tx& tx,
                              KeyManager& km,
                              const std::function<Msg(const Tx&)>& digest,
                              uint64_t tip,
                              RecoveryApproval&& approval);
  bool permits_replay(const Path& path, const ReplayBlob& replay) const;

  // Enables static-address mode: signs leaf p.leaf of an address tree and persists its state.
  void set_tree_provider(
      std::function<XmssTree&(uint32_t change, uint32_t index)> tree_for,
      std::function<void(uint32_t change, uint32_t index, const std::vector<uint8_t>& state)> persist_state,
      std::function<OwnerRoot(uint32_t, uint32_t)> owner_for = {});

  // Enrols this device against the vault's leaf-range claims, consulted on every leaf selection.
  void set_device(std::string device_id, std::function<std::vector<RangeRecord>()> ranges_for);

  // With a device enrolled, a device holding no range for the branch is refused, never given the
  // whole tree; defaulting to the full range is how two devices pick the same leaf.
  // Next unconsumed leaf: max of range floor, highest bound leaf plus one, and tree cursor.
  uint64_t next_leaf_for(uint32_t change, uint32_t index) const;

  // An explicit new path must match the signer's ordinary allocation. Bound paths replay only their digest.
  std::vector<uint8_t> bind_and_sign(const Path& expected, const Msg& dig, const ReplayBlob& replay);

  // Regenerates the signature of an existing binding without a freshness check; throws Unbound.
  std::vector<uint8_t> resign(const Path& p) const;

  // Sets the vault-freshness gate; when it returns false, new bindings are refused.
  void set_freshness(std::function<bool()> fresh) { fresh_ = std::move(fresh); }

  // Sets an external lower bound on consumed leaves, folded into next_leaf_for's maximum.
  void set_floor_provider(std::function<uint64_t(uint32_t, uint32_t, bool)> f) { floor_for_ = std::move(f); }

  // Returns the bound digest for the exact path, or nullopt.
  std::optional<Msg> is_bound(const Path& p) const;

  // True iff any leaf of the address (change, index) is bound.
  bool is_address_used(uint32_t change, uint32_t index) const;

  // Returns the stored replay blob of a bound path, or nullopt.
  std::optional<ReplayBlob> replay_of(const Path& p) const;

  bool needs_reopen() const {
    std::lock_guard lock(mu_);
    return storage_failed_;
  }
  // Persist the complete journal, including an empty one, before admitting a handoff receiver.
  void checkpoint_journal() const {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    require_reconciled_recovery();
    persist();
  }
  // Merges vault bindings by set union, keeping existing paths; returns the number added.
  size_t adopt_bindings(const std::map<Path, Binding>& incoming, const RecoveryLeafMap& observed = {});
  RecoveryLeafMap recovery_leaves() const;
  AddressRecoveryRecords recovery_records_for(uint32_t change, uint32_t index) const;

  // Latch vault alarms before a write-merge can replace the conflicting replica.
  void freeze_conflicts(const std::set<uint32_t>& branches, const std::set<std::pair<uint32_t, uint32_t>>& owners);
  std::set<uint32_t> frozen_branches() const;
  std::set<std::pair<uint32_t, uint32_t>> frozen_owners() const;
  SigningJournalSnapshot journal_snapshot() const;
  bool owner_conflicted(uint32_t change, uint32_t index) const;

  // A zero expiry stays reserved. Positive expiries through settled_expiry are released.
  bool has_input_reservation(const Hash& commitment, uint64_t settled_expiry) const;

  // Looks up a committed payment request, refusing conflicting or uncertain local records.
  std::optional<Binding> find_request(const std::array<uint8_t, 32>& id) const;

  // Returns a snapshot copy of the binding map, taken under the lock.
  std::map<Path, Binding> bindings() const;
  size_t size() const {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    return map_.size();
  }

private:
  // The transaction entry point derives the digest, addresses and replay data from the same transaction.
  friend SignedTx sign_tx(const Tx&,
                          KeyManager&,
                          const std::function<Msg(const Tx&)>&,
                          BindOnceSigner*,
                          bool,
                          const SigningReservation&);
  // Select one leaf per address under one lock and freshness decision, returning signatures in input order.
  // Reserve leaves require a sweep to outputs owned by the supplied change address.
  std::vector<std::vector<uint8_t>> bind_inputs(const std::vector<std::pair<uint32_t, uint32_t>>& addresses,
                                                Binding& binding,
                                                std::optional<uint32_t> sweep_change_index,
                                                const SigningReservation& reservation);

  void require_fresh() const;
  void reserve(std::map<Path, Binding> batch);
  std::vector<uint8_t> sign_reserved(const Path& p);
  const std::optional<OwnerRoot> recovery_destination_;
  RecoveryLeafMap recovery_leaves_;
  bool storage_failed_ = false;
  std::vector<uint8_t> regenerate_(const Path& p, const Msg& dig) const;
  void persist() const;
  void persist_records(const std::map<Path, Binding>& bindings,
                       const RecoveryLeafMap& leaves,
                       std::optional<RecoveryHash> coverage,
                       bool clear_coverage = false) const;
  void require_reconciled_recovery() const;
  const std::vector<uint8_t>* checked_cached_signature(const Path& path,
                                                       const Msg& digest,
                                                       const OwnerRoot& owner) const;
  std::unique_ptr<RecoveryJournal> recovery_journal_;
  const RecoveryBackend recovery_backend_;
  std::vector<uint8_t> sign_bound_recovery(const Path& path) const;
  void load();

  void require_unfrozen(uint32_t change, uint32_t index) const;
  SigningFreezes freezes_;
  bool freezes_pending_ = false;
  std::function<Seed(const Path&)> seed_for_;
  std::function<uint64_t(uint32_t, uint32_t, bool)> floor_for_;
  std::string device_id_;
  std::function<std::vector<RangeRecord>()> ranges_for_;
  std::function<XmssTree&(uint32_t, uint32_t)> tree_for_;
  std::function<void(uint32_t, uint32_t, const std::vector<uint8_t>&)> persist_state_;
  OwnerRoot expected_owner(const Path& p) const;
  std::function<OwnerRoot(uint32_t, uint32_t)> owner_for_;
  std::string store_path_;
  std::map<Path, Binding> map_;
  std::function<bool()> fresh_;
  mutable std::map<Path, std::vector<uint8_t>> sig_cache_;
  mutable std::recursive_mutex mu_;
};

}

#endif
