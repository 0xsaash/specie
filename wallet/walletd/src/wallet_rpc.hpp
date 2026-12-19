// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// JSON-RPC method set of the wallet daemon, plus the state and helpers behind it.
// Methods are registered on an RPC table of the same vendored framework the node uses and
// reach their backend through the request context, a pointer to the WalletContext set per
// request by wallet_server. WalletContext holds keys, coin tracker, chain client, one-time-key
// bindings, vault and durable markers. The transaction serializer is injected from the node
// side and never reimplemented here. Many helpers are exported so tests can drive the
// restore, freshness and anti-rollback logic directly.

#ifndef SPECIE_WALLETD_WALLET_RPC_HPP
#define SPECIE_WALLETD_WALLET_RPC_HPP

#include "installation.hpp"
#include "specie/wallet/address.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/chain_client.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/highwater.h"
#include "specie/wallet/key_manager.h"
#include "specie/wallet/salt_source.h"
#include "specie/wallet/tx.h"
#include "specie/wallet/tx_sign.h"
#include "specie/wallet/vault.h"

#include <array>
#include <chrono>
#include <functional>
#include <memory>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

class CRPCTable;

class UniValue;

namespace specie::walletd {

struct OutboundTx {
  std::string txid;
  uint64_t amount = 0;
  std::string kind;
  std::string counterparty;
  int64_t time = 0;
  std::string pay_owner;
  std::string pay_salt;
};

struct WalletContext {
  specie::wallet::Network net = specie::wallet::Network::Regtest;
  bool allow_insecure_seed = false;
  specie::wallet::KeyManager* km = nullptr;
  specie::wallet::CoinTracker* tracker = nullptr;
  specie::wallet::ChainClient* chain = nullptr;
  specie::wallet::SaltSource* salts = nullptr;
  specie::wallet::TxDigester digest;
  std::function<std::vector<uint8_t>(const specie::wallet::SignedTx&)> serialize_signed;
  std::string node_endpoint;
  int min_peers = -1;
  bool chain_check_pending = false;
  bool chain_diverged = false;
  std::optional<specie::wallet::Tx> last_built_tx;

  std::unique_ptr<specie::wallet::KeyManager> km_store;

  std::unique_ptr<specie::wallet::BindOnceSigner> signer;
  std::string binding_path;
  specie::wallet::HighWater highwater;
  std::string highwater_path;
  std::string vault_path;
  // No selection uses the directory-private vault.bin. An empty selection uses
  // a writer-specific file in the data directory, including after a seed change.
  std::optional<std::string> vault_directory;
  bool vault_replica_expected = false;
  std::filesystem::path installation_dir;
  std::filesystem::path signing_installation() const {
    return installation_dir.empty() ? installation_directory() : installation_dir;
  }
  std::optional<SigningIdentity> installation_device;
  std::string device_id;
  std::vector<specie::wallet::RangeRecord> ranges;
  specie::wallet::VaultSequences vault_sequences;
  std::set<uint32_t> frozen_branches;
  std::string vault_location_path;

  std::array<uint8_t, 48> vault_key{};
  std::array<uint8_t, 32> vault_seed_fingerprint{};
  bool vault_key_ready = false;
  void set_vault_key(const specie::wallet::Bip39Seed& seed) {
    vault_key = specie::wallet::derive_vault_key(seed);
    vault_seed_fingerprint = specie::wallet::seed_fingerprint(seed);
    vault_key_ready = true;
  }
  specie::wallet::VaultScope vault_scope() const { return {vault_seed_fingerprint, net, account}; }
  unsigned unlock_fails = 0;
  std::chrono::steady_clock::time_point unlock_cooldown_until{};
  std::string seed_path;
  std::string keys_dir;
  std::string watchonly_path;
  std::optional<specie::wallet::OwnerRoot> pub_active_root;
  uint32_t account = 0;
  std::set<specie::wallet::Hash> pending_spends;

  std::set<specie::wallet::Hash> used_coins;
  std::string used_path;
  std::set<specie::wallet::Hash> paid_invoices;
  std::string invoices_path;

  std::string pending_dir;
  std::chrono::steady_clock::time_point sync_tick_next{};

  int64_t recovered_height = -1;
  int64_t vault_sync_height = -1;
  std::string recovered_path;
  std::string origin_fresh_path;
  bool provenance_unknown = false;

  bool restore_fence_applied = false;
  std::string fence_applied_path;

  bool vault_synced = false;
  std::string vault_synced_path;
  std::string vault_fresh_path;
  std::string backup_pending_path;

  std::string history_path;
  std::vector<OutboundTx> outbound;
};

// Tells whether a vault replica synced at the given height is still within the freshness window.
bool vault_replica_fresh(int64_t vault_sync_height, uint64_t tip);
// True when this device provably holds the whole leaf tree alone, so its autosave counts as a sync.
bool single_device_topology(const WalletContext& w, uint64_t tip);
std::set<uint32_t> frozen_branches_of(const WalletContext& w);
std::vector<specie::wallet::RangeRecord> usable_ranges(const WalletContext& w);
void persist_vault_fresh(WalletContext& w, uint64_t tip);
void load_vault_fresh(WalletContext& w);

// Restore tier: 0 never restored, 1 vault-assisted, 2 vault-less blanket cool-down.
int restore_tier(const WalletContext& w);
bool coin_vault_cleared(const WalletContext& w, const specie::wallet::Coin& c);
bool coin_quarantined(const WalletContext& w, const specie::wallet::Coin& c, uint64_t tip);
bool coin_unlocking(const specie::wallet::Coin& c, uint64_t tip);
// True if the send path will not select the coin because it is pending, frozen or bound.
bool coin_committed(const WalletContext& w, const specie::wallet::Coin& c);
const char* listcoins_status(const specie::wallet::Coin& c,
                             uint64_t tip,
                             bool maturing,
                             bool settling,
                             bool committed = false);

struct SpendableSplit {
  uint64_t spendable = 0;
  uint64_t settling = 0;
};
SpendableSplit split_spendable(const WalletContext& w,
                               const std::vector<specie::wallet::Coin>& spendable,
                               uint64_t tip);

// Throws if the connected node cannot confirm the configured network.
void require_wallet_network(const WalletContext& w);

// Throws unless the node is synced, not regressed, and the wallet scan reached the tip.
void require_sign_freshness(WalletContext& w, uint64_t tip);

// True only if a readable, correctly authenticated anti-rollback floor file exists.
bool trusted_highwater_present(const WalletContext& w);

// Records that verified recovery is required before sync rewrites a missing high-water file.
void maybe_mark_recovery_pending(WalletContext& w);

bool should_arm_lost_freeze(int64_t recovered_height,
                            bool vault_synced,
                            size_t binding_count,
                            bool highwater_present,
                            size_t max_chain_spend_count);

// Counts receive addresses allocated ahead of the last paid one; -1 if none paid.
int64_t allocation_gap(const std::vector<specie::wallet::Coin>& coins,
                       const specie::wallet::KeyManager& km,
                       uint32_t active_index);

std::vector<specie::wallet::Hash> conflicted_owner_coins(const std::vector<specie::wallet::Coin>& coins,
                                                         const specie::wallet::KeyManager& km,
                                                         const std::vector<specie::wallet::MergeConflict>& conflicts);

void persist_watchonly(WalletContext& w);
// Watches each owner root in the saved public manifest; returns how many were watched.
size_t load_watchonly(WalletContext& w);

// Takes an exclusive datadir lock, returning its fd or -1 with err set; keep it open.
int lock_datadir(const std::string& datadir, std::string& err);

inline constexpr uint64_t EXPIRY_RELEASE_MARGIN_BLOCKS = specie::wallet::RECOVERY_SETTLE_BLOCKS;
inline bool binding_expired(const specie::wallet::ReplayBlob& rb, uint64_t synced_tip) {
  return rb.expiry_height != 0 && synced_tip >= rb.expiry_height + EXPIRY_RELEASE_MARGIN_BLOCKS;
}
// Releases frozen inputs whose bindings have all expired and are unspent; returns the count.
size_t release_expired_freezes(WalletContext& w, uint64_t tip);
enum class ReplayOutcome { Resent, Confirmed, StillPending, Abandoned, Failed, Expired };
// Classifies the result of a rebroadcast attempt, mapping tx-expired to Expired.
ReplayOutcome classify_replay(bool threw, const std::string& msg);

std::optional<specie::wallet::Bip39Seed> seed_from_blob(const std::vector<uint8_t>& b, std::string* out_mnemonic);

inline constexpr const char* NODE_TRUST_NOTE =
    "Confirmations are reported by your node; this wallet verifies no proof-of-work. Treat a received "
    "payment as final only if the node is your own, fully synced and peered, or you have verified it "
    "independently (an explorer, or the reserve-verification page).";

// Loads all per-wallet durable state in one sequence; requires w.km.
void load_durable_state(WalletContext& w);

// Throws while the passphrase brute-force cooldown is active.
void throw_if_passphrase_cooldown(const WalletContext& w);
void note_passphrase_miss(WalletContext& w);
void note_passphrase_ok(WalletContext& w);
inline constexpr int MAX_MINE_PER_CALL = 500;

// True if the datadir holds any wallet history, so a missing keychain means deletion.
bool datadir_has_history(const WalletContext& w);
std::string restore_pending_path(const WalletContext& w);
std::string created_pending_path(const WalletContext& w);
bool datadir_has_history_excluding_creation(const WalletContext& w);
bool datadir_in_creation_state(const WalletContext& w);
// Records a wallet creation as a seed-authenticated pending marker before the seed is sealed.
bool declare_wallet_creation(const WalletContext& w, const specie::wallet::Bip39Seed& seed, std::string& err);

// True while the recovery phrase backup has not been confirmed.
bool backup_pending(const WalletContext& w);
bool declare_backup_pending(const WalletContext& w, const specie::wallet::Bip39Seed& seed, std::string& err);
void clear_backup_pending(const WalletContext& w);

// Builds the consolidationstatus result; refuses with wallet-unlock-needed if locked.
UniValue consolidation_status(WalletContext& w);

// Loads the restore-warning marker into recovered_height, or -1 if absent.
void load_recovered(WalletContext& w);

// Loads the Tier-1 marker into vault_synced.
void load_vault_synced(WalletContext& w);

// Loads the restore-fence marker; an absent or unauthenticated marker reads as not applied.
void load_fence_applied(WalletContext& w);

void persist_recovered(const WalletContext& w);
// Writes the Tier-1 marker; advance_clock stamps the tip only on evidence of newer peer writes.
void persist_vault_synced(WalletContext& w, bool advance_clock = true);
void persist_fence_applied(WalletContext& w);
// Writes the fresh-provenance attestation at first key generation; no-op without keys.
void persist_origin_fresh(const WalletContext& w, bool first_keygen, bool creation_state = false);
// Decides whether to arm the cool-down because provenance is unknown and nothing armed it.
bool should_arm_unknown_provenance(bool provenance_unknown, int64_t recovered_height);

// Builds the bind-once signer over the key manager and loads saved bindings.
void build_bind_signer(WalletContext& w, uint32_t initial_receive_index, bool require_grants = false);

// Reseals the live binding map to the vault replica, preserving any undecryptable one.
void autosave_vault(WalletContext& w, bool checkpoint = true, bool required = false);

// Identifies this writer by its sealed device ID.
bool vault_is_own_replica(const WalletContext& w, const std::vector<uint8_t>& blob);
bool vault_authorizes_tier1(const WalletContext& w, const std::vector<uint8_t>& blob);

bool restore_from_mnemonic(WalletContext& w,
                           std::string mnemonic,
                           const std::string& passphrase,
                           std::string& err,
                           bool overwrite = false,
                           bool sole_device = false);

// Throws if the spend includes an input quarantined by a restore.
void guard_inputs_not_quarantined(const WalletContext& w, const specie::wallet::Tx& tx);

// Throws on a risky pre-restore input unless the hazardous mode is armed.
void guard_withheld_risk(const WalletContext& w, const specie::wallet::Tx& tx, bool armed);

// Refuses a spend of a recovered coin if the node mempool shows a spend of it.
void guard_inputs_no_pending_spend(WalletContext& w, const specie::wallet::Tx& tx);

std::vector<specie::wallet::Coin> unattended_pool(const WalletContext& w, uint64_t tip);

// Decrypts the seed, builds the key manager and watches the owner; false and err on failure.
bool wallet_unlock(WalletContext& w, const std::string& passphrase, std::string& err);
// Drops the key manager and the seed it holds.
void wallet_lock(WalletContext& w);

// Locks the wallet if it has been idle for at least idle_ms.
void wallet_idle_lock_tick(WalletContext& w, int64_t idle_ms);

void record_paid_outputs(WalletContext& w, const std::vector<specie::wallet::TxOut>& outs);
void persist_invoices(const WalletContext& w);
void load_invoices(WalletContext& w);
// Records wallet activity for the idle clock; the only writer of that clock.
void note_wallet_activity();

inline constexpr int64_t SYNC_TICK_INTERVAL_MS = 10000;
inline constexpr int64_t SYNC_TICK_CATCHUP_GAP_MS = 500;
inline constexpr int64_t SYNC_TICK_BACKOFF_MS = 30000;
inline constexpr std::chrono::milliseconds SYNC_TICK_BUDGET{5000};
bool wallet_sync_tick(WalletContext& w, int64_t interval_ms);

// Parses a decimal coin amount into units; throws on malformed or out-of-range input.
uint64_t coins_to_units(const std::string& s);

struct PaymentStatus {
  std::string status;
  uint64_t height = 0;
  uint64_t depth = 0;
  uint64_t expiry_height = 0;
  uint64_t release_height = 0;
  int in_mempool = -1;
  bool resendable = false;
};
std::map<std::string, PaymentStatus> outbound_payment_statuses(
    WalletContext& w,
    uint64_t tip,
    const std::optional<std::set<std::string>>& mempool_txids);
std::set<std::string> settled_spend_txids_for_test(WalletContext& w, uint64_t tip);

std::vector<specie::wallet::RangeGrant> enroll_device(WalletContext& w, const std::string& peer, uint64_t leaves);

struct VaultImportResult {
  size_t added = 0;
  std::vector<specie::wallet::MergeConflict> conflicts;
  std::vector<specie::wallet::Hash> frozen_coins;
  bool tier1_armed = false;
  std::string checkpoint_note;
  size_t range_conflicts = 0;
};
// Merges a vault blob into the wallet and reports additions, conflicts and frozen coins.
VaultImportResult import_vault(WalletContext& w, const std::vector<uint8_t>& blob);

// Registers the wallet daemon's RPC methods on the table.
void RegisterWalletRpc(CRPCTable& t);

}

#endif
