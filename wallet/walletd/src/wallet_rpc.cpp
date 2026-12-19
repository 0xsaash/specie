// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of the wallet daemon's JSON-RPC methods and the state machinery behind them.
// Covers unlock and lock, address and coin queries, transaction building, signing and send,
// bridge operations, rescan and recovery, and vault import and enrollment of other devices.
// Its central concern is one-time-key safety: bindings, used-coin freezes, anti-rollback
// floors, restore cool-downs and provenance markers keep a key from signing two digests.
// Durable markers are authenticated under the seed, and absent or unverifiable markers fail
// closed. See wallet_rpc.hpp for the exported helpers and WalletContext.

#include "wallet_rpc.hpp"
#include "wallet_unlock.hpp"
#include "wallet_enrollment.hpp"
#include "wallet_state_files.hpp"
#include "wallet_vault_store.hpp"
#include "wallet_invoice.hpp"
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_bridge_plan.hpp"
#include "wallet_payment_plan.hpp"
#include "wallet_scan.hpp"
#include "wallet_spend.hpp"
#include "wallet_replay.hpp"

#include "node_tx.hpp"
#include "real_chain_client.hpp"

#include "specie/wallet/abi.h"
#include "specie/wallet/specie_wallet.h"
#include "seed_boot_policy.hpp"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/secure_wipe.h"
#include "specie/wallet/wallet_mac.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/bip39.h"
#include "specie/wallet/consolidation.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/fee_model.h"
#include "specie/wallet/keychain_manifest.h"
#include "specie/wallet/recovery_scan.h"
#include <sodium.h>

#include "specie/wallet/kdf_derive.h"
#include "specie/wallet/sweep.h"
#include "specie/wallet/tx_builder.h"
#include "wallet_log.hpp"

#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/util.h>
#include <stdexcept>
#include <univalue.h>

#include <fcntl.h>
#include <sys/stat.h>
#include <sys/file.h>
#include <unistd.h>

#include <algorithm>
#include <charconv>
#include <cctype>
#include <any>
#include <array>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <exception>
#include <filesystem>
#include <set>
#include <fstream>
#include <iterator>
#include <map>
#include <mutex>
#include <optional>
#include <string>
#include <vector>

namespace specie::walletd {

using namespace specie::wallet;

namespace {

using namespace specie::wallet;

}

std::optional<specie::wallet::Bip39Seed> seed_from_blob(const std::vector<uint8_t>& b, std::string* out_mnemonic) {
  using namespace specie::wallet;
  Bip39Seed seed{};
  if (b.size() == 65 && b[0] == 'S') {
    std::copy(b.begin() + 1, b.end(), seed.begin());
    return seed;
  }
  if (!b.empty() && b[0] == 'M') {
    std::string mn(b.begin() + 1, b.end());
    ScopeWipe wipe_mnemonic(mn);
    if (bip39_validate(mn)) {
      seed = bip39_to_seed(mn);
      if (out_mnemonic)
        *out_mnemonic = mn;
      return seed;
    }
  }
  return std::nullopt;
}

namespace {

namespace sfs = std::filesystem;

}

namespace {

std::string hex(const uint8_t* p, size_t n) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (size_t i = 0; i < n; i++) {
    s += d[p[i] >> 4];
    s += d[p[i] & 15];
  }
  return s;
}
template <size_t N> std::string hexa(const std::array<uint8_t, N>& a) {
  return hex(a.data(), N);
}

}

int64_t allocation_gap(const std::vector<Coin>& coins, const KeyManager& km, uint32_t active_index) {
  int64_t highest_paid = -1;
  for (const auto& c : coins)
    if (auto p = km.locate_owner(c.owner); p && p->first == 0 && int64_t(p->second) > highest_paid)
      highest_paid = int64_t(p->second);
  return int64_t(active_index) - highest_paid;
}

bool wallet_unlock(WalletContext& w, const std::string& passphrase, std::string& err) {
  if (w.km)
    return true;
  if (w.seed_path.empty()) {
    err = "no seed at rest (legacy --seed-hex mode)";
    return false;
  }
  auto blob = specie::wallet::at_rest_read(w.seed_path, passphrase);
  if (!blob) {
    err = "wrong passphrase or corrupt seed.enc";
    return false;
  }
  auto seed_opt = seed_from_blob(*blob, nullptr);
  sodium_memzero(blob->data(), blob->size());
  if (!seed_opt) {
    err = "seed.enc malformed (bad recovery phrase or length)";
    return false;
  }
  ScopeWipe wipe_seed(*seed_opt);
  return unlock_seed_wallet(w, *seed_opt, err, DeviceRegistration::Open);
}

bool unlock_seed_wallet(WalletContext& w, Bip39Seed& seed, std::string& err, DeviceRegistration mode) {
  if (specie::walletd::is_demo_seed(seed.data(), seed.size()) && w.net != specie::wallet::Network::Regtest &&
      !w.allow_insecure_seed) {
    sodium_memzero(seed.data(), seed.size());
    err = std::string(specie::walletd::DEMO_SEED_REFUSED_PREFIX) +
          ": refusing to unlock the compiled-in PUBLIC demo seed on a real network — its addresses are "
          "derivable by anyone and any funds sent to them are sweepable. This seed.enc was sealed from the "
          "demo seed (typically a regtest --passphrase datadir reused on a real network); use a real "
          "--seed-hex / mnemonic wallet, or pass --i-know-this-is-insecure to override.";
    return false;
  }
  const bool creation_state_before_unlock = datadir_in_creation_state(w);
  try {
    if (const auto dir = w.signing_installation(); !dir.empty())
      w.installation_device = register_wallet_device(dir, w.keys_dir, seed, w.net, mode);
    // Keep recovery pending before autoload can consume a peer checkpoint. The
    // ticket is already durable so a failed grant check can retry the same ID.
    if (mode == DeviceRegistration::Enrol && !w.recovered_path.empty())
      atomic_write(restore_pending_path(w), std::vector<uint8_t>{'1'});
    w.km_store =
        std::make_unique<specie::wallet::KeyManager>(specie::wallet::KeyManager::open(w.keys_dir, seed, w.account));
    w.set_vault_key(seed);
    const auto fp = w.vault_seed_fingerprint;
    sodium_memzero(seed.data(), seed.size());
    w.km_store->mlock_seed();
    w.km = w.km_store.get();
    const uint32_t first_index = w.km->active_index();
    const bool fresh_keygen = !w.km->has_root(first_index);
    build_bind_signer(w, first_index, mode == DeviceRegistration::Enrol);
    if (const std::string fp_path = seed_fp_path(w); !fp_path.empty()) {
      std::vector<uint8_t> old_fp;
      try {
        if (!read_file(fp_path, old_fp) || !std::equal(old_fp.begin(), old_fp.end(), fp.begin(), fp.end()))
          specie::wallet::atomic_write(fp_path, std::vector<uint8_t>(fp.begin(), fp.end()));
      } catch (...) {
      }
    }
    if (w.tracker) {
      const auto roots = w.km_store->all_roots();
      bool added = false;
      for (const auto& o : roots)
        added |= w.tracker->watch_owner(o);
      if (added && w.tracker->last_scanned() >= 0)
        w.tracker->rewind_scan();
      std::set<specie::wallet::OwnerRoot> keep(roots.begin(), roots.end());
      const size_t dropped = w.tracker->retain_owners(keep);
      if (dropped)
        wlog(LogLevel::Info,
             "unlock",
             "watch set reconciled: dropped " + std::to_string(dropped) +
                 " owner(s) not derivable from the seed (a tampered watch-only manifest?)");
    }
    w.km = w.km_store.get();
    bool created_here = false, planted_sentinel = false, replayed_sentinel = false;
    if (fresh_keygen) {
      std::vector<uint8_t> raw;
      if (specie::wallet::read_file(created_pending_path(w), raw) && !raw.empty()) {
        if (!marker_frame_read(raw, CRTD_MAGIC, marker_seed_for(w)))
          planted_sentinel = true;
        else if (!creation_state_before_unlock)
          replayed_sentinel = true;
        else
          created_here = true;
      }
    }
    if (created_here) {
      persist_origin_fresh(w, true, creation_state_before_unlock);
      std::error_code rec;
      std::filesystem::remove(created_pending_path(w), rec);
    }
    persist_watchonly(w);
    load_durable_state(w);
    if (fresh_keygen && !created_here && w.recovered_height < 0) {
      w.provenance_unknown = true;
      wlog(
          LogLevel::Info,
          "unlock",
          std::string("keys/keychain was regenerated with no ") +
              (planted_sentinel
                   ? "VALID creation record (a creation sentinel is present but does not verify under this seed — planted)"
               : replayed_sentinel
                   ? "USABLE creation record (an authentic creation record is present but the datadir is NOT in its creation state — a replay, or lifecycle evidence that could not be read)"
                   : "creation record") +
              " — provenance UNKNOWN (signing refused until a recovery scan re-establishes it)");
    }
  } catch (const std::exception& e) {
    sodium_memzero(seed.data(), seed.size());
    wallet_lock(w);
    w.used_coins.clear();
    err = e.what();
    if (!err.starts_with("SEED_NETWORK_MISMATCH:") && !err.starts_with("DEVICE_ENROLMENT_REQUIRED:") &&
        !err.starts_with("SIGNER_BUSY:") && !err.starts_with("SOLE_DEVICE_CONFLICT:"))
      err = "locked: a safety-critical state file failed its integrity check — " + err;
    return false;
  }
  note_wallet_activity();
  return true;
}

int lock_datadir(const std::string& datadir, std::string& err) {
  const int fd = ::open(datadir.c_str(), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
  if (fd < 0) {
    err = "cannot open datadir '" + datadir + "' for locking: " + std::strerror(errno);
    return -1;
  }
  if (::flock(fd, LOCK_EX | LOCK_NB) != 0) {
    err = "datadir '" + datadir +
          "' is already in use by another specie-walletd (could not acquire the "
          "exclusive lock on the datadir directory). Two processes on one datadir would REUSE one-time keys "
          "(key disclosure). Two DEVICES need enroldevice + disjoint ranges, never a shared datadir.";
    ::close(fd);
    return -1;
  }
  return fd;
}

void persist_watchonly(WalletContext& w) {
  if (!w.km || w.watchonly_path.empty())
    return;
  const std::vector<uint8_t> bytes = specie::wallet::serialize_manifest(w.km->export_manifest(w.net));
  try {
    specie::wallet::atomic_write(w.watchonly_path, bytes);
  } catch (const std::exception& e) {
    wlog(LogLevel::Info, "watchonly", std::string("persist failed (non-fatal): ") + e.what());
  }
}

size_t load_watchonly(WalletContext& w) {
  if (w.watchonly_path.empty() || !w.tracker)
    return 0;
  std::ifstream f(w.watchonly_path, std::ios::binary);
  if (!f)
    return 0;
  const std::vector<uint8_t> bytes((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
  auto m = specie::wallet::deserialize_manifest(bytes);
  if (!m) {
    wlog(LogLevel::Info,
         "watchonly",
         "watchonly.dat is malformed or contains a non-canonical owner root — refusing to load");
    return 0;
  }
  for (const auto& r : m->roots) {
    w.tracker->watch_owner(r.owner);
    if (r.index == m->active_index)
      w.pub_active_root = r.owner;
  }
  return m->roots.size();
}

void wallet_lock(WalletContext& w) {
  w.km = nullptr;
  w.km_store.reset();
  w.signer.reset();
  w.installation_device.reset();
  sodium_memzero(w.vault_key.data(), w.vault_key.size());
  w.vault_seed_fingerprint.fill(0);
  w.vault_key_ready = false;
}

void load_durable_state(WalletContext& w) {
  load_outbound(w);
  recover_paid_from_bindings(w);
  for (const auto& e : w.outbound) {
    const std::vector<unsigned char> ob = ParseHex(e.pay_owner), sb = ParseHex(e.pay_salt);
    if (ob.size() != 48 || sb.size() != 48)
      continue;
    specie::wallet::Hash c{};
    if (specie_commit(e.amount, ob.data(), sb.data(), c.data()) == SPECIE_SIG_VALID)
      w.paid_invoices.insert(c);
  }
  load_fence_applied(w);
  load_recovered(w);
  wlog(LogLevel::Info,
       "load",
       "durable state loaded: used=" + std::to_string(w.used_coins.size()) +
           " paid_invoices=" + std::to_string(w.paid_invoices.size()) +
           " vault_synced=" + (w.vault_synced ? "1" : "0") + " fence_applied=" + (w.restore_fence_applied ? "1" : "0") +
           " recovered_height=" + std::to_string(w.recovered_height) +
           (w.provenance_unknown ? " provenance=UNKNOWN" : ""));
}

void throw_if_passphrase_cooldown(const WalletContext& w) {
  const auto now = std::chrono::steady_clock::now();
  if (now < w.unlock_cooldown_until) {
    const auto secs = std::chrono::duration_cast<std::chrono::seconds>(w.unlock_cooldown_until - now).count();
    throw JSONRPCError(RPC_WALLET_PASSPHRASE_INCORRECT,
                       "too many failed unlock attempts — wait " + std::to_string(secs + 1) + "s before retrying");
  }
}
void note_passphrase_miss(WalletContext& w) {
  w.unlock_fails++;
  if (w.unlock_fails >= 3) {
    const long secs = std::min<long>(300, 1L << std::min<unsigned>(w.unlock_fails - 2, 9));
    w.unlock_cooldown_until = std::chrono::steady_clock::now() + std::chrono::seconds(secs);
  }
}
void note_passphrase_ok(WalletContext& w) {
  w.unlock_fails = 0;
  w.unlock_cooldown_until = {};
}

void RegisterWalletRpc(CRPCTable& t) {
  static const CRPCCommand commands[]{
      {"wallet", &getinfo},           {"wallet", &getaddress},       {"wallet", &getnewaddress},
      {"wallet", &rotateaddress},     {"wallet", &enroldevice},      {"wallet", &getbalance},
      {"wallet", &listcoins},         {"wallet", &createinvoice},    {"wallet", &send},
      {"wallet", &bridgelock},        {"wallet", &estimatefee},      {"wallet", &buildtx},
      {"wallet", &listmaturing},      {"wallet", &gethistory},       {"wallet", &getreceipt},
      {"wallet", &markbackupdone},    {"wallet", &noteactivity},     {"wallet", &consolidationstatus},
      {"wallet", &consolidate},       {"wallet", &sweepowner},       {"wallet", &decodeinvoice},
      {"wallet", &bumpfee},           {"wallet", &generatemnemonic}, {"wallet", &startkeygen},
      {"wallet", &keygenstatus},      {"wallet", &minetowallet},     {"wallet", &exportwatchonly},
      {"wallet", &generatetoaddress}, {"wallet", &walletunlock},     {"wallet", &walletlock},
      {"wallet", &walletreconcile},   {"wallet", &createwallet},     {"wallet", &importmnemonic},
      {"wallet", &exportmnemonic},    {"wallet", &rescan},           {"wallet", &rebroadcast},
      {"wallet", &listpending},       {"wallet", &vaultstatus},      {"wallet", &vaultexport},
      {"wallet", &vaultimport},       {"wallet", &vaultlocation},    {"wallet", &vaultsetlocation},
  };
  for (const auto& c : commands)
    t.appendCommand(c.name, &c);
}

}
