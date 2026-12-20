// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#include "bbox_harness.hpp"
#include "installation.hpp"
#include "wallet_vault_store.hpp"
#include "specie/wallet/bip39.h"
#include <future>
#include <latch>
#include <sys/wait.h>

struct RecoveryChain : FakeChain {
  bool synced = true;
  OwnerRoot owner{};
  bool node_network_synced() override { return synced; }
  WBlock get_block(uint64_t height) override {
    auto block = FakeChain::get_block(height);
    WTx tx;
    if (height == 5 || height == 210)
      tx.outputs.push_back({50'000'000, owner, mksalt(uint8_t(height)), 1});
    if (height == 6) {
      Hash spent{};
      specie_commit(50'000'000, owner.data(), mksalt(5).data(), spent.data());
      tx.inputs.push_back({spent, owner, 7, 1});
    }
    block.txs.push_back(tx);
    return block;
  }
};

static void check_reclaim(const sfs::path& base, const std::string& phrase, Rpc& rpc, bool shared) {
  RecoveryChain chain;
  const auto installation = base / "installation";
  Device first, moved, replacement;
  first.setup("sole signer", base / "old", bip39_to_seed(phrase), chain, rpc, "");
  first.ctx.installation_dir = installation;
  Check(first.unlock(), "open the sole signer before moving it");
  if (!first.ctx.km)
    return;
  chain.owner = first.ctx.km->active_root();
  std::string error;
  auto restore = [&](Device& d, bool sole) {
    UniValue params(UniValue::VARR);
    params.push_back(phrase);
    params.push_back("a long replacement passphrase");
    params.push_back(false);
    params.push_back(sole);
    const auto result = rpc.call(d.ctx, "importmnemonic", std::move(params), error);
    return result.isObject() && result["restored"].get_bool();
  };
  if (shared) {
    const auto folder = base / "backups";
    sfs::create_directory(folder);
    UniValue params(UniValue::VARR);
    params.push_back(folder.string());
    params.push_back(PASS);
    rpc.call(first.ctx, "vaultsetlocation", std::move(params), error);
    Check(error.empty() && sfs::equivalent(sfs::path(first.ctx.vault_path).parent_path(), folder),
          "configure a writer-specific backup before moving the sole signer");
  }
  const auto previous_replica = first.ctx.vault_path;
  const Path pred_leaf{0, 0, 99};
  if (shared) {
    // High #4 regression: put a newer binding exclusively in the predecessor's configured backup.
    std::vector<uint8_t> raw;
    Check(read_file(previous_replica, raw), "read predecessor backup in configured folder");
    auto pred_vault = Vault::open(first.ctx.vault_key, first.ctx.vault_scope(), raw);
    Check(pred_vault.has_value(), "open predecessor backup in configured folder");
    if (pred_vault) {
      Binding extra;
      extra.dig = mksalt(99);
      pred_vault->bindings.emplace(pred_leaf, extra);
      atomic_write(previous_replica, Vault::seal(first.ctx.vault_key, first.ctx.vault_scope(), *pred_vault));
    }
  }
  const auto path = base / "moved";
  sfs::rename(first.dir, path);
  moved.reopen("moved", path, chain, rpc, "");
  moved.ctx.installation_dir = installation;
  Check(!restore(moved, true) && error.starts_with("SIGNER_BUSY"), "an open signer blocks a concurrent reclaim");
  first.lock();
  Check(!restore(moved, false) && error.starts_with("DEVICE_TRANSFER_REQUIRED"), "a move requires explicit consent");
  const auto candidate = moved.ctx.device_id;
  const auto ticket = (path / "keys" / "device.ticket").string();
  std::vector<uint8_t> before_scan, after_scan;
  Check(read_file(ticket, before_scan), "keep a backup of the pending ticket");
  chain.synced = false;
  Check(!restore(moved, true) && error.starts_with("NODE_NOT_SYNCED") && !moved.ctx.signer,
        "a failed scan leaves the candidate locked");
  Check(!specie::walletd::wallet_unlock(moved.ctx, PASS, error) && error.starts_with("DEVICE_TRANSFER_REQUIRED"),
        "ordinary unlock still refuses after an interrupted reclaim");
  chain.synced = true;
  const bool reclaimed = restore(moved, true);
  Check(reclaimed, "reclaim the moved wallet through importmnemonic: " + error);
  if (!reclaimed)
    return;
  if (shared)
    Check(previous_replica != moved.ctx.vault_path && sfs::exists(previous_replica) &&
              sfs::exists(moved.ctx.vault_path) && moved.ctx.signer->is_bound(pred_leaf) == mksalt(99),
          "reclaim reconciles the predecessor's configured backup and publishes one for the new ticket");
  Check(moved.ctx.installation_device->id == candidate && moved.ctx.installation_device->primary &&
            moved.ctx.restore_fence_applied && !moved.ctx.vault_synced && moved.ctx.recovered_height == 199,
        "the verified scan promotes the new ticket and starts the Tier-2 recovery window");
  moved.lock();
  Check(read_file(ticket, after_scan), "keep the completed recovery ticket");
  atomic_write(ticket, before_scan);
  Check(!specie::walletd::wallet_unlock(moved.ctx, "a long replacement passphrase", error) &&
            error.starts_with("DEVICE_TRANSFER_REQUIRED"),
        "a pre-scan backup at the same path cannot use the reclaim");
  atomic_write(ticket, after_scan);
  Check(specie::walletd::wallet_unlock(moved.ctx, "a long replacement passphrase", error) &&
            moved.ctx.signer->next_leaf_for(0, 0) >= tier2_restore_leaf_fence(8),
        "the recovered signing floor survives restart");
  chain.count = 225;
  const bool paid = moved.pay(error);
  Check(paid && chain.broadcasts == 1, "sign and broadcast a post-recovery payment: " + error);
  moved.lock();
  sfs::create_directories(base / "replacement" / "keys");
  replacement.reopen("fresh directory", base / "replacement", chain, rpc, "");
  replacement.ctx.installation_dir = installation;
  Check(restore(replacement, true), "a sole mnemonic holder can also reclaim into an empty directory: " + error);
  Check(!specie::walletd::wallet_unlock(moved.ctx, "a long replacement passphrase", error) &&
            error.starts_with("DEVICE_TRANSFER_REQUIRED") && !moved.ctx.signer,
        "the former primary cannot unlock with its old local grants");
  replacement.lock();
}

static void check_legacy_partial_grant(const sfs::path& dir, const std::string& phrase, Rpc& rpc) {
  RecoveryChain chain;
  Device primary;
  primary.setup("legacy primary", dir, bip39_to_seed(phrase), chain, rpc, "");
  primary.ctx.installation_dir = dir.parent_path() / "legacy-installation";
  if (!primary.unlock())
    return;
  chain.owner = primary.ctx.km->active_root();
  chain.count = 225;
  // High #3 regression: a nested legacy foreign grant leaves usable_ranges empty on ordinary send.
  primary.ctx.ranges.push_back(RangeRecord{"legacy-peer", 0, LeafRange{48000, 49152}});
  specie::walletd::save_range_assignment(primary.ctx, false);
  primary.restart();
  std::string err;
  Check(!primary.pay(err) && err.find("leaf range") != std::string::npos,
        "an ordinary primary carrying a nested legacy foreign grant cannot sign fresh payments");
  primary.lock();
}

static void check_staged_restore(const sfs::path& dir, const std::string& phrase, Rpc& rpc) {
  FakeChain chain;
  Device wallet;
  sfs::create_directories(dir / "keys");
  wallet.reopen("staged wallet", dir, chain, rpc, "");
  wallet.ctx.installation_dir = dir.parent_path() / "staged-installation";
  const auto stage = (dir / "handoff.stage").string();
  const std::vector<uint8_t> saved{1, 2, 3};
  atomic_write(stage, saved);
  Check(datadir_has_history(wallet.ctx) && !datadir_in_creation_state(wallet.ctx),
        "a staged handoff alone counts as wallet history");
  std::string error;
  UniValue args(UniValue::VARR);
  args.push_back(PASS);
  Check(rpc.call(wallet.ctx, "createwallet", args, error).isNull() && error.find("staged") != std::string::npos &&
            !sfs::exists(wallet.ctx.seed_path),
        "creation preserves the staged wallet");
  auto restore = [&](bool overwrite) {
    UniValue params(UniValue::VARR);
    params.push_back(phrase);
    params.push_back(PASS);
    params.push_back(overwrite);
    params.push_back(true);
    return rpc.call(wallet.ctx, "importmnemonic", std::move(params), error).isObject();
  };
  std::vector<uint8_t> after;
  Check(!restore(false) && error.starts_with("IMPORT_OVERWRITE_NOT_ARMED") && read_file(stage, after) && after == saved,
        "an unarmed import preserves the staged bytes");
  if (!restore(true)) {
    Check(false, "explicit replacement of a staged wallet: " + error);
    return;
  }
  Check(!sfs::exists(stage), "replacing the wallet removes its old staged handoff");
  wallet.lock();
  atomic_write(stage, saved);
  Check(restore(false) && read_file(stage, after) && after == saved, "matched same-seed import preserves the stage");
  wallet.lock();
}

static void check_partial_restore(const sfs::path& dir, const std::string& phrase, Rpc& rpc) {
  FakeChain chain;
  Device wallet;
  const auto seed = bip39_to_seed(phrase);
  wallet.setup("partial wallet", dir, seed, chain, rpc, "");
  wallet.ctx.installation_dir = dir.parent_path() / "partial-installation";
  sfs::remove(specie::walletd::created_pending_path(wallet.ctx));
  const auto seed_for = [&](const Path& p) {
    Seed path_seed{};
    specie_derive_seed(seed.data(), 0, p.change, p.index, path_seed.data());
    return path_seed;
  };
  HighWater floor;
  floor.raise(0, 0, 321);
  const auto record = highwater_serialize(floor, seed_for);
  atomic_write(wallet.ctx.highwater_path, record);
  std::string error;
  auto restore = [&](const std::string& words, bool overwrite, bool sole) {
    UniValue params(UniValue::VARR);
    params.push_back(words);
    params.push_back(PASS);
    params.push_back(overwrite);
    params.push_back(sole);
    return rpc.call(wallet.ctx, "importmnemonic", std::move(params), error).isObject();
  };
  // Only the high-water file ties these signing records to the phrase.
  std::vector<uint8_t> after;
  Check(!restore(bip39_generate(128), false, true) && error.starts_with("IMPORT_OVERWRITE_NOT_ARMED") &&
            read_file(wallet.ctx.highwater_path, after) && after == record,
        "a foreign phrase still needs overwrite consent and leaves the floor intact");
  const auto sealed = wallet.ctx.seed_path;
  const auto saved = dir / "saved-seed";
  sfs::rename(sealed, saved);
  Check(!restore(phrase, false, false) && error.starts_with("SECOND_DEVICE_UNCONFIRMED") &&
            read_file(wallet.ctx.highwater_path, after) && after == record,
        "an orphaned authenticated floor needs sole-device consent without requesting a wipe");
  const auto foreign = bip39_generate(128);
  // The floor verifies first. The backup marker is genuine but belongs to another wallet.
  std::vector<uint8_t> marker;
  Check(specie::walletd::declare_backup_pending(wallet.ctx, bip39_to_seed(foreign), error) &&
            read_file(wallet.ctx.backup_pending_path, marker) && !restore(phrase, true, true) &&
            error.starts_with("RESTORE_STATE_CONFLICT") && !sfs::exists(sealed) &&
            read_file(wallet.ctx.highwater_path, after) && after == record &&
            read_file(wallet.ctx.backup_pending_path, after) && after == marker,
        "mixed local records block import even without a sealed seed and with overwrite consent");
  sfs::remove(wallet.ctx.backup_pending_path);
  std::vector<uint8_t> other{'M'};
  other.insert(other.end(), foreign.begin(), foreign.end());
  at_rest_write(sealed, PASS, other);
  std::vector<uint8_t> before;
  Check(read_file(sealed, before) && !restore(phrase, true, true) && error.starts_with("RESTORE_STATE_CONFLICT") &&
            read_file(sealed, after) && before == after && read_file(wallet.ctx.highwater_path, after) &&
            after == record,
        "overwrite consent cannot discard mixed authenticated state");
  sfs::rename(saved, sealed);
  auto damaged_floor = record;
  damaged_floor.back() ^= 1;
  atomic_write(wallet.ctx.highwater_path, damaged_floor);
  Check(read_file(sealed, before) && !restore(phrase, true, true) && error.starts_with("RESTORE_STATE_CONFLICT") &&
            read_file(sealed, after) && after == before && read_file(wallet.ctx.highwater_path, after) &&
            after == damaged_floor && !sfs::exists(specie::walletd::restore_pending_path(wallet.ctx)),
        "a matching sealed seed and a damaged floor block import before recovery starts");
  atomic_write(wallet.ctx.highwater_path, record);
  Check(!restore(phrase, false, false) && error.starts_with("SECOND_DEVICE_UNCONFIRMED"),
        "a matching sealed seed and a floor cannot bootstrap a new signer without consent");
  const bool restored = restore(phrase, false, true);
  Check(restored && wallet.ctx.highwater.high_water_for(0, 0) >= 321,
        "same-seed import retains the authenticated floor with no fingerprint or bindings: " + error);
  if (restored) {
    wallet.restart();
    Check(wallet.ctx.signer && wallet.ctx.highwater.high_water_for(0, 0) >= 321,
          "the recovered signing floor survives a cold unlock");
    wallet.lock();
  }
}

static void check_passive_backup_refused_as_enrolment(const sfs::path& base, const std::string& phrase, Rpc& rpc) {
  FakeChain chain;
  Device first, peer;
  first.setup("first", base / "first", bip39_to_seed(phrase), chain, rpc, "");
  first.ctx.installation_dir = base / "first-installation";
  if (!first.unlock()) {
    Check(false, "open the existing signer");
    return;
  }
  const auto dir = base / "peer";
  sfs::create_directories(dir / "keys");
  peer.reopen("peer", dir, chain, rpc, "");
  peer.ctx.installation_dir = base / "peer-installation";
  std::string error;
  auto restore = [&](Device& d) {
    UniValue p(UniValue::VARR);
    p.push_back(phrase);
    p.push_back(PASS);
    return rpc.call(d.ctx, "importmnemonic", std::move(p), error).isObject();
  };
  const auto backup = first.own_blob();
  atomic_write(peer.ctx.vault_path, backup);
  Check(!restore(peer) && error.starts_with("SECOND_DEVICE_UNCONFIRMED") && !peer.ctx.signer &&
            !sfs::exists(peer.ctx.seed_path) && peer.own_blob() == backup,
        "a passive backup in a fresh directory cannot bootstrap a second signer without consent");

  // A genuine incoming backup cannot bypass overwrite consent for another sealed wallet.
  Device other;
  other.setup("different wallet", base / "other", bip39_to_seed(phrase, "other"), chain, rpc, "");
  other.ctx.installation_dir = base / "other-installation";
  atomic_write(other.ctx.vault_path, backup);
  std::vector<uint8_t> before, after;
  Check(read_file(other.ctx.seed_path, before) && !restore(other) && error.starts_with("IMPORT_OVERWRITE_NOT_ARMED") &&
            read_file(other.ctx.seed_path, after) && before == after && other.own_blob() == backup,
        "the staged backup cannot bypass replacement consent for another sealed wallet");
  first.lock();
}

int main() {
  const auto base = sfs::temp_directory_path() / ("wallet-installation-" + std::to_string(getpid()));
  sfs::create_directories(base);
  const auto installation = base / "installation";
  const std::string phrase =
      "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
  const auto seed = bip39_to_seed(phrase);
  FakeChain chain;
  Rpc rpc;
  check_staged_restore(base / "staged", phrase, rpc);
  check_partial_restore(base / "partial", phrase, rpc);
  check_legacy_partial_grant(base / "legacy-grant", phrase, rpc);
  check_passive_backup_refused_as_enrolment(base / "phrase-enrolment", phrase, rpc);
  check_reclaim(base / "reclaim", phrase, rpc, false);
  check_reclaim(base / "shared-reclaim", phrase, rpc, true);
  Device original;
  original.setup("original", base / "original", seed, chain, rpc, "");
  original.ctx.installation_dir = installation;
  if (!original.unlock())
    return 1;
  const auto original_id = original.ctx.device_id;
  original.restart();
  Check(original.ctx.device_id == original_id && original.own_records(0) == 1,
        "the original keeps its grants on restart");

  Device second;
  second.setup("second network", base / "other", seed, chain, rpc, "", 7);
  second.ctx.installation_dir = installation;
  second.ctx.net = Network::Testnet;
  std::string error;
  Check(!specie::walletd::wallet_unlock(second.ctx, PASS, error) && !second.ctx.signer &&
            error.find("SEED_NETWORK_MISMATCH") != std::string::npos && !sfs::exists(second.dir / "keys" / "keychain"),
        "another datadir and account cannot open the same seed on a second network");
  std::vector<uint8_t> before, after;
  read_file(second.ctx.seed_path, before);
  Check(!specie::walletd::restore_from_mnemonic(second.ctx, phrase, PASS, error, true, true) &&
            error.find("SEED_NETWORK_MISMATCH") != std::string::npos && read_file(second.ctx.seed_path, after) &&
            before == after,
        "overwrite and sole-device confirmation cannot bypass the reservation or replace the sealed seed");

  second.ctx.net = Network::Regtest;
  Check(!specie::walletd::wallet_unlock(second.ctx, PASS, error) && !second.ctx.signer &&
            error.find("DEVICE_TRANSFER_REQUIRED") != std::string::npos,
        "an empty second directory on the same installation cannot claim another whole-tree signer");

  original.lock();
  const auto copy = base / "copy";
  sfs::copy(original.dir, copy, sfs::copy_options::recursive);
  Device clone;
  clone.reopen("copy", copy, chain, rpc, "");
  clone.ctx.installation_dir = installation;
  Check(!specie::walletd::wallet_unlock(clone.ctx, PASS, error) && !clone.ctx.signer &&
            error.find("DEVICE_TRANSFER_REQUIRED") != std::string::npos,
        "a complete same-host copy is refused");
  const auto new_id = clone.ctx.device_id;
  Check(new_id != original_id && new_id.size() == 32 && error.find(new_id) != std::string::npos,
        "the refusal reports the copy's new installation ID");
  Check(!specie::walletd::wallet_unlock(clone.ctx, PASS, error) && error.find(new_id) != std::string::npos,
        "retrying the copied directory keeps reporting the same ID and stays refused");

  // A foreign range claim in the backup blocks sole-device reclaim.
  if (!original.unlock())
    return 1;
  auto foreign_vault = Vault::open(original.ctx.vault_key, original.ctx.vault_scope(), original.own_blob());
  if (!foreign_vault) {
    Check(false, "open original backup for foreign-grant reclaim check");
    return 1;
  }
  foreign_vault->ranges.push_back(
      RangeRecord{"foreign-peer", 0, LeafRange{SWEEP_LEAF_BEGIN - 2048, DISASTER_LEAF_BEGIN}});
  atomic_write(clone.ctx.vault_path, Vault::seal(original.ctx.vault_key, original.ctx.vault_scope(), *foreign_vault));
  original.lock();
  Check(!specie::walletd::restore_from_mnemonic(clone.ctx, phrase, PASS, error, false, true) &&
            error.starts_with("SOLE_DEVICE_CONFLICT") && !clone.ctx.signer,
        "known grants to multiple devices rule out a sole-device reclaim");
  Check(original.unlock(), "a refused reclaim preserves the existing primary");
  original.lock();
  clone.ctx.installation_dir = base / "other-installation";
  Check(!specie::walletd::wallet_unlock(clone.ctx, PASS, error) && !clone.ctx.signer &&
            error.find("DEVICE_TRANSFER_REQUIRED") != std::string::npos && clone.ctx.device_id != new_id,
        "a copy on another installation is refused even at the same path");
  atomic_write((clone.dir / "keys" / "device.ticket").string(), {0});
  Check(!specie::walletd::wallet_unlock(clone.ctx, PASS, error) && !clone.ctx.signer &&
            error.find("unauthenticated") != std::string::npos,
        "a damaged registration is refused");

  // Both CLI signing paths must consult the same registry as RPC unlock/import.
  const auto cli_seed = bip39_to_seed(phrase, "cli fixture");
  specie::walletd::reserve_wallet_network(installation, cli_seed, Network::Testnet);
  const auto seed_arg = "--seed-hex=" + hex(std::vector<uint8_t>(cli_seed.begin(), cli_seed.end()));
  for (const bool sealed : {false, true}) {
    const auto dir = base / (sealed ? "cli-sealed" : "cli-raw");
    const auto arg = "--datadir=" + dir.string();
    const auto log = base / "cli.log";
    const auto pid = fork();
    if (pid < 0)
      return 1;
    if (pid == 0) {
      alarm(15);
      setenv("SPECIE_FIXTURE_INSTALLATION", installation.c_str(), 1);
      if (!std::freopen(log.c_str(), "w", stdout) || dup2(fileno(stdout), STDERR_FILENO) < 0)
        _exit(126);
      execl(SPECIE_WALLETD_BIN,
            SPECIE_WALLETD_BIN,
            arg.c_str(),
            "--chain=regtest",
            seed_arg.c_str(),
            sealed ? "--passphrase=test-only" : nullptr,
            static_cast<char*>(nullptr));
      _exit(127);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0)
      if (errno != EINTR)
        return 1;
    std::vector<uint8_t> log_bytes;
    Check(WIFEXITED(status) && WEXITSTATUS(status) == 1 && read_file(log.string(), log_bytes) &&
              std::string(log_bytes.begin(), log_bytes.end()).find("SEED_NETWORK_MISMATCH") != std::string::npos &&
              !sfs::exists(dir / "keys" / "keychain") && !sfs::exists(dir / "seed.enc"),
          "daemon boot refuses the other network before generating a signing tree or sealing a seed");
  }

  std::latch ready(2);
  auto race = [&](Network net) {
    ready.arrive_and_wait();
    try {
      specie::walletd::reserve_wallet_network(base / "race", seed, net);
      return true;
    } catch (const std::runtime_error& e) {
      if (std::string(e.what()).find("SEED_NETWORK_MISMATCH") == std::string::npos)
        throw;
      return false;
    }
  };
  auto one = std::async(std::launch::async, race, Network::Mainnet);
  auto two = std::async(std::launch::async, race, Network::Regtest);
  Check(one.get() != two.get(), "concurrent first claims admit exactly one network");
  original.lock();
  sfs::remove_all(base);
  return g_fail ? 1 : 0;
}
