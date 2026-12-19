// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// A destination can prepare and restart without opening a signing wallet.
#include "bbox_harness.hpp"
#include "wallet_scan.hpp"
#include "installation.hpp"
#include "installation_record.hpp"
#include "wallet_enrollment.hpp"
#include "wallet_unlock.hpp"
#include "specie/wallet/wallet_mac.h"
#include "handoff_request.hpp"
#include "specie/wallet/bip39.h"

using namespace specie::walletd;

static UniValue prepare(Device& device, const std::string& phrase, std::string& error) {
  UniValue params(UniValue::VARR);
  params.push_back(phrase);
  params.push_back(PASS);
  params.push_back(false);
  params.push_back(false);
  params.push_back(true);
  return device.rpc->call(device.ctx, "importmnemonic", std::move(params), error);
}

static void check_receiver(const sfs::path& base, Rpc& rpc) {
  const auto phrase = bip39_generate(128);
  const auto seed = bip39_to_seed(phrase);
  constexpr uint32_t account = 0x102;
  FakeChain chain;
  auto open_context = [&](Device& d, const sfs::path& dir, const sfs::path& registry) {
    sfs::create_directories(dir / "keys");
    d.reopen("destination", dir, chain, rpc, "");
    d.ctx.installation_dir = registry;
    d.ctx.account = account;
  };
  const auto dir = base / "destination";
  const auto registry = base / "registry";
  Device d;
  open_context(d, dir, registry);
  std::string error;
  d.ctx.vault_path = (base / "alternate.bin").string();
  Check(prepare(d, phrase, error).isNull() && error.starts_with("HANDOFF_VAULT_LOCATION") &&
            !sfs::exists(dir / "keys/device.ticket"),
        "preparation refuses a non-local vault selection before issuing a ticket");
  d.ctx.vault_path.clear();
  const auto local_vault = dir / "vault.bin";
  atomic_write(local_vault.string(), {1});
  Check(prepare(d, phrase, error).isNull() && error.starts_with("HANDOFF_DESTINATION_IN_USE") &&
            !sfs::exists(d.ctx.seed_path),
        "an implicit vault path still protects an existing local backup");
  sfs::remove(local_vault);
  const auto first = prepare(d, phrase, error);
  if (!first.isObject()) {
    Check(false, "prepare a fresh installation: " + error);
    return;
  }
  if (!first["receiver_request"].isStr()) {
    Check(false, "receiver preparation returns an authenticated request");
    return;
  }
  const auto request = first["receiver_request"].get_str();
  const auto id = first["destination_id"].get_str();
  Check(id.size() == 32 && first["status"].get_str() == "awaiting_handoff" && !d.ctx.signer && !d.ctx.km &&
            sfs::exists(dir / "seed.enc") && !sfs::exists(dir / "keys/tree0"),
        "the sealed receiver has an identity and no signing tree");
  Device restarted;
  open_context(restarted, dir, registry);
  const auto again = prepare(restarted, phrase, error);
  Check(error.empty() && again.isObject() && again["destination_id"].get_str() == id &&
            again["receiver_request"].isStr() && again["receiver_request"].get_str() == request &&
            again["account"].getInt<int64_t>() == account,
        "a fresh process returns the original receiver");
  Check(!wallet_unlock(restarted.ctx, PASS, error) && error.starts_with("HANDOFF_AWAITING_ACTIVATION") &&
            !restarted.ctx.signer,
        "ordinary unlock refuses a prepared receiver");
  auto unlock_error = [&](const std::string& passphrase) {
    JSONRPCRequest req;
    req.strMethod = "walletunlock";
    req.context = std::any(&restarted.ctx);
    req.params = UniValue(UniValue::VARR);
    req.params.push_back(passphrase);
    try {
      (void)rpc.table.execute(req);
    } catch (const UniValue& e) {
      return e["code"].getInt<int>();
    }
    return 0;
  };
  for (int attempt = 0; attempt < 3; ++attempt)
    Check(unlock_error(PASS) == RPC_WALLET_ERROR && restarted.ctx.unlock_fails == 0,
          "waiting for activation reports a wallet refusal without charging a passphrase attempt");
  Check(unlock_error("wrong passphrase") == RPC_WALLET_PASSPHRASE_INCORRECT && restarted.ctx.unlock_fails == 1,
        "an incorrect passphrase on the same receiver still counts");
  Check(installation_refuses_unlock("SOLE_DEVICE_CONFLICT: recorded device grants require enrolment"),
        "a sole-device conflict has the same unlock error policy");
  std::vector<uint8_t> original;
  Check(read_file(restarted.ctx.seed_path, original), "read the sealed receiver before retry");
  Check(!restore_from_mnemonic(restarted.ctx, phrase, PASS, error, false, true) &&
            error.starts_with("HANDOFF_AWAITING_ACTIVATION"),
        "sole-device reclaim cannot promote the prepared receiver");
  const auto copy = base / "copy";
  sfs::copy(dir, copy, sfs::copy_options::recursive);
  Device copied;
  open_context(copied, copy, base / "other-registry");
  Check(!wallet_unlock(copied.ctx, PASS, error) && error.starts_with("HANDOFF_AWAITING_ACTIVATION") &&
            !copied.ctx.signer,
        "a copied receiving ticket blocks ordinary unlock on another installation");
  Check(!restore_from_mnemonic(copied.ctx, phrase, "different passphrase", error, true, true) &&
            error.starts_with("HANDOFF_AWAITING_ACTIVATION") && !copied.ctx.signer,
        "overwrite plus reclaim cannot erase a copied receiver ticket");
  std::vector<uint8_t> after;
  Check(read_file(copied.ctx.seed_path, after) && original == after, "a refused restore preserves the sealed phrase");
  Check(!prepare(copied, phrase, error).isObject() && error.find("HANDOFF_DESTINATION_") != std::string::npos,
        "a copied directory cannot claim the original destination");
  for (bool reserve : {true, false}) {
    const auto fresh_registry = base / (reserve ? "reserve-registry" : "register-registry");
    bool refused = false;
    try {
      if (reserve)
        reserve_wallet_network(fresh_registry, seed, Network::Regtest, copy / "keys");
      else
        (void)register_wallet_device(fresh_registry, copy / "keys", seed, Network::Regtest, account);
    } catch (const std::runtime_error& e) {
      refused = std::string(e.what()).starts_with("HANDOFF_AWAITING_ACTIVATION:");
    }
    Check(refused && sfs::is_empty(fresh_registry), "a copied receiver ticket cannot create a seed registry record");
  }
  sfs::remove(copy / "keys/device.ticket");
  Check(!wallet_unlock(copied.ctx, PASS, error) && error.starts_with("HANDOFF_AWAITING_ACTIVATION") &&
            !copied.ctx.signer,
        "the sealed seed alone remains a receiver on another installation");
  Check(!restore_from_mnemonic(copied.ctx, phrase, PASS, error, true, true) &&
            error.starts_with("HANDOFF_AWAITING_ACTIVATION"),
        "ordinary re-import recognizes a sealed receiver without its ticket");
  Device third;
  open_context(third, base / "third", registry);
  Check(!prepare(third, phrase, error).isObject() && !sfs::exists(third.ctx.seed_path),
        "a second directory cannot replace a prepared destination");
  sfs::remove(dir / "seed.enc");
  // The ticket is durable before seed.enc. A competing create must not seal a
  // different mnemonic during this gap or disturb the retryable receiver.
  UniValue create(UniValue::VARR);
  create.push_back(PASS);
  create.push_back(int64_t(12));
  Check(!rpc.call(restarted.ctx, "createwallet", create, error).isObject() && !error.empty() &&
            !sfs::exists(restarted.ctx.seed_path) && !sfs::exists(restarted.ctx.backup_pending_path) &&
            !sfs::exists(created_pending_path(restarted.ctx)),
        "new wallet creation preserves an interrupted handoff before writing any seed or markers");
  const auto repaired = prepare(restarted, phrase, error);
  Check(repaired.isObject() && repaired["destination_id"].get_str() == id,
        "the receiving wallet can still complete preparation with the original identity");
  sfs::remove(dir / "seed.enc");
  sfs::remove(dir / "keys/device.ticket");
  const auto interrupted = prepare(restarted, phrase, error);
  Check(error.empty() && interrupted.isObject() && interrupted["destination_id"].get_str() == id &&
            sfs::exists(restarted.ctx.seed_path),
        "retry after reserving the identity restores the same ticket and sealed phrase");
  Device source;
  source.setup("original", base / "source", seed, chain, rpc, "", account);
  source.ctx.installation_dir = registry;
  Check(!wallet_unlock(source.ctx, PASS, error) && error.starts_with("HANDOFF_AWAITING_ACTIVATION:") &&
            !source.ctx.signer,
        "an awaiting registry preserves its activation status on ordinary unlock");
  source.ctx.installation_dir = base / "source-registry";
  if (!source.unlock()) {
    Check(false, "the original remains independently active");
    return;
  }
  auto preview = [&](const std::string& destination, std::optional<std::string> supplied = std::nullopt) {
    UniValue params(UniValue::VARR);
    params.push_back(destination);
    if (supplied)
      params.push_back(*supplied);
    return rpc.call(source.ctx, "previewhandoff", params, error);
  };
  const auto source_id = source.ctx.installation_device->id;
  const auto source_backup = source.own_blob();
  const auto before = source.ctx.signer->next_leaf_for(0, 0);
  const auto verified = preview(id, request);
  Check(verified.isObject() && verified["receiver_verified"].isBool() && verified["receiver_verified"].get_bool() &&
            verified["destination_id"].get_str() == id && verified["account"].getInt<int64_t>() == account,
        "an authenticated request matches the receiver selected on the source");
  std::string other_id = id;
  other_id.front() = other_id.front() == 'a' ? 'b' : 'a';
  Check(!preview(other_id, request).isObject() && error.find("HANDOFF_DESTINATION_INVALID") != std::string::npos,
        "a valid receiver request cannot be used for a different selected destination");
  auto changed = request;
  changed.back() = changed.back() == '0' ? '1' : '0';
  auto other_seed = seed;
  other_seed[0] ^= 1;
  for (const auto& invalid : {changed,
                              request.substr(2),
                              request + "00",
                              std::string{},
                              make_handoff_request(other_seed, Network::Regtest, account, id),
                              make_handoff_request(seed, Network::Testnet, account, id),
                              make_handoff_request(seed, Network::Regtest, account + 256, id)}) {
    Check(!preview(id, invalid).isObject() && error.find("HANDOFF_DESTINATION_INVALID") != std::string::npos,
          "an invalid or differently scoped receiver request is refused");
  }
  Check(!preview(source_id).isObject() && error.find("HANDOFF_DESTINATION_INVALID") != std::string::npos,
        "a normal handoff requires a separate destination");
  const auto peer_dir = base / "second-account";
  sfs::create_directories(peer_dir / "keys");
  {
    auto peer =
        register_wallet_device(source.ctx.installation_dir, peer_dir / "keys", seed, Network::Regtest, account + 1);
    Check(!preview(id, request).isObject() && error.find("SIGNER_BUSY") != std::string::npos && source.ctx.signer,
          "another open account on the seed prevents exclusive source inspection");
  }
  const auto review = preview(id);
  Check(review.isObject() && review["receiver_verified"].isBool() && !review["receiver_verified"].get_bool() &&
            review["source_id"].get_str() == source_id && review["destination_id"].get_str() == id &&
            review["network"].get_str() == "regtest" && review["receive_addresses"].getInt<int64_t>() == 1 &&
            source.ctx.signer->next_leaf_for(0, 0) == before && source.own_blob() == source_backup,
        "an exclusive source preview leaves its backup and signing state untouched");
  const auto keychain_path = (sfs::path(source.ctx.keys_dir) / "keychain").string();
  std::vector<uint8_t> earlier_keychain;
  Check(read_file(keychain_path, earlier_keychain), "read the original address inventory");
  source.ctx.km->generate(1);
  source.ctx.km->generate_change(0);
  source.ctx.km->apply_leaf_fence(0, 1, 7);
  auto highwater = source.ctx.highwater;
  highwater.raise(1, 0, 11);
  checkpoint_highwater(source.ctx, highwater);
  const auto change_tree = sfs::path(source.ctx.keys_dir) / "tree1";
  const bool had_tree = sfs::exists(change_tree);
  source.ctx.signer->adopt_bindings({{Path{0, 0, 12}, Binding{}}});
  const auto floor_review = preview(id);
  Check(floor_review.isObject() && floor_review["address_floors"].isArray() &&
            floor_review["address_floors"].size() == 3 &&
            floor_review["address_floors"][0]["cursor_floor"].getInt<int64_t>() == 13 &&
            floor_review["address_floors"][1]["branch"].getInt<int64_t>() == 0 &&
            floor_review["address_floors"][1]["index"].getInt<int64_t>() == 1 &&
            floor_review["address_floors"][1]["cursor_floor"].getInt<int64_t>() == 7 &&
            floor_review["address_floors"][2]["branch"].getInt<int64_t>() == 1 &&
            floor_review["address_floors"][2]["index"].getInt<int64_t>() == 0 &&
            floor_review["address_floors"][2]["cursor_floor"].getInt<int64_t>() == 11 &&
            sfs::exists(change_tree) == had_tree,
        "review retains the inactive receive cursor and change high water without creating a change tree");
  const auto tree = sfs::path(source.ctx.keys_dir) / "tree0_1";
  sfs::rename(tree, tree.string() + ".saved");
  Check(!preview(id).isObject() && error.find("HANDOFF_SOURCE_INCOMPLETE") != std::string::npos,
        "an already loaded cursor cannot conceal loss of its durable file during handoff review");
  sfs::rename(tree.string() + ".saved", tree);
  std::vector<uint8_t> current_keychain;
  Check(read_file(keychain_path, current_keychain), "read the expanded address inventory");
  atomic_write(keychain_path, earlier_keychain);
  Check(!preview(id).isObject() && error.find("HANDOFF_SOURCE_INCOMPLETE") != std::string::npos,
        "an older authenticated keychain cannot hide the inactive receive or change address");
  atomic_write(keychain_path, current_keychain);
  for (const auto& file : {source.ctx.highwater_path, source.ctx.binding_path, keychain_path}) {
    sfs::rename(file, file + ".saved");
    Check(!preview(id).isObject() && error.find("HANDOFF_SOURCE_INCOMPLETE") != std::string::npos && !sfs::exists(file),
          "preview requires the saved address and signing records and cannot recreate a missing file");
    sfs::rename(file + ".saved", file);
  }
  WInput observed;
  observed.owner = source.ctx.km->root(1);
  observed.leaf_index = 18;
  WTx spend;
  spend.inputs.push_back(observed);
  WBlock block;
  block.height = 1;
  block.txs.push_back(spend);
  source.tracker.watch_owner(observed.owner);
  source.tracker.process_block(block);
  const auto with_spend = preview(id);
  Check(with_spend.isObject() && with_spend["address_floors"].isArray() &&
            with_spend["address_floors"][1]["cursor_floor"].getInt<int64_t>() == 19,
        "an observed spend raises the preview above the durable tree cursor");
  auto disk = Vault::open(source.ctx.vault_key, source.ctx.vault_scope(), source_backup);
  if (!disk) {
    Check(false, "open the source backup to exercise exact coverage");
    return;
  }
  disk->recovery_leaves[{0, 0}].set(9);
  atomic_write(source.ctx.vault_path, Vault::seal(source.ctx.vault_key, source.ctx.vault_scope(), *disk));
  Check(!preview(id).isObject() && error.find("HANDOFF_SOURCE_INCOMPLETE") != std::string::npos,
        "an authenticated reservation missing locally prevents a handoff preview");
  atomic_write(source.ctx.vault_path, source_backup);
  disk->recovery_leaves.clear();
  disk->pending_allocs = {{0, 6, 0}};
  atomic_write(source.ctx.vault_path, Vault::seal(source.ctx.vault_key, source.ctx.vault_scope(), *disk));
  Check(!preview(id).isObject() && error.find("HANDOFF_SOURCE_INCOMPLETE") != std::string::npos,
        "an address discovery entry absent from the source keychain prevents review");
  atomic_write(source.ctx.vault_path, source_backup);
  const auto saved_ranges = source.ctx.ranges;
  source.ctx.ranges.push_back({"another-device", 0, {5, 6}});
  Check(!preview(id).isObject() && error.find("HANDOFF_SOURCE_SHARED") != std::string::npos,
        "a recorded grant to another writer prevents a normal move");
  source.ctx.ranges = saved_ranges;
  source.ctx.provenance_unknown = true;
  Check(!preview(id).isObject() && error.find("HANDOFF_SOURCE_INCOMPLETE") != std::string::npos,
        "an ordinary or uncertain recovery cannot claim a complete original signing store");
  source.ctx.provenance_unknown = false;
  Check(preview(id).isObject(), "a refusal inside the exclusive section releases the lease");
  Device other;
  open_context(other, base / "other", source.ctx.installation_dir);
  Check(!prepare(other, phrase, error).isObject() && error.find("HANDOFF_DESTINATION_IN_USE") != std::string::npos &&
            !sfs::exists(other.ctx.seed_path),
        "preparing another directory cannot retire an active source");
  disk->pending_allocs.clear();
  disk->writer->device_id = "other-writer";
  auto imported = source.import_blob(Vault::seal(source.ctx.vault_key, source.ctx.vault_scope(), *disk), error);
  Check(imported == 0 && error.empty() && source.ctx.vault_sequences.contains("other-writer"),
        "manual import retains a second writer without adding a range or replica file");
  source.lock();
  Check(source.unlock(), "the original can still unlock after the rejected preparation");
  Check(!preview(id, request).isObject() && error.find("HANDOFF_SOURCE_SHARED") != std::string::npos,
        "an authenticated prior writer prevents handoff after restart even without its replica");
  source.lock();
}

static void check_signing_accounts(const sfs::path& base, Rpc& rpc, uint32_t guest_account) {
  FakeChain chain;
  Bip39Seed seed{};
  seed.fill(0x5a);
  const uint32_t account = 0x102;
  const auto registry = base / "registry";
  Device source;
  source.setup("source", base / "source", seed, chain, rpc, "", account);
  source.ctx.installation_dir = registry;
  if (!source.unlock())
    return;
  std::string err;
  UniValue args(UniValue::VARR);
  args.push_back(std::string(32, '9'));
  auto preview = [&] { return rpc.call(source.ctx, "previewhandoff", args, err); };

  Device guest;
  guest.setup("guest", base / "guest", seed, chain, rpc, "", guest_account);
  guest.ctx.installation_dir = registry;
  Check(!wallet_unlock(guest.ctx, PASS, err) && err.find("DEVICE_ENROLMENT_REQUIRED") != std::string::npos,
        "an account without grants cannot open its signer");
  Check(preview().isObject(), "a refused enrolment leaves the source eligible for handoff");

  // Give the guest real grants from the wallet that administers its account.
  Device grantor;
  grantor.setup("grantor", base / "grantor", seed, chain, rpc, "", guest_account);
  grantor.ctx.installation_dir = base / "other-installation";
  if (!grantor.unlock())
    return;
  enroll_device(grantor.ctx, guest.ctx.device_id, 2048);
  sfs::copy_file(grantor.ctx.vault_path, guest.ctx.vault_path, sfs::copy_options::overwrite_existing);
  if (!guest.unlock())
    return;
  guest.lock();
  Check(preview().isNull() && err.find("HANDOFF_ACCOUNT_COVERAGE") != std::string::npos,
        "a closed signer with separate signing records prevents an incomplete handoff");
  source.restart();
  Check(preview().isNull() && err.find("HANDOFF_ACCOUNT_COVERAGE") != std::string::npos && source.ctx.signer,
        "the account inventory survives restart and the original remains active");
}

static void check_overlapping_registration(const sfs::path& base) {
  const auto registry = base / "registry";
  const auto keys = base / "wallet/keys";
  sfs::create_directories(keys);
  Bip39Seed seed{};
  auto first = register_wallet_device(registry, keys, seed, Network::Regtest, 1);
  auto second = register_wallet_device(registry, keys, seed, Network::Regtest, 2);
  admit_signing_account(first);
  bool retry = false;
  try {
    admit_signing_account(second);
  } catch (const std::exception& e) {
    retry = std::string(e.what()).starts_with("SIGNER_BUSY");
  }
  Check(retry, "a concurrent account admission cannot overwrite an intervening record");
  second = register_wallet_device(registry, keys, seed, Network::Regtest, 2);
  auto interrupt_admission = [&](std::string_view phase) {
    set_crash_hook([&](const char* point) {
      if (point == phase)
        throw std::runtime_error("admission interrupted");
    });
    bool interrupted = false;
    try {
      admit_signing_account(second);
    } catch (const std::runtime_error& e) {
      interrupted = std::string_view(e.what()) == "admission interrupted";
    }
    clear_crash_hook();
    return interrupted;
  };
  Check(interrupt_admission("post_rename"), "interrupt account admission before its directory sync");
  second = register_wallet_device(registry, keys, seed, Network::Regtest, 2);
  Check(interrupt_admission("pre_dirsync"), "a reopened admission must sync even when the record already matches");
  second = register_wallet_device(registry, keys, seed, Network::Regtest, 2);
  admit_signing_account(second);
  first.lease.reset();
  bool refused = false;
  try {
    with_exclusive_source(second, 2, [](const ExclusiveSource&) {});
  } catch (const std::exception& e) {
    refused = std::string(e.what()).starts_with("HANDOFF_ACCOUNT_COVERAGE");
  }
  Check(refused, "retrying a concurrent admission preserves both accounts on the same ticket");
}

static void check_older_installation(const sfs::path& base, Rpc& rpc) {
  FakeChain chain;
  Bip39Seed seed{};
  seed.fill(0x5a);
  Device source;
  source.setup("source", base / "source", seed, chain, rpc, "", 7);
  const auto registry = base / "registry";
  source.ctx.installation_dir = registry;
  if (!source.unlock())
    return;
  source.lock();
  InstallationSeedFor seed_for = [&](const Path& p) {
    Seed derived{};
    if (specie_derive_seed(seed.data(), 0, p.change, p.index, derived.data()) != 1)
      throw std::runtime_error("installation seed derivation failed");
    return derived;
  };
  sfs::path path;
  for (const auto& entry : sfs::directory_iterator(registry))
    if (entry.path().extension().empty())
      path = entry.path();
  const auto record = read_installation_record(path, seed_for);
  std::vector<uint8_t> legacy{'S', 'P', 'C', 'I', 'N', 'S', 'T', '1'};
  legacy.insert(legacy.end(), record.data.begin(), record.data.end());
  wallet_mac_append(legacy, seed_for);
  atomic_write(path.string(), legacy);
  if (!source.unlock())
    return;
  for (int attempt = 0; attempt < 2; ++attempt) {
    UniValue args(UniValue::VARR);
    args.push_back(std::string(32, '8'));
    std::string err;
    Check(rpc.call(source.ctx, "previewhandoff", args, err).isNull() &&
              err.find("HANDOFF_ACCOUNT_COVERAGE") != std::string::npos && source.ctx.signer,
          "an older signer retains ordinary access and unknown account history across restart");
    source.restart();
  }
}

int main() {
  const auto base = sfs::temp_directory_path() / ("specie-handoff-receiver-" + std::to_string(::getpid()));
  Rpc rpc;
  check_receiver(base, rpc);
  check_signing_accounts(base / "two-accounts", rpc, 0x01000002);
  check_signing_accounts(base / "two-stores", rpc, 0x102);
  check_older_installation(base / "older", rpc);
  check_overlapping_registration(base / "overlap");
  sfs::remove_all(base);
  return g_fail ? 1 : 0;
}
