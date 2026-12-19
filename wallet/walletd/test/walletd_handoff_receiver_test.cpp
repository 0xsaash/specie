// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// A destination can prepare and restart without opening a signing wallet.
#include "bbox_harness.hpp"
#include "installation.hpp"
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
  FakeChain chain;
  auto open_context = [&](Device& d, const sfs::path& dir, const sfs::path& registry) {
    sfs::create_directories(dir / "keys");
    d.reopen("destination", dir, chain, rpc, "");
    d.ctx.installation_dir = registry;
  };
  const auto dir = base / "destination";
  const auto registry = base / "registry";
  Device d;
  open_context(d, dir, registry);
  std::string error;
  const auto first = prepare(d, phrase, error);
  if (!first.isObject()) {
    Check(false, "prepare a fresh installation: " + error);
    return;
  }
  const auto id = first["destination_id"].get_str();
  Check(id.size() == 32 && first["status"].get_str() == "awaiting_handoff" && !d.ctx.signer && !d.ctx.km &&
            sfs::exists(dir / "seed.enc") && !sfs::exists(dir / "keys/tree0"),
        "the sealed receiver has an identity and no signing tree");
  Device restarted;
  open_context(restarted, dir, registry);
  const auto again = prepare(restarted, phrase, error);
  Check(error.empty() && again.isObject() && again["destination_id"].get_str() == id,
        "a fresh process returns the original receiver");
  Check(!wallet_unlock(restarted.ctx, PASS, error) && error.starts_with("HANDOFF_AWAITING_ACTIVATION") &&
            !restarted.ctx.signer,
        "ordinary unlock refuses a prepared receiver");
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
  source.setup("original", base / "source", seed, chain, rpc, "");
  source.ctx.installation_dir = base / "source-registry";
  if (!source.unlock()) {
    Check(false, "the original remains independently active");
    return;
  }
  auto preview = [&](const std::string& destination) {
    UniValue params(UniValue::VARR);
    params.push_back(destination);
    return rpc.call(source.ctx, "previewhandoff", params, error);
  };
  const auto source_id = source.ctx.installation_device->id;
  const auto source_backup = source.own_blob();
  const auto before = source.ctx.signer->next_leaf_for(0, 0);
  Check(!preview(source_id).isObject() && error.find("HANDOFF_DESTINATION_INVALID") != std::string::npos,
        "a normal handoff requires a separate destination");
  const auto peer_dir = base / "second-account";
  sfs::create_directories(peer_dir / "keys");
  {
    auto peer = register_wallet_device(source.ctx.installation_dir, peer_dir / "keys", seed, Network::Regtest);
    Check(!preview(id).isObject() && error.find("SIGNER_BUSY") != std::string::npos && source.ctx.signer,
          "another open account on the seed prevents exclusive source inspection");
  }
  const auto review = preview(id);
  Check(review.isObject() && review["source_id"].get_str() == source_id && review["destination_id"].get_str() == id &&
            review["network"].get_str() == "regtest" && review["receive_addresses"].getInt<int64_t>() == 1 &&
            source.ctx.signer->next_leaf_for(0, 0) == before && source.own_blob() == source_backup,
        "an exclusive source preview leaves its backup and signing state untouched");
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
  source.lock();
  Check(source.unlock(), "the original can still unlock after the rejected preparation");
  source.lock();
}

int main() {
  const auto base = sfs::temp_directory_path() / ("specie-handoff-receiver-" + std::to_string(::getpid()));
  Rpc rpc;
  check_receiver(base, rpc);
  sfs::remove_all(base);
  return g_fail ? 1 : 0;
}
