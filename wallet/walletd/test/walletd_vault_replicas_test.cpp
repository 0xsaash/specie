// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#include "bbox_harness.hpp"
#include <algorithm>
#include <barrier>
#include <future>

using namespace specie::walletd;

struct ReplicaChain : FakeChain {
  NodeStatus node_status() override { return {true, false, int64_t(count - 1), int64_t(count - 1), 8, "regtest"}; }
};

static UniValue select_folder(Device& d, const sfs::path& folder, bool authenticate, std::string& err) {
  UniValue p(UniValue::VARR);
  p.push_back(folder.string());
  if (authenticate)
    p.push_back(PASS);
  return d.rpc->call(d.ctx, "vaultsetlocation", std::move(p), err);
}

static void interrupted_bridge(Device& d, FakeChain& chain) {
  const auto owner = d.ctx.km->active_receive_address();
  WBlock b;
  b.height = 5;
  WTx credit;
  credit.outputs = {{50'000'000, owner, mksalt(17), 0}};
  b.txs.push_back(credit);
  d.tracker.process_block(b);

  const sfs::path saved = d.dir / "disconnected.bin";
  const auto file = d.ctx.vault_path;
  bool disconnected = false;
  d.ctx.digest = [&](const Tx& tx) {
    if (!disconnected) {
      sfs::rename(file, saved);
      disconnected = true;
    }
    return node_digest(tx);
  };
  UniValue p(UniValue::VARR);
  p.push_back(int64_t(1'000'000));
  p.push_back("01" + std::string(94, '0'));
  p.push_back(int64_t(1));
  std::string dest;
  for (int i = 0; i < 12; ++i)
    dest += "02000000";
  p.push_back(dest);
  std::string err;
  const auto sent = chain.broadcasts;
  const auto old_count = d.ctx.signer->size();
  d.rpc->call(d.ctx, "bridgelock", std::move(p), err);
  d.ctx.digest = node_digest;
  Check(disconnected && err.find("vault") != std::string::npos, "bridgelock reports failed replica save: " + err);
  Check(chain.broadcasts == sent, "node receives no transaction after failed save");
  Check(!sfs::exists(d.ctx.pending_dir) || sfs::is_empty(d.ctx.pending_dir), "no wire queued for later relay");
  Check(d.ctx.signer->size() > old_count && !d.ctx.used_coins.empty(), "signed inputs stay bound and frozen locally");
  if (disconnected) {
    d.rpc->call(d.ctx, "rebroadcast", UniValue(UniValue::VARR), err);
    Check(!err.empty() && chain.broadcasts == sent, "reconstructed wire also requires a working backup: " + err);
    sfs::rename(saved, file);
    d.restart();
    auto backup = Vault::open(d.ctx.vault_key, d.ctx.vault_scope(), d.own_blob());
    Check(backup && backup->bindings.size() > old_count && !d.ctx.used_coins.empty(),
          "restart repairs the authenticated backup from the durable binding");
    d.rpc->call(d.ctx, "rebroadcast", UniValue(UniValue::VARR), err);
    Check(err.empty() && chain.broadcasts == sent + 1, "exact replay succeeds once the backup is repaired: " + err);
  }
}

// A selected directory may also be another live writer's private data directory.
static void default_replica(const sfs::path& root, const std::array<uint8_t, 64>& seed, FakeChain& chain, Rpc& rpc) {
  Device issuer, recipient;
  issuer.setup("issuer", root / "issuer", seed, chain, rpc, "issuer");
  Check(issuer.unlock(), "unlock default writer");
  if (!issuer.ctx.signer)
    return;
  enroll_device(issuer.ctx, "recipient", 2048);
  recipient.setup("recipient", root / "recipient", seed, chain, rpc, "recipient");
  sfs::copy_file(issuer.ctx.vault_path, recipient.ctx.vault_path);
  Check(recipient.unlock(), "unlock enrolled recipient");
  if (!recipient.ctx.signer)
    return;
  std::string err;
  const auto original = issuer.own_blob();
  select_folder(recipient, issuer.dir, true, err);
  Check(err.empty() && recipient.ctx.vault_path != issuer.ctx.vault_path && issuer.own_blob() == original,
        "selecting another writer's directory preserves its default replica: " + err);
  recipient.lock();
  enroll_device(issuer.ctx, "late-grant", 100);
  Device cold;
  cold.reopen("recipient", recipient.dir, chain, rpc, "recipient");
  Check(cold.unlock(), "cold recipient opens both the named and default replicas");
  if (!cold.ctx.signer)
    return;
  for (uint32_t branch : {0u, 1u})
    Check(std::any_of(cold.ctx.ranges.begin(),
                      cold.ctx.ranges.end(),
                      [&](const auto& range) { return range.change == branch && range.device_id == "late-grant"; }),
          "cold recipient sees the later default-writer grant on branch " + std::to_string(branch));

  VaultContent foreign;
  foreign.writer = VaultWriter{"foreign", 1};
  foreign.ranges.push_back({"foreign", 0, {0, LEAF_CAPACITY}});
  auto other_seed = seed;
  other_seed.front() ^= 1;
  Check(derive_vault_key(other_seed) == cold.ctx.vault_key,
        "fixture shares the vault key but has different signing keys");
  const auto fingerprint = seed_fingerprint(seed);
  for (auto scope : {VaultScope{fingerprint, Network::Testnet, 0},
                     VaultScope{fingerprint, Network::Regtest, 1},
                     VaultScope{seed_fingerprint(other_seed), Network::Regtest, 0}}) {
    auto blob = Vault::seal(cold.ctx.vault_key, scope, foreign);
    atomic_write(issuer.ctx.vault_path, blob);
    select_folder(cold, issuer.dir, true, err);
    Check(err.empty() && issuer.own_blob() == blob &&
              std::none_of(cold.ctx.ranges.begin(),
                           cold.ctx.ranges.end(),
                           [](const auto& range) { return range.device_id == "foreign"; }),
          "another seed, network or account's default replica stays separate: " + err);
  }
  auto damaged = original;
  damaged.back() ^= 1;
  atomic_write(issuer.ctx.vault_path, damaged);
  select_folder(cold, issuer.dir, true, err);
  Check(err.find("unauthenticated") != std::string::npos && issuer.own_blob() == damaged,
        "a matching default replica with corrupt ciphertext blocks the save");
  const std::vector<uint8_t> unscoped{'S', 'P', 'C', 'V', 'A', 'U', 'L', 'F'};
  atomic_write(issuer.ctx.vault_path, unscoped);
  select_folder(cold, issuer.dir, true, err);
  Check(err.find("cannot determine account or network") != std::string::npos && issuer.own_blob() == unscoped,
        "an unscoped default vault cannot silently hide signing records");
}

int main() {
  const sfs::path root = sfs::temp_directory_path() / ("specie_replica_" + std::to_string(::getpid()));
  const auto folder = root / "shared";
  sfs::create_directories(folder);
  std::array<uint8_t, 64> seed{};
  seed.fill(0x6A);
  ReplicaChain chain;
  Rpc rpc;
  default_replica(root, seed, chain, rpc);
  Device a, b;
  a.setup("A", root / "A", seed, chain, rpc, "writer-a");
  if (!a.unlock())
    return 1;
  interrupted_bridge(a, chain);
  enroll_device(a.ctx, "writer-b", 2048);
  b.setup("B", root / "B", seed, chain, rpc, "writer-b");
  sfs::copy_file(a.ctx.vault_path, b.ctx.vault_path);
  if (!b.unlock())
    return 1;

  std::string err;
  select_folder(a, folder, false, err);
  Check(err.find("passphrase") != std::string::npos && sfs::is_empty(folder),
        "custom location requires authentication");
  const std::vector<uint8_t> sentinel{'o', 't', 'h', 'e', 'r'};
  atomic_write((folder / "vault.bin").string(), sentinel);
  select_folder(a, folder, true, err);
  Check(err.empty(), "A selects shared directory: " + err);
  const auto first = a.own_blob();
  select_folder(b, folder, true, err);
  Check(err.empty() && a.ctx.vault_path != b.ctx.vault_path && first == a.own_blob(),
        "B writes a separate replica and preserves A's bytes");
  std::vector<uint8_t> legacy;
  Check(read_file((folder / "vault.bin").string(), legacy) && legacy == sentinel,
        "unrelated legacy vault is preserved");

  // Both writers can advance independently, including while a sync client has
  // yet to deliver the other one's update. Each grant survives either order.
  std::barrier start(2);
  auto grant = [&](Device& d, const std::string& id) {
    start.arrive_and_wait();
    return enroll_device(d.ctx, id, 100).size();
  };
  auto af = std::async(std::launch::async, grant, std::ref(a), "writer-c");
  auto bf = std::async(std::launch::async, grant, std::ref(b), "writer-d");
  Check(af.get() == 2 && bf.get() == 2, "concurrent writers each save grants on both branches");
  a.lock();
  Device reopened;
  reopened.reopen("A", a.dir, chain, rpc, a.ctx.device_id);
  if (!reopened.unlock())
    return 1;
  Check(reopened.ctx.vault_path == a.ctx.vault_path, "cold restart reads authenticated folder selection");
  for (const auto* grantee : {"writer-c", "writer-d"}) {
    int count = 0;
    for (const auto& range : reopened.ctx.ranges)
      count += range.device_id == grantee;
    Check(count == 2, std::string("cold restart merged both branch grants for ") + grantee);
  }
  reopened.ctx.recovered_height = 77;
  persist_recovered(reopened.ctx);
  persist_fence_applied(reopened.ctx);
  persist_vault_synced(reopened.ctx);
  reopened.ctx.net = Network::Testnet;
  load_recovered(reopened.ctx);
  load_fence_applied(reopened.ctx);
  load_vault_synced(reopened.ctx);
  Check(reopened.ctx.recovered_height < 0 && !reopened.ctx.restore_fence_applied && !reopened.ctx.vault_synced,
        "foreign-network height, fence and Tier 1 markers grant no authority");
  reopened.ctx.net = Network::Regtest;
  reopened.lock();
  std::vector<uint8_t> synced;
  Check(read_file(reopened.ctx.vault_synced_path, synced), "saved the current sync marker");
  atomic_write(reopened.ctx.vault_synced_path, {'1'});
  Check(!reopened.unlock() && !reopened.ctx.signer, "an obsolete sync marker blocks unlock");
  atomic_write(reopened.ctx.vault_synced_path, synced);
  const auto healthy = b.own_blob();
  atomic_write(b.ctx.vault_path, sentinel);
  Check(!reopened.unlock() && b.own_blob() == sentinel, "unreadable peer blocks unlock and is preserved");
  atomic_write(b.ctx.vault_path, healthy);
  sfs::rename(folder, root / "offline");
  Check(!reopened.unlock() && !sfs::exists(folder), "offline location blocks restart");
  sfs::rename(root / "offline", folder);
  Check(reopened.unlock(), "restoring the folder restores access");
  // An intentional seed replacement preserves the previous private and shared backups.
  const auto old_private = b.dir / "vault.bin";
  const auto old_shared = b.ctx.vault_path;
  std::vector<uint8_t> original, after;
  Check(read_file(old_private.string(), original), "old private backup exists");
  b.lock();
  const std::string phrase =
      "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
  Check(restore_from_mnemonic(b.ctx, phrase, PASS, err, true, true), "replace the seed: " + err);
  Check(read_file(old_private.string(), after) && after == original,
        "different-seed restore preserves the private vault");
  std::vector<uint8_t> fingerprint;
  Check(read_file((b.dir / "keys/seed.fp").string(), fingerprint) &&
            hex(fingerprint) == "a810b7d3a11e66aa31bef76350ea1a176ea29d697605372c705f022a0ee842de",
        "the stored fingerprint covers every seed byte of the BIP39 test phrase");
  if (b.ctx.km) {
    select_folder(b, folder, true, err);
    Check(err.empty() && b.ctx.vault_path != old_shared && read_file(old_shared, after) && after == healthy,
          "replacement seed can share the folder and preserves the prior writer's vault");
  }
  sfs::remove_all(root);
  return g_fail ? 1 : 0;
}
