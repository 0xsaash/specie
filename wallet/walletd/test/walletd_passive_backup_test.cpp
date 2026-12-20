// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// A backup can omit a later payment even when its writer and block checkpoint are valid.
#include "bbox_harness.hpp"

using namespace specie::walletd;

struct BackupChain : FakeChain {
  WBlock funding;
  std::vector<uint8_t> last_wire;

  WBlock get_block(uint64_t height) override {
    return height == funding.height ? funding : FakeChain::get_block(height);
  }
  Hash broadcast(const std::vector<uint8_t>& wire) override {
    last_wire = wire;
    return FakeChain::broadcast(wire);
  }
};

static std::string coin_id(const WOutput& out) {
  Hash commitment{};
  specie_commit(out.amount, out.owner.data(), out.salt.data(), commitment.data());
  return hex({commitment.begin(), commitment.end()});
}

int main() {
  const auto dir = sfs::temp_directory_path() / ("specie-passive-backup-" + std::to_string(::getpid()));
  sfs::remove_all(dir);
  std::array<uint8_t, 64> seed{};
  seed.fill(0x35);
  BackupChain chain;
  Rpc rpc;
  Device writer, receiver;
  writer.setup("writer", dir / "writer", seed, chain, rpc, "writer");
  if (!writer.unlock())
    return 1;
  receiver.setup("receiver", dir / "receiver", seed, chain, rpc, "receiver");
  sfs::copy_file(writer.ctx.vault_path, receiver.ctx.vault_path);
  if (!receiver.unlock())
    return 1;

  const auto owner = writer.ctx.km->active_receive_address();
  const auto second_owner = writer.ctx.km->generate(1);
  const WOutput first{50'000'000, owner, mksalt(1), 0};
  const WOutput second{50'000'000, owner, mksalt(2), 1};
  const WOutput untouched{50'000'000, second_owner, mksalt(3), 2};
  WTx credit;
  credit.outputs = {first, second, untouched};
  chain.funding.height = 5;
  chain.funding.txs = {credit};

  std::string err;
  if (!writer.pay(err, coin_id(first))) {
    Check(false, "first payment: " + err);
    return 1;
  }
  const auto original_wire = chain.last_wire;
  const auto backup = writer.own_blob();
  const auto first_bindings = writer.ctx.signer->bindings();
  if (first_bindings.size() != 1 || original_wire.empty())
    return 1;
  const auto& [path, binding] = *first_bindings.begin();
  const auto content = Vault::open(writer.ctx.vault_key, writer.ctx.vault_scope(), backup);
  Check(content && content->writer && content->writer->scanned_height == int64_t(chain.count - 1),
        "snapshot has a valid checkpoint at the current tip");
  const bool later = writer.pay(err, coin_id(second));
  Check(later && writer.ctx.signer->size() == 2, "writer signs another payment after the backup: " + err);
  writer.lock();

  Device folder_receiver;
  folder_receiver.setup("folder receiver", dir / "folder", seed, chain, rpc, "receiver");
  atomic_write(folder_receiver.ctx.vault_path, backup);
  Check(folder_receiver.unlock() && folder_receiver.ctx.provenance_unknown && !folder_receiver.ctx.vault_synced &&
            folder_receiver.ctx.signer->is_bound(path) == binding.dig,
        "cold start imports the folder backup without promoting a receiver with unknown history");
  folder_receiver.lock();

  UniValue scan(UniValue::VARR);
  scan.push_back(true);
  rpc.call(receiver.ctx, "rescan", std::move(scan), err);
  Check(err.empty() && restore_tier(receiver.ctx) == 2, "receiver has scanned through the restore tip: " + err);
  UniValue blob(UniValue::VARR);
  blob.push_back(hex(backup));
  const auto imported = rpc.call(receiver.ctx, "vaultimport", std::move(blob), err);
  Check(err.empty() && imported.isObject() && imported["added"].getInt<int64_t>() == 1 &&
            !imported["tier1_enabled"].get_bool(),
        "import recovers the first binding without promoting the receiver: " + err);

  receiver.lock();
  Device reopened;
  reopened.reopen("reopened", receiver.dir, chain, rpc, "receiver");
  load_durable_state(reopened.ctx);
  if (!reopened.unlock())
    return 1;
  Check(restore_tier(reopened.ctx) == 2 && reopened.ctx.signer->size() == 1 &&
            reopened.ctx.signer->is_bound(path) == binding.dig,
        "recovery hold and recorded leaf survive restart");
  if (g_fail) {
    reopened.lock();
    sfs::remove_all(dir);
    return 1;
  }
  const int broadcasts = chain.broadcasts;
  const bool paid = reopened.pay(err, coin_id(untouched));
  Check(!paid && err.find("COIN_SETTLING") != std::string::npos && chain.broadcasts == broadcasts,
        "an untouched pre-restore coin is still held: " + err);
  UniValue replay(UniValue::VARR);
  replay.push_back(hex({binding.dig.begin(), binding.dig.end()}));
  rpc.call(reopened.ctx, "rebroadcast", std::move(replay), err);
  Check(err.empty() && chain.broadcasts == broadcasts + 1 && chain.last_wire == original_wire &&
            reopened.ctx.signer->size() == 1,
        "recorded payment replays byte-identically: " + err);

  // High #2 regression: an authenticated backup rejected for VAULT_REPLAY_CONFLICT must still
  // persist any disaster-band leaf exclusions it disclosed for unaffected addresses.
  VaultContent conflicting = *content;
  conflicting.bindings.begin()->second.replay.fee_max += 1;
  conflicting.recovery_leaves[{0, 1}].set(19);
  UniValue bad_blob(UniValue::VARR);
  bad_blob.push_back(hex(Vault::seal(reopened.ctx.vault_key, reopened.ctx.vault_scope(), conflicting)));
  std::string conflict_err;
  const auto rejected = rpc.call(reopened.ctx, "vaultimport", std::move(bad_blob), conflict_err);
  Check(rejected.isNull() && conflict_err.find("VAULT_REPLAY_CONFLICT") != std::string::npos &&
            reopened.ctx.signer->recovery_records_for(0, 1).leaves.test(19),
        "a rejected replay-conflict merge still persists disclosed disaster-leaf exclusions");

  reopened.lock();
  sfs::remove_all(dir);
  return g_fail ? 1 : 0;
}
