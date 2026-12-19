// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Recovery observations persist across restart, reorg and passive backup import.
#include "bbox_harness.hpp"
#include "wallet_scan.hpp"
#include <crypto/hex_base.h>

using namespace specie::walletd;

struct FundingChain : FakeChain {
  WBlock funding;
  WBlock get_block(uint64_t height) override {
    return height == funding.height ? funding : FakeChain::get_block(height);
  }
};

static void check_recovery_observations(const sfs::path& dir, Rpc& rpc) {
  FundingChain chain;
  Device original;
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5A);
  original.setup("scan", dir, seed, chain, rpc, "primary");
  if (!original.unlock()) {
    Check(false, "open wallet for recovery observations");
    return;
  }
  const auto owner = original.ctx.km->active_receive_address();
  WTx spend;
  WInput input;
  input.owner = owner;
  // Use the last leaf: the normal tree can be exhausted directly while testing observation persistence.
  input.leaf_index = LEAF_CAPACITY - 1;
  spend.inputs.push_back(input);
  chain.funding.height = 5;
  chain.funding.txs = {spend};
  std::string err;
  const auto good_leaf = chain.funding.txs.front().inputs.front().leaf_index;
  chain.funding.txs.front().inputs.front().leaf_index = LEAF_CAPACITY;
  UniValue restore(UniValue::VARR);
  restore.push_back(true);
  const auto invalid = rpc.call(original.ctx, "rescan", restore, err);
  Check(invalid.isNull() && err.find("RESTORE_UNFENCED") != std::string::npos && !original.ctx.restore_fence_applied &&
            original.ctx.signer && original.ctx.signer->recovery_leaves().empty(),
        "a malformed indexed spend cannot complete a recovery scan or persist a false fence");
  chain.funding.txs.front().inputs.front().leaf_index = good_leaf;
  const auto higher = original.ctx.km->generate(3);
  auto higher_spend = spend;
  higher_spend.inputs.front().owner = higher;
  higher_spend.inputs.front().leaf_index = DISASTER_LEAF_BEGIN + 4;
  chain.funding.txs.push_back(higher_spend);
  const auto scanned = rpc.call(original.ctx, "rescan", UniValue(UniValue::VARR), err);
  Check(err.empty() && scanned.isObject() && scanned["observed_recovery_leaves"].getInt<int64_t>() == 2,
        "rescan reports observations for allocated owners beyond the discovery gap");
  if (!err.empty())
    return;
  chain.funding.txs.clear();
  original.restart();
  if (!original.ctx.signer)
    return;
  const auto scanned_again = rpc.call(original.ctx, "rescan", UniValue(UniValue::VARR), err);
  const auto recorded = original.ctx.signer->recovery_leaves();
  Check(err.empty() && scanned_again["observed_recovery_leaves"].getInt<int64_t>() == 0 && recorded.contains({0, 0}) &&
            recorded.at({0, 0}).test(16383) && original.ctx.signer->size() == 0,
        "a disappearing spend remains unavailable across restart without a fabricated payment binding");
  const auto exported = rpc.call(original.ctx, "vaultexport", UniValue(UniValue::VARR), err);
  if (!err.empty() || !exported.isObject()) {
    Check(false, "export passive recovery observations: " + err);
    return;
  }
  const auto bytes = ParseHex(exported["blob_hex"].get_str());
  auto passive = Vault::open(original.ctx.vault_key, original.ctx.vault_scope(), bytes);
  Check(passive && passive->recovery_leaves == recorded, "passive backup retains observed recovery leaves");
  if (!passive)
    return;
  passive->recovery_leaves.clear();
  passive->recovery_leaves[{0, 0}].set(8);
  passive->pending_allocs.push_back({1, 1, 0});
  const auto blob = Vault::seal(original.ctx.vault_key, original.ctx.vault_scope(), *passive);
  (void)original.import_blob(blob, err);
  original.restart();
  if (!original.ctx.signer)
    return;
  const auto merged = original.ctx.signer->recovery_leaves();
  Check(err.empty() && merged.contains({0, 0}) && merged.at({0, 0}).count() == 2 && merged.at({0, 0}).test(16383) &&
            merged.at({0, 0}).test(8) && !merged.contains({1, 1}) && original.ctx.signer->size() == 0,
        "import unions a passive observation and preserves the earlier local one after restart");
  // The background scan observes another index; the block leaves the chain before a full rescan.
  chain.funding = WBlock{};
  chain.funding.height = chain.count++;
  input.leaf_index = DISASTER_LEAF_BEGIN + 7;
  spend.inputs = {input};
  chain.funding.txs = {spend};
  sync_logged(original.ctx);
  chain.funding = WBlock{};
  --chain.count;
  original.lock();
  Device reopened;
  reopened.reopen("reopened", dir, chain, rpc, "primary");
  if (!reopened.unlock()) {
    Check(false, "reopen with an empty in-memory tracker");
    return;
  }
  const auto saved = Vault::open(reopened.ctx.vault_key, reopened.ctx.vault_scope(), reopened.own_blob());
  Check(saved && saved->recovery_leaves.contains({0, 0}) && saved->recovery_leaves.at({0, 0}).test(7),
        "unlock refreshes the automatic backup after only the observed leaves changed");
  const auto after_disconnect = reopened.ctx.signer->recovery_leaves();
  Check(after_disconnect.contains({0, 0}) && after_disconnect.at({0, 0}).test(7) &&
            after_disconnect.at({0, 0}).count() == 3 && reopened.ctx.signer->size() == 0,
        "an ordinary sync durably records an observed recovery index before its block disappears");
  reopened.lock();
  input.leaf_index = DISASTER_LEAF_BEGIN + 11;
  spend.inputs = {input};
  WBlock while_locked;
  while_locked.height = chain.count;
  while_locked.txs = {spend};
  reopened.tracker.watch_owner(owner);
  reopened.tracker.process_block(while_locked);
  if (!reopened.unlock()) {
    Check(false, "unlock after observing a spend while locked");
    return;
  }
  const auto updated = Vault::open(reopened.ctx.vault_key, reopened.ctx.vault_scope(), reopened.own_blob());
  Check(updated && updated->recovery_leaves.contains({0, 0}) && updated->recovery_leaves.at({0, 0}).test(11),
        "the first unlock backs up observations accumulated while locked");
}

int main() {
  const auto dir = sfs::temp_directory_path() / ("specie-recovery-leaves-" + std::to_string(::getpid()));
  Rpc rpc;
  check_recovery_observations(dir, rpc);
  sfs::remove_all(dir);
  return g_fail ? 1 : 0;
}
