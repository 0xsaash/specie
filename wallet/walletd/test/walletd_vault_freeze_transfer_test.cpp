// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// A passive backup carries a known freeze even when the conflicting input history is unavailable.
#include "bbox_harness.hpp"
#include "wallet_coins.hpp"
#include "wallet_scan.hpp"
#include "wallet_state_files.hpp"
#include <crypto/hex_base.h>

struct FundingChain : FakeChain {
  WBlock funding;
  WBlock get_block(uint64_t height) override {
    return height == funding.height ? funding : FakeChain::get_block(height);
  }
};

int main() {
  const auto base = sfs::temp_directory_path() / ("specie-freeze-transfer-" + std::to_string(::getpid()));
  FundingChain chain;
  Rpc rpc;
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5A);
  Device source, destination;
  source.setup("source", base / "source", seed, chain, rpc, "primary");
  destination.setup("restore", base / "restore", seed, chain, rpc, "primary");
  if (!source.unlock() || !destination.unlock())
    return 1;
  const auto old = source.own_blob();
  source.ctx.signer->freeze_conflicts({1}, {{0, 0}});
  std::string err;
  const auto exported = rpc.call(source.ctx, "vaultexport", UniValue(UniValue::VARR), err);
  if (!exported.isObject())
    return 1;
  auto blob = ParseHex(exported["blob_hex"].get_str());
  auto content = Vault::open(source.ctx.vault_key, source.ctx.vault_scope(), blob);
  Check(content && content->bindings.empty() && content->freezes.branches.contains(1) &&
            content->freezes.owners.contains({0, 0}),
        "manual export includes both freezes without inventing a binding");
  Check(destination.import_blob(blob, err) == 0 && err.empty(), "import a freeze without a matching payment");
  destination.restart();
  if (!destination.ctx.signer)
    return 1;
  Check(destination.import_blob(old, err) == 0 && err.empty(), "merge an older authentic snapshot");
  destination.restart();
  if (!destination.ctx.signer)
    return 1;
  const auto restored = Vault::open(destination.ctx.vault_key, destination.ctx.vault_scope(), destination.own_blob());
  Check(restored && restored->freezes.branches.contains(1) && restored->freezes.owners.contains({0, 0}) &&
            destination.ctx.signer->owner_conflicted(0, 0) && !destination.ctx.signer->owner_conflicted(0, 1),
        "autosave and two restarts preserve the original scope of both freezes");
  bool refused = false;
  try {
    (void)destination.ctx.signer->next_leaf_for(0, 0);
  } catch (const std::runtime_error&) {
    refused = true;
  }
  Check(refused && chain.broadcasts == 0, "the restored owner still refuses leaf selection");
  Device mixed;
  mixed.setup("mixed", base / "mixed", seed, chain, rpc, "primary");
  if (!mixed.unlock())
    return 1;
  const auto healthy = mixed.ctx.km->active_receive_address();
  const auto affected = mixed.ctx.km->generate(1);
  mixed.tracker.watch_owner(affected);
  WTx credit;
  credit.outputs = {{5'000'000, healthy, mksalt(17), 0}, {6'000'000, affected, mksalt(18), 1}};
  chain.funding.height = 5;
  chain.funding.txs = {credit};
  specie::walletd::sync_logged(mixed.ctx);
  const auto coins = mixed.tracker.spendable(chain.count - 1);
  if (coins.size() != 2)
    return 1;
  const auto frozen_coin = coins[0].owner == affected ? coins[0].commitment : coins[1].commitment;
  Binding bound;
  bound.replay.fee_max = 3;
  const Path metadata{0, 0, 1}, doubled{0, 1, 1}, extra{0, 2, 1};
  mixed.ctx.signer->adopt_bindings({{metadata, bound}, {doubled, bound}});
  auto incoming = Vault::open(mixed.ctx.vault_key, mixed.ctx.vault_scope(), mixed.own_blob()).value();
  incoming.bindings = {{metadata, bound}, {doubled, bound}, {extra, bound}};
  ++incoming.bindings[metadata].replay.fee_max;
  ++incoming.bindings[doubled].dig[0];
  incoming.ranges.push_back({"other", 1, {0, LEAF_CAPACITY}});
  const auto mixed_blob = Vault::seal(mixed.ctx.vault_key, mixed.ctx.vault_scope(), incoming);
  Check(mixed.import_blob(mixed_blob, err) == -1 && err.find("VAULT_REPLAY_CONFLICT") != std::string::npos,
        "an inconsistent replay rejects the imported batch");
  const auto check_scope = [&](Device& device) {
    const auto& ctx = device.ctx;
    Check(ctx.signer && ctx.signer->owner_conflicted(0, 1) && ctx.signer->frozen_branches().contains(1) &&
              !ctx.signer->owner_conflicted(0, 0) && !ctx.signer->is_bound(extra),
          "both independent signing alarms survive rejection without adopting other payments");
    const auto available = specie::walletd::exclude_pending(device.tracker.spendable(chain.count - 1), ctx);
    Check(available.size() == 1 && available.front().owner == healthy,
          "only the unaffected owner's coin remains selectable");
    Check(ctx.used_coins == std::set<Hash>{frozen_coin}, "the used-coin cache mirrors the affected owner");
  };
  mixed.ctx.used_coins.clear();
  specie::walletd::load_used(mixed.ctx);
  check_scope(mixed);
  mixed.lock();
  // A crash between the signer journal and cache writes leaves the previous cache on disk.
  sfs::remove(mixed.ctx.used_path);
  Device reopened;
  reopened.reopen("reopened", mixed.dir, chain, rpc, "primary");
  if (!reopened.unlock())
    return 1;
  specie::walletd::sync_logged(reopened.ctx);
  reopened.ctx.used_coins.clear();
  specie::walletd::load_used(reopened.ctx);
  check_scope(reopened);
  sfs::remove_all(base);
  return g_fail ? 1 : 0;
}
