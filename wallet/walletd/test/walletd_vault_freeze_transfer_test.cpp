// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// A passive backup carries a known freeze even when the conflicting input history is unavailable.
#include "bbox_harness.hpp"
#include <crypto/hex_base.h>

int main() {
  const auto base = sfs::temp_directory_path() / ("specie-freeze-transfer-" + std::to_string(::getpid()));
  FakeChain chain;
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
  sfs::remove_all(base);
  return g_fail ? 1 : 0;
}
