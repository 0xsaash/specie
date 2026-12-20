// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Exercise operator RPCs, durable activation and repeated delivery across two successive moves.
#include "bbox_harness.hpp"
#include "wallet_request.hpp"
#include "specie/wallet/bip39.h"
#include <future>
#include <crypto/hex_base.h>

using namespace specie::walletd;
namespace {
const std::string phrase =
    "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
struct Chain : FakeChain {
  WBlock credit;
  std::promise<void> broadcasting, release;
  bool synced = true;
  bool node_network_synced() override { return synced; }
  uint64_t fork_height = UINT64_MAX;
  Hash get_block_hash(uint64_t height) override {
    Hash hash{};
    hash[0] = uint8_t(height + 1);
    hash[1] = height >= fork_height;
    return hash;
  }
  Hash get_best_block_hash() override { return get_block_hash(count - 1); }
  WBlock get_block(uint64_t h) override {
    auto block = h == credit.height ? credit : FakeChain::get_block(h);
    block.hash = get_block_hash(h);
    if (h)
      block.prev_hash = get_block_hash(h - 1);
    return block;
  }
  Hash broadcast(const std::vector<uint8_t>& wire) override {
    if (!broadcasts) {
      ++broadcasts;
      broadcasting.set_value();
      release.get_future().wait();
      throw std::runtime_error("lost node reply");
    }
    return FakeChain::broadcast(wire);
  }
};

UniValue args(std::initializer_list<UniValue> fields) {
  UniValue a(UniValue::VARR);
  for (const auto& field : fields)
    a.push_back(field);
  return a;
}
UniValue invoke(Device& d, const char* method, UniValue params) {
  std::string err;
  auto result = d.rpc->call(d.ctx, method, params, err);
  if (!err.empty())
    throw std::runtime_error(std::string(method) + " failed: " + err);
  return result;
}
bool refuses(Device& d, const char* method, UniValue params, const std::string& reason) {
  std::string err;
  (void)d.rpc->call(d.ctx, method, params, err);
  return !err.empty() && err.find(reason) != std::string::npos;
}
UniValue configure(Device& d, const sfs::path& path, Rpc& rpc, Chain& chain) {
  sfs::create_directories(path / "keys");
  d.reopen(path.filename(), path, chain, rpc, "");
  d.ctx.installation_dir = path.string() + "-registry";
  return invoke(d, "importmnemonic", args({phrase, PASS, false, false, true}));
}
UniValue stage(Device& d, const UniValue& request) {
  return invoke(d, "stagehandoff", args({request["destination_id"], request["receiver_request"]}));
}
UniValue retirement(const UniValue& request, const UniValue& stage) {
  return args({PASS, request["destination_id"], request["receiver_request"], stage["transfer_id"]});
}
void check_move(const sfs::path& base) {
  Rpc rpc;
  Chain chain;
  Device a, b, c;
  const auto rb = configure(b, base / "B", rpc, chain);
  const auto rc = configure(c, base / "C", rpc, chain);
  a.setup("A", base / "A", bip39_to_seed(phrase), chain, rpc, "");
  a.ctx.installation_dir = base / "A-registry";
  if (!a.unlock())
    throw std::runtime_error("source unlock");
  const auto owner = a.ctx.km->active_root();
  WTx credit;
  credit.outputs = {{50'000'000, owner, mksalt(17), 11}, {55'000'000, owner, mksalt(18), 12}};
  chain.credit.height = 5;
  chain.credit.txs = {credit};
  OwnerRoot payee{};
  payee[0] = 77;
  auto payment = [&](int64_t amount, const std::string& id) {
    return args({encode_address(a.ctx.net, payee),
                 amount,
                 NullUniValue,
                 NullUniValue,
                 NullUniValue,
                 NullUniValue,
                 NullUniValue,
                 id});
  };
  const auto first = payment(1'000'000, "first");
  const auto early = retirement(rb, stage(a, rb));
  auto paying = std::async(std::launch::async, [&] { return refuses(a, "send", first, "lost node reply"); });
  const auto started = chain.broadcasting.get_future().wait_for(std::chrono::seconds(40));
  if (started != std::future_status::ready) {
    chain.release.set_value();
    throw std::runtime_error("payment never reached broadcast");
  }
  auto retiring =
      std::async(std::launch::async, [&] { return refuses(a, "retirehandoff", early, "HANDOFF_STAGE_STALE"); });
  chain.release.set_value();
  Check(paying.get() && retiring.get() && a.ctx.signer, "retirement sees the competing payment's durable reservation");
  const auto journal = a.ctx.signer->journal_snapshot();
  const auto floor = a.ctx.km->durable_cursor(0, 0);
  const auto source_backup = a.own_blob();
  const auto request = retirement(rb, stage(a, rb));
  auto delivery = invoke(a, "retirehandoff", request);
  std::string err;
  Check(!wallet_unlock(a.ctx, PASS, err) && err.starts_with("HANDOFF_SOURCE_RETIRED"), "A stays retired across unlock");
  Check(invoke(a, "retirehandoff", request).write() == delivery.write(), "locked source redelivers the pinned package");
  const auto activate = args({PASS, delivery});
  Check(refuses(c, "activatehandoff", activate, "HANDOFF_DESTINATION_MISMATCH"), "C cannot activate B's transfer");
  Check(refuses(b, "activatehandoff", args({"wrong", delivery}), "authenticate"),
        "operator must authenticate to the receiver");
  chain.synced = false;
  Check(refuses(b, "activatehandoff", activate, "HANDOFF_CHAIN_UNAVAILABLE"), "offline receiver remains locked");
  chain.synced = true;
  const uint64_t source_height = chain.count - 1;
  chain.fork_height = source_height;
  for (const uint64_t tip : {source_height, source_height + 1}) {
    chain.count = tip + 1;
    Check(refuses(b, "activatehandoff", activate, "NODE_FORKED") && !sfs::exists(b.ctx.highwater_path) &&
              !sfs::exists(b.dir / "keys/keychain"),
          "a competing fork at tip " + std::to_string(tip) + " cannot install the source checkpoint");
  }
  chain.fork_height = UINT64_MAX;
  b.ctx.vault_path = (base / "alternate.bin").string();
  Check(refuses(b, "activatehandoff", activate, "HANDOFF_VAULT_LOCATION") && !sfs::exists(b.ctx.vault_path) &&
            !sfs::exists(b.dir / "vault.bin") && !sfs::exists(b.ctx.highwater_path),
        "an installation retry refuses a different vault location before writing");
  b.ctx.vault_path.clear();
  set_crash_hook([&](const char* point) {
    if (std::string_view(point) == "post_rename" && sfs::exists(b.ctx.binding_path))
      throw std::runtime_error("install interrupted");
  });
  const bool interrupted = refuses(b, "activatehandoff", activate, "install interrupted");
  clear_crash_hook();
  Device reopened;
  reopened.reopen("B", b.dir, chain, rpc, "");
  reopened.ctx.installation_dir = b.ctx.installation_dir;
  Check(interrupted && !wallet_unlock(reopened.ctx, PASS, err) && err.starts_with("HANDOFF_AWAITING_ACTIVATION"),
        "a fresh process cannot sign from a partially materialized journal");
  // Only the installation-record write following origin.fresh can grant authority.
  bool publishing = false;
  set_crash_hook([&](const char* point) {
    if (std::string_view(point) == "pre_rename" && sfs::exists(reopened.ctx.origin_fresh_path))
      publishing = true;
    if (publishing && std::string_view(point) == "post_rename")
      throw std::runtime_error("activation reply lost");
  });
  const bool lost = refuses(reopened, "activatehandoff", activate, "activation reply lost");
  clear_crash_hook();
  Check(lost && invoke(reopened, "activatehandoff", activate)["status"].get_str() == "already_active",
        "activation survives a lost final reply");
  if (!reopened.unlock())
    throw std::runtime_error("B unlock");
  auto& w = reopened.ctx;
  Check(journal.bindings == w.signer->bindings() && floor <= w.km->durable_cursor(0, 0),
        "B inherits the reservations and cursor");
  Check(invoke(reopened, "send", first)["status"].get_str() == "recorded" && chain.broadcasts == 1,
        "same payment ID cannot spend a second time on B");
  Check(invoke(reopened, "exportmnemonic", args({PASS}))["mnemonic"].get_str() == phrase,
        "activated B can back up its phrase");
  invoke(reopened, "send", payment(1'100'000, "second"));
  const auto latest = w.signer->bindings();
  const auto next_floor = w.km->durable_cursor(0, 0);
  Check(next_floor > floor && latest.size() > journal.bindings.size(), "B signs its own payment above A's floor");
  reopened.restart();
  Check(invoke(reopened, "activatehandoff", activate)["status"].get_str() == "already_active" &&
            w.signer->bindings() == latest && w.km->durable_cursor(0, 0) == next_floor,
        "an old duplicate preserves B's newer bindings and cursor after restart");
  // Medium #1 regression: importing the retired predecessor's own backup does not freeze B.
  const auto pred_import = invoke(reopened, "vaultimport", args({hex(source_backup)}));
  Check(pred_import["conflicts"].empty() && frozen_branches_of(w).empty(),
        "importing the retired source's own backup preserves B's signing authority without freezing");
  const auto bc = invoke(reopened, "retirehandoff", retirement(rc, stage(reopened, rc)));
  Check(refuses(reopened, "activatehandoff", activate, "HANDOFF_DESTINATION_MISMATCH") &&
            !wallet_unlock(w, PASS, err) && err.starts_with("HANDOFF_SOURCE_RETIRED"),
        "the old transfer cannot reactivate retired B");
  Check(invoke(c, "activatehandoff", args({PASS, bc}))["status"].get_str() == "activated" && c.unlock() &&
            c.ctx.signer->bindings() == latest && c.ctx.km->durable_cursor(0, 0) >= next_floor,
        "C inherits the current state from B");
  // Importing an unrelated writer's backup into C must still freeze both branches.
  VaultContent unrelated;
  unrelated.writer = VaultWriter{"unrelated-writer", 1, 0, {}};
  unrelated.ranges = {{"unrelated-writer", 0, {0, LEAF_CAPACITY}}, {"unrelated-writer", 1, {0, LEAF_CAPACITY}}};
  const auto alien_blob = Vault::seal(c.ctx.vault_key, c.ctx.vault_scope(), unrelated);
  (void)invoke(c, "vaultimport", args({hex(alien_blob)}));
  Check(frozen_branches_of(c.ctx).size() == 2,
        "importing an unrelated writer's backup into an activated receiver still freezes both branches");
}
}

int main() {
  const auto base = sfs::temp_directory_path() / ("specie-handoff-move-" + std::to_string(::getpid()));
  try {
    check_move(base);
  } catch (const std::exception& e) {
    Check(false, e.what());
  }
  clear_crash_hook();
  sfs::remove_all(base);
  return g_fail ? 1 : 0;
}
