// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// A read-only move review retains the reservation and exact wire after a lost broadcast reply.
#include "bbox_harness.hpp"
#include "handoff_state.hpp"
#include "handoff_stage.hpp"
#include "specie/wallet/sha256.h"
#include "handoff_request.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_request.hpp"
#include "wallet_state_files.hpp"
#include <crypto/hex_base.h>

using namespace specie::walletd;

struct LostReplyChain : FakeChain {
  WBlock funding, inclusion;
  std::vector<uint8_t> submitted;
  WBlock get_block(uint64_t h) override {
    if (h == funding.height)
      return funding;
    if (h == inclusion.height)
      return inclusion;
    return FakeChain::get_block(h);
  }
  Hash broadcast(const std::vector<uint8_t>& wire) override {
    submitted = wire;
    ++broadcasts;
    throw std::runtime_error("lost node reply");
  }
};

static void check_staging(Device& source, const Bip39Seed& seed, const std::string& destination) {
  auto& w = source.ctx;
  const auto path = source.dir / "handoff.stage";
  const auto source_id = w.installation_device->id;
  const auto request = make_handoff_request(seed, w.net, w.account, destination);
  std::string err;
  auto stage = [&](const std::string& dest, const std::string& auth, const std::string& id = {}) {
    UniValue args(UniValue::VARR);
    args.push_back(dest);
    args.push_back(auth);
    if (!id.empty())
      args.push_back(id);
    return source.rpc->call(w, "stagehandoff", args, err);
  };
  Check(stage(destination, "00").isNull() && !sfs::exists(path), "a bad receiver request cannot stage signing state");
  const auto first = stage(destination, request);
  if (!first.isObject()) {
    Check(false, "stage the verified source account: " + err);
    return;
  }
  std::vector<uint8_t> disk;
  Check(read_file(path.string(), disk) && first["blob_hex"].get_str() == HexStr(disk) &&
            first["status"].get_str() == "staged" && first["source_id"].get_str() == source_id &&
            first["destination_id"].get_str() == destination,
        "the returned package is the durable stage for the selected receiver");
  const auto id = first["transfer_id"].get_str();
  Check(id == HexStr(sha256(disk)) && stage(destination, request).write() == first.write(),
        "retrying an unchanged snapshot returns the identical package and ID");
  {
    JSONRPCRequest req;
    req.strMethod = "previewhandoff";
    RpcTrace lock{req};
    const auto expected = inspect_handoff_source(w, destination, request);
    const auto got = open_staged_handoff(disk, w.vault_scope(), source_id, destination, marker_seed_for(w));
    Check(got.active_receive == expected.active_receive && got.active_change == expected.active_change &&
              got.roots == expected.roots && got.floors == expected.floors &&
              got.journal.bindings == expected.journal.bindings &&
              got.journal.freezes.owners == expected.journal.freezes.owners &&
              got.journal.freezes.branches == expected.journal.freezes.branches &&
              got.journal.recovery_leaves == expected.journal.recovery_leaves &&
              got.cached_wires == expected.cached_wires && got.paid_invoices == expected.paid_invoices &&
              got.pending_spends == expected.pending_spends && got.used_coins == expected.used_coins,
          "opening the package reproduces addresses, floors, replay material, holds and freezes");
    Check(!Vault::open(w.vault_key, w.vault_scope(), disk),
          "an ordinary vault import cannot consume the staged transfer");
  }
  source.restart();
  if (!w.signer)
    return;
  w.signer->freeze_conflicts({0}, {});
  Check(stage(destination, request, id).write() == first.write(),
        "redelivery after restart returns the saved state after a later freeze");
  const auto other = std::string(32, '7');
  Check(stage(other, make_handoff_request(seed, w.net, w.account, other), id).isNull() &&
            err.find("HANDOFF_STAGE_MISMATCH") != std::string::npos,
        "a different verified receiver cannot retrieve the staged package");

  auto interrupt = [&](std::string point) {
    set_crash_hook([&](const char* where) {
      if (where == point)
        throw std::runtime_error("stage interrupted");
    });
    const auto reply = stage(destination, request);
    clear_crash_hook();
    return reply.isNull() && err.find("stage interrupted") != std::string::npos;
  };
  Check(interrupt("pre_rename") && stage(destination, request, id).write() == first.write(),
        "interruption before rename preserves the original stage");
  Check(interrupt("post_rename"), "interruption after rename releases no response");
  std::vector<uint8_t> replacement;
  Check(read_file(path.string(), replacement) && replacement != disk,
        "the newer signing state has a different transfer");
  Check(stage(destination, request, id).isNull(), "an old transfer ID cannot select newer bytes");
  const auto retry = stage(destination, request);
  Check(retry.isObject() && retry["blob_hex"].get_str() == HexStr(replacement),
        "retry after interrupted publication redelivers the installed package");
  replacement.back() ^= 1;
  atomic_write(path.string(), replacement);
  Check(stage(destination, request, HexStr(sha256(replacement))).isNull() &&
            err.find("HANDOFF_STAGE_MISMATCH") != std::string::npos && w.signer,
        "a matching checksum cannot authenticate damaged staged bytes");
}

static void check_account(const sfs::path& base) {
  Rpc rpc;
  LostReplyChain chain;
  Device source;
  Bip39Seed seed{};
  seed.fill(0x5a);
  source.setup("original", base / "original", seed, chain, rpc, "", 3);
  auto& w = source.ctx;
  w.installation_dir = base / "registry";
  if (!source.unlock()) {
    Check(false, "open the source account");
    return;
  }
  const auto owner = w.km->active_receive_address();
  WTx credit;
  credit.outputs = {{50'000'000, owner, mksalt(17), 11}};
  chain.funding.height = 5;
  chain.funding.txs = {credit};
  UniValue args(UniValue::VARR);
  OwnerRoot recipient{};
  recipient[0] = 77;
  args.push_back(encode_address(w.net, recipient));
  args.push_back(int64_t(1'000'000));
  while (args.size() < 7)
    args.push_back(NullUniValue);
  args.push_back("order-42");
  std::string err;
  (void)rpc.call(w, "send", args, err);
  if (err.find("lost node reply") == std::string::npos || chain.submitted.empty()) {
    Check(false, "submit the payment before losing the node response: " + err);
    return;
  }
  const auto bound = w.signer->find_request(payment_id_hash(UniValue("order-42"))).value();
  const auto id = std::string(32, '9');
  const auto request = make_handoff_request(seed, w.net, w.account, id);
  UniValue preview_args(UniValue::VARR);
  preview_args.push_back(id);
  preview_args.push_back(request);
  auto preview = [&]() { return rpc.call(w, "previewhandoff", preview_args, err); };

  source.restart();
  if (!w.signer)
    return;
  const auto journal = w.signer->journal_snapshot();
  const auto floor = w.km->durable_cursor(0, 0);
  const auto backup = source.own_blob();
  const auto row = preview();
  Check(row.isObject() && row["cached_payments"].isNum() && row["cached_payments"].getInt<int64_t>() == 1 &&
            row["paid_invoices"].getInt<int64_t>() >= 1 && row["receiver_verified"].get_bool(),
        "review reports the cached payment and paid commitment after restart: " + err);

  // The chain scanner can have new recovery-band evidence before its next checkpoint.
  WBlock observed;
  observed.height = chain.count;
  WTx spend;
  spend.inputs.push_back({{}, owner, DISASTER_LEAF_BEGIN + 7, 42});
  observed.txs = {spend};
  source.tracker.process_block(observed);
  w.signer->freeze_conflicts({1}, {{0, 0}});
  {
    JSONRPCRequest req;
    req.strMethod = "previewhandoff";
    RpcTrace lock{req};
    const auto state = inspect_handoff_source(w, id, request);
    Check(state.scope.account == 3 && state.scope.fingerprint == w.vault_seed_fingerprint &&
              state.scope.network == w.net && state.source == w.installation_device->id && state.destination == id &&
              state.receiver_verified,
          "snapshot identifies both installations and the account");
    Check(state.journal.bindings == journal.bindings && state.cached_wires.at(bound.dig) == chain.submitted &&
              state.used_coins.contains(bound.replay.inputs.front()) && state.paid_invoices == w.paid_invoices,
          "the snapshot keeps the identified reservation, original slots, exact bytes and payment holds");
    Check(state.journal.freezes.branches.contains(1) && state.journal.freezes.owners.contains({0, 0}) &&
              state.journal.recovery_leaves.at({0, 0}).test(7) &&
              state.floors.high_water_for(0, 0) >= DISASTER_LEAF_BEGIN + 8,
          "the snapshot includes freezes and the latest observed recovery leaf");
    Check(state.roots[0] == w.km->allocated_roots(0) && state.roots[1] == w.km->allocated_roots(1) &&
              state.active_receive == w.km->active_index() && state.active_change == w.km->change_active_index(),
          "active and allocated receive and change addresses survive the snapshot");
  }

  const auto cache = sfs::path(w.pending_dir) / (HexStr(bound.dig) + ".wire");
  atomic_write(cache.string(), {0});
  Check(preview().isNull() && err.find("HANDOFF_SOURCE_INCOMPLETE") != std::string::npos,
        "an unreadable replay record prevents review");
  sfs::remove(cache);
  Check(preview().isObject(), "a binding with original slots survives interruption before wire persistence");
  {
    auto slotless = journal;
    for (auto& [path, binding] : slotless.bindings)
      binding.input_slots.clear();
    CoinTracker history;
    history.watch_owner(owner);
    auto* original_tracker = w.tracker;
    w.tracker = &history;
    bool refused = false;
    try {
      (void)collect_handoff_wires(w, slotless);
    } catch (const std::runtime_error& e) {
      refused = std::string(e.what()).find("verified settlement") != std::string::npos;
    }
    Check(refused, "an unobserved payment with neither slots nor saved bytes prevents handoff");
    WTx payment;
    payment.txid = bound.dig;
    payment.inputs.push_back({bound.replay.inputs.front(), owner, {}, 11});
    chain.inclusion.height = 10;
    chain.inclusion.txs = {payment};
    Check(collect_handoff_wires(w, slotless).empty(), "a settled payment may have pruned its slotless replay wire");
    chain.inclusion = {};
    w.tracker = original_tracker;
  }
  const auto orphan = sfs::path(w.pending_dir) / (std::string(96, '0') + ".wire");
  atomic_write(orphan.string(), chain.submitted);
  Check(preview().isNull() && err.find("HANDOFF_SOURCE_INCOMPLETE") != std::string::npos,
        "review refuses a wire without a matching journal entry");
  sfs::rename(orphan, cache);
  sfs::rename(w.used_path, w.used_path + ".saved");
  Check(preview().isNull() && err.find("HANDOFF_SOURCE_INCOMPLETE") != std::string::npos,
        "a missing used-coin record cannot silently clear an existing hold");
  sfs::rename(w.used_path + ".saved", w.used_path);
  const auto ranges = range_store_path(w);
  sfs::rename(ranges, ranges + ".saved");
  Check(preview().isNull() && err.find("HANDOFF_SOURCE_INCOMPLETE") != std::string::npos,
        "review refuses missing local signing grants");
  sfs::rename(ranges + ".saved", ranges);
  Check(preview().isObject() && w.km->durable_cursor(0, 0) == floor && w.signer->bindings() == journal.bindings &&
            source.own_blob() == backup && chain.broadcasts == 1,
        "reviews preserve the source, backup and broadcast count");
  check_staging(source, seed, id);
  Check(w.signer && chain.broadcasts == 1, "staging and redelivery leave the source active and do not broadcast");
}

int main() {
  const auto base = sfs::temp_directory_path() / ("specie-handoff-state-" + std::to_string(::getpid()));
  check_account(base);
  sfs::remove_all(base);
  return g_fail ? 1 : 0;
}
