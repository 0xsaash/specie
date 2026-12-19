// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Payment observations and exact replay from imported signing records.
#include "bbox_harness.hpp"
#include "wallet_replay.hpp"
#include "wallet_request.hpp"
#include "wallet_scan.hpp"
#include <crypto/hex_base.h>

using namespace specie::walletd;

struct PaymentChain : FakeChain {
  WBlock funding, later;
  std::vector<WTx> mempool;
  std::vector<uint8_t> last_wire;
  WBlock get_block(uint64_t h) override {
    if (h == funding.height)
      return funding;
    if (h == later.height)
      return later;
    return FakeChain::get_block(h);
  }
  std::vector<WTx> get_mempool() override { return mempool; }
  Hash broadcast(const std::vector<uint8_t>& wire) override {
    last_wire = wire;
    return FakeChain::broadcast(wire);
  }
};

static void check_slot_zero(const KeyManager& km, ReplayReservation payment, Coin coin) {
  const auto id = coin.commitment;
  payment.binding.replay.inputs = {id};
  payment.binding.input_slots = {0};
  coin.slot.reset();
  std::map<Hash, std::vector<Coin>> observed{{id, {coin}}};
  auto resolve = [&] { return resolve_replay_inputs(km, payment, observed); };
  Check(!resolve(), "an unplaced coin cannot satisfy a slot-zero reservation");
  coin.slot = 0;
  observed[id].push_back(coin);
  const auto placed = resolve();
  Check(placed && placed->size() == 1 && placed->front().coin.slot == 0,
        "an unplaced twin leaves the actual slot-zero coin unambiguous");
  observed[id].push_back(coin);
  Check(!resolve(), "two candidates for the same commitment and slot are ambiguous");
  observed[id].pop_back();
  payment.binding.replay.inputs.push_back(id);
  payment.binding.input_slots.push_back(0);
  Check(!resolve(), "two inputs cannot claim the same slot");
}

static void check_journal_replay(const sfs::path& base, Rpc& rpc) {
  PaymentChain chain;
  Bip39Seed seed{};
  seed.fill(0x61);
  Device source;
  source.setup("payer", base / "payer", seed, chain, rpc, "primary");
  if (!source.unlock()) {
    Check(false, "open the wallet for a multi-owner payment");
    return;
  }
  const auto receive = source.ctx.km->active_receive_address();
  const auto change = source.ctx.km->generate_change(0);
  source.tracker.watch_owner(change);
  WTx credit;
  credit.txid = mksalt(30);
  credit.outputs = {{50'000'000, receive, mksalt(31), 10},
                    {50'000'000, receive, mksalt(32), 11},
                    {50'000'000, change, mksalt(33), 12}};
  chain.funding.height = 5;
  chain.funding.txs = {credit};
  UniValue send(UniValue::VARR);
  send.push_back(encode_address(Network::Regtest, mksalt(34)));
  send.push_back(int64_t(120'000'000));
  std::string err;
  const auto sent = rpc.call(source.ctx, "send", send, err);
  const auto original_wire = chain.last_wire;
  const auto original = source.ctx.signer->bindings();
  if (!sent.isObject() || original_wire.empty() || original.size() != 2 ||
      original.begin()->second.input_slots.size() != 3) {
    Check(false, "send from three slots with two distinct owners: " + err);
    return;
  }
  const std::string txid = sent["txid"].get_str();
  UniValue by_id(UniValue::VARR);
  by_id.push_back(txid);
  source.lock();

  auto check_archive = [&](const std::string& label, const std::map<Path, Binding>& bindings, bool exact) {
    const auto dir = base / label;
    Device receiver;
    receiver.setup(label, dir, seed, chain, rpc, "primary");
    if (!receiver.unlock()) {
      Check(false, label + ": open the wallet for import");
      return;
    }
    receiver.ctx.km->generate_change(0);
    VaultContent archive;
    archive.writer = VaultWriter{"archive", 1};
    archive.bindings = bindings;
    const auto blob = Vault::seal(receiver.ctx.vault_key, receiver.ctx.vault_scope(), archive);
    if (receiver.import_blob(blob, err) != int64_t(bindings.size())) {
      Check(false, label + ": import the archived payment: " + err);
      return;
    }
    receiver.lock();
    Device reopened;
    reopened.reopen(label, dir, chain, rpc, "primary");
    if (!reopened.unlock()) {
      Check(false, label + ": reopen the imported journal");
      return;
    }
    const auto tip = sync_logged(reopened.ctx);
    const auto statuses = outbound_payment_statuses(reopened.ctx, tip, std::nullopt);
    const auto status = statuses.find(txid);
    Check(status != statuses.end() && status->second.resendable == exact,
          label + ": history reports replay availability");
    const auto before = chain.broadcasts;
    const auto reserved = reopened.ctx.signer->bindings();
    const auto receive_floor = reopened.ctx.signer->next_leaf_for(0, 0);
    const auto change_floor = reopened.ctx.signer->next_leaf_for(1, 0);
    chain.last_wire.clear();
    const auto result = rpc.call(reopened.ctx, "rebroadcast", by_id, err);
    if (exact) {
      Check(err.empty() && result.size() == 1 && result[0]["status"].get_str() == "resent" &&
                chain.broadcasts == before + 1 && chain.last_wire == original_wire,
            label + ": replay after restart reproduces the original wire");
    } else {
      Check(result.isNull() && err.find("could not reconstruct") != std::string::npos && chain.broadcasts == before,
            label + ": replay by ID refuses the incomplete or ambiguous owner record");
      chain.last_wire.clear();
      const auto before_all = chain.broadcasts;
      const auto all = rpc.call(reopened.ctx, "rebroadcast", UniValue(UniValue::VARR), err);
      Check(err.empty() && all.isArray() && all.empty() && chain.last_wire.empty() && chain.broadcasts == before_all,
            label + ": replay all skips that record");
      chain.last_wire.clear();
      const auto before_cached = chain.broadcasts;
      persist_wire(reopened.ctx, txid, original_wire);
      const auto cached = rpc.call(reopened.ctx, "rebroadcast", by_id, err);
      Check(err.empty() && cached.size() == 1 && chain.broadcasts == before_cached + 1 &&
                chain.last_wire == original_wire,
            label + ": an independently saved original wire still replays");
    }
    Check(reopened.ctx.signer->bindings() == reserved && reopened.ctx.signer->next_leaf_for(0, 0) == receive_floor &&
              reopened.ctx.signer->next_leaf_for(1, 0) == change_floor,
          label + ": replay preserves every reservation and both signing cursors");
    if (exact) {
      // An existing receipt must not disguise a premature invoice write during failed reconstruction.
      prune_wire(reopened.ctx, txid);
      reopened.ctx.paid_invoices.clear();
      sfs::remove(reopened.ctx.invoices_path);
      reopened.ctx.signer->freeze_conflicts({}, {{1, 0}});
      const auto failed = rpc.call(reopened.ctx, "rebroadcast", by_id, err);
      Check(failed.isNull() && err.find("could not reconstruct") != std::string::npos &&
                reopened.ctx.paid_invoices.empty() && !sfs::exists(reopened.ctx.invoices_path),
            label + ": failure on the second owner records no paid outputs");
      persist_wire(reopened.ctx, txid, original_wire);
      Check(!outbound_payment_statuses(reopened.ctx, tip, std::nullopt).at(txid).resendable,
            label + ": a cached wire from a frozen owner is not advertised for replay");
    }
    reopened.lock();
  };

  check_archive("complete", original, true);
  auto mixed_slots = original;
  mixed_slots.begin()->second.input_slots.clear();
  check_archive("slots-on-one-record", mixed_slots, true);
  auto duplicate = original;
  auto other_leaf = original.begin()->first;
  ++other_leaf.leaf;
  duplicate.emplace(other_leaf, original.begin()->second);
  check_archive("two-leaves-for-one-owner", duplicate, false);
  auto extra = original;
  extra.emplace(Path{0, 1, 0}, original.begin()->second);
  check_archive("extra-owner", extra, false);
  auto missing = original;
  missing.erase(original.rbegin()->first);
  check_archive("missing-owner", missing, false);
}

int main() {
  const auto base = sfs::temp_directory_path() / ("specie-slotless-payment-" + std::to_string(::getpid()));
  PaymentChain chain;
  Rpc rpc;
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5A);
  Device source, restored;
  source.setup("source", base / "source", seed, chain, rpc, "primary");
  restored.setup("restored", base / "restored", seed, chain, rpc, "primary");
  if (!source.unlock() || !restored.unlock())
    return 1;
  const auto owner = source.ctx.km->active_receive_address();
  WTx credit;
  credit.txid[0] = 9;
  credit.outputs = {{50'000'000, owner, mksalt(17), 0}};
  chain.funding.height = 5;
  chain.funding.txs = {credit};
  std::string err;
  chain.funding.txs.front().outputs.front().slot.reset();
  Check(!source.pay(err) && err.find("INPUT_SLOT_REQUIRED") != std::string::npos && source.ctx.signer->size() == 0 &&
            chain.last_wire.empty() && source.ctx.used_coins.empty() && source.ctx.km->durable_cursor(0, 0) == 0,
        "an ordinary payment refuses an unplaced input before reserving or broadcasting");
  chain.funding.txs.front().outputs.front().slot = 0;
  source.tracker.rewind_scan();
  if (!source.pay(err) || chain.last_wire.empty()) {
    Check(false, "make the original payment: " + err);
    return 1;
  }
  const auto original_wire = chain.last_wire;
  chain.last_wire.clear();
  auto bindings = source.ctx.signer->bindings();
  auto& b = bindings.begin()->second;
  Check(b.input_slots == std::vector<uint32_t>{0}, "the original send used slot zero");
  check_slot_zero(*source.ctx.km, group_replay_reservations(bindings).at(0), source.tracker.coins().at(0));
  b.input_slots.clear();
  const UniValue id("order-42");
  b.request = PaymentRequest{payment_id_hash(id), {}};
  restored.ctx.signer->adopt_bindings(bindings);
  restored.ctx.outbound = source.ctx.outbound;
  const auto txid = HexStr(b.dig);
  UniValue by_id(UniValue::VARR), by_txid(UniValue::VARR);
  by_id.push_back(id);
  by_txid.push_back(txid);
  auto check_status = [&](const std::string& expected, bool resendable) {
    auto payment = rpc.call(restored.ctx, "getpaymentstatus", by_id, err);
    Check(err.empty() && payment["status"].isStr() && payment["status"].get_str() == expected,
          "payment ID reports " + expected);
    auto history = rpc.call(restored.ctx, "gethistory", UniValue(UniValue::VARR), err);
    const auto& row = history[0];
    Check(err.empty() && row["txid"].isStr() && row["txid"].get_str() == txid && row["status"].get_str() == expected &&
              row["resendable"].get_bool() == resendable,
          "history reports " + expected + (resendable ? " with exact replay" : " without replay"));
  };

  // This scan missed the original coin. The sole visible match arrived later at a different slot.
  chain.funding.height = 20;
  chain.funding.txs[0].txid[0] = 19;
  chain.funding.txs[0].outputs[0].slot = 27;
  check_status("recorded", false);
  auto replay = [&] { return rpc.call(restored.ctx, "rebroadcast", by_txid, err); };
  auto result = replay();
  Check(result.isNull() && !err.empty() && chain.last_wire.empty(), "an unseen original slot cannot be reconstructed");

  persist_wire(restored.ctx, txid, original_wire);
  check_status("recorded", true);
  WTx observed;
  observed.txid = b.dig;
  chain.mempool = {observed};
  check_status("pending", true);
  chain.mempool.clear();
  result = replay();
  Check(err.empty() && result[0]["status"].get_str() == "resent" && chain.last_wire == original_wire,
        "the cached wire replays byte-identically");
  const auto before = chain.broadcasts;
  chain.count = b.replay.expiry_height + 1;
  check_status("recorded", false);
  result = replay();
  Check(err.empty() && result[0]["status"].get_str() == "expired" && chain.broadcasts == before,
        "an expired cached wire is held locally");

  // A different transaction spending the visible twin says nothing about the missing original.
  chain.later.height = chain.count++;
  WTx other;
  other.txid[0] = 42;
  other.inputs = {{b.replay.inputs.front(), owner, 1, 27}};
  chain.later.txs = {other};
  check_status("recorded", false);

  // Seeing this txid create a wallet output establishes inclusion even without its original input.
  restored.tracker.disconnect_block(chain.later.height);
  observed.outputs = {{1'000'000, owner, mksalt(18), 51}};
  chain.later.txs = {observed};
  check_status("confirming", false);
  chain.count += CONFIRM_DEPTH_D;
  check_status("settled", false);
  Check(chain.broadcasts == before && restored.ctx.signer->size() == 1, "status lookups preserve the reservation");

  // Even a reservation with known slots can precede the wallet's scan of its owners.
  b.input_slots = {0};
  restored.ctx.signer->adopt_bindings(bindings);
  CoinTracker unwatched;
  restored.ctx.tracker = &unwatched;
  chain.count = b.replay.expiry_height;
  check_status("recorded", true);
  restored.ctx.net = Network::Mainnet;
  Check(!outbound_payment_statuses(restored.ctx, chain.count - 1, std::nullopt).at(txid).resendable,
        "a cached payment outside the prospective network domain is not resendable");
  restored.ctx.net = Network::Regtest;
  restored.ctx.frozen_branches.insert(0);
  check_status("recorded", false);
  restored.ctx.frozen_branches.clear();
  prune_wire(restored.ctx, txid);
  check_status("recorded", false);
  restored.ctx.tracker = &restored.tracker;
  chain.funding.txs[0].outputs[0].slot.reset();
  other.inputs[0].slot.reset();
  chain.later.height = chain.funding.height + 1;
  chain.later.txs = {other};
  restored.tracker.rewind_scan();
  check_status("recorded", false);
  check_journal_replay(base / "archives", rpc);
  sfs::remove_all(base);
  return g_fail ? 1 : 0;
}
