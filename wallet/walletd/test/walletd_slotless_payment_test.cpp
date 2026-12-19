// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Payment observations and exact replay after importing a binding without input slots.
#include "bbox_harness.hpp"
#include "wallet_replay.hpp"
#include "wallet_request.hpp"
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
  credit.outputs = {{50'000'000, owner, mksalt(17), 11}};
  chain.funding.height = 5;
  chain.funding.txs = {credit};
  std::string err;
  if (!source.pay(err) || chain.last_wire.empty()) {
    Check(false, "make the original payment: " + err);
    return 1;
  }
  const auto original_wire = chain.last_wire;
  chain.last_wire.clear();
  auto bindings = source.ctx.signer->bindings();
  auto& b = bindings.begin()->second;
  Check(b.input_slots == std::vector<uint32_t>{11}, "the original send used slot 11");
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
  b.input_slots = {11};
  restored.ctx.signer->adopt_bindings(bindings);
  CoinTracker unwatched;
  restored.ctx.tracker = &unwatched;
  chain.count = b.replay.expiry_height;
  check_status("recorded", true);
  prune_wire(restored.ctx, txid);
  check_status("recorded", false);
  restored.ctx.tracker = &restored.tracker;
  sfs::remove_all(base);
  return g_fail ? 1 : 0;
}
