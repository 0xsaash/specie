// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Restart after a durable binding but before the separate used-coin record is written.
#include "bbox_harness.hpp"
#include "wallet_scan.hpp"
#include "wallet_spend.hpp"

using namespace specie::walletd;

struct FundingChain : FakeChain {
  WBlock funding;
  WBlock get_block(uint64_t height) override {
    return height == funding.height ? funding : FakeChain::get_block(height);
  }
};

static void check_restart(const sfs::path& dir, FundingChain& chain, Rpc& rpc) {
  Device original;
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5A);
  original.setup("original", dir, seed, chain, rpc, "primary");
  Check(original.unlock(), "open the original wallet");
  if (!original.ctx.signer)
    return;

  chain.funding.height = 5;
  WTx credit;
  credit.outputs = {{50'000'000, original.ctx.km->active_receive_address(), mksalt(17)}};
  chain.funding.txs = {credit};
  original.tracker.process_block(chain.funding);

  // The key file is an ordinary file. Opening a child beneath it must fail even as root.
  original.ctx.used_path = (dir / "seed.enc" / "used.dat").string();
  Tx reserved;
  original.ctx.digest = [&](const Tx& tx) {
    reserved = tx;
    return node_digest(tx);
  };
  std::string err;
  Check(!original.pay(err) && err.find("atomic_file: open temp") != std::string::npos,
        "the interrupted payment reports a storage failure");
  Check(chain.broadcasts == 0 && original.ctx.signer->size() == 1 && !sfs::exists(dir / "used.dat"),
        "the reservation reached disk before the freeze cache or a broadcast");
  if (reserved.inputs.size() != 1 || original.ctx.signer->size() != 1)
    return;
  const auto digest = node_digest(reserved);
  original.lock();

  Device replacement;
  replacement.reopen("restarted", dir, chain, rpc, "primary");
  Check(replacement.unlock(), "reopen the same installation");
  if (!replacement.ctx.signer)
    return;
  auto& w = replacement.ctx;
  sync_logged(w);
  const auto& coin = reserved.inputs.front().coin;
  Check(!w.used_coins.count(coin.commitment) && coin_bound_in_replay(w, coin.commitment),
        "only the binding journal records the input reservation");
  const auto before = w.signer->next_leaf_for(0, 0);
  Tx different = reserved;
  different.outputs.front().salt = mksalt(39);
  bool refused = false;
  try {
    (void)PreparedSpend::sign(w, different, SpendKind::Payment, chain.count - 1, false);
  } catch (const UniValue& e) {
    refused = e["message"].get_str().starts_with("COIN_FROZEN");
  }
  Check(refused && w.signer->size() == 1 && w.signer->next_leaf_for(0, 0) == before,
        "the signing service preserves the original reservation across restart");
  UniValue replay(UniValue::VARR);
  replay.push_back(hex(std::vector<uint8_t>(digest.begin(), digest.end())));
  const auto result = rpc.call(w, "rebroadcast", std::move(replay), err);
  Check(err.empty() && result.isArray() && result.size() == 1 && result[0]["status"].get_str() == "resent" &&
            chain.broadcasts == 1 && w.signer->next_leaf_for(0, 0) == before,
        "the original payment still replays without allocating a leaf: " + err);
}

int main() {
  const auto dir = sfs::temp_directory_path() / ("specie-reservation-restart-" + std::to_string(::getpid()));
  FundingChain chain;
  Rpc rpc;
  check_restart(dir, chain, rpc);
  sfs::remove_all(dir);
  return g_fail ? 1 : 0;
}
