// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Recovery preserves signing leaves disclosed by pending spends even if the node later drops them.
#include "bbox_harness.hpp"

struct RecoveryChain : FakeChain {
  WBlock block;
  std::vector<WTx> pending;
  uint64_t get_block_count() override { return 1; }
  WBlock get_block(uint64_t h) override {
    if (h != 0)
      throw std::runtime_error("unknown height");
    return block;
  }
  Hash get_best_block_hash() override { return block.hash; }
  std::vector<WTx> get_mempool() override { return pending; }
};

int main() {
  const auto dir = sfs::temp_directory_path() / ("wallet-mempool-fence-" + std::to_string(getpid()));
  RecoveryChain chain;
  chain.block.hash = mksalt(1);
  Rpc rpc;
  Bip39Seed seed{};
  seed.fill(0x51);
  Device wallet;
  wallet.setup("wallet", dir, seed, chain, rpc, "local");
  if (!wallet.unlock())
    return 1;
  const auto owner = wallet.ctx.km->active_root();
  WTx fund;
  fund.txid = mksalt(2);
  fund.outputs = {{100000, owner, mksalt(3)}, {150000, owner, mksalt(4)}};
  chain.block.txs = {fund};
  auto pending_spend = [&](const WOutput& coin, std::optional<uint32_t> leaf) {
    WInput input;
    input.owner = coin.owner;
    input.leaf_index = leaf;
    Check(specie_commit(coin.amount, coin.owner.data(), coin.salt.data(), input.commitment.data()) == SPECIE_SIG_VALID,
          "compute the spent coin commitment");
    WTx tx;
    tx.txid = coin.salt;
    tx.inputs = {input};
    return tx;
  };
  std::string err;
  auto restore = [&]() {
    UniValue params(UniValue::VARR);
    params.push_back(true);
    return rpc.call(wallet.ctx, "rescan", std::move(params), err);
  };
  chain.pending = {pending_spend(fund.outputs[0], std::nullopt)};
  Check(restore().isNull() && err.find("RESTORE_UNFENCED") != std::string::npos && !wallet.ctx.restore_fence_applied,
        "an owned pending spend without a leaf cannot complete restore");

  chain.pending[0].inputs[0].leaf_index = 1234;
  // With a qualifying vault, the expected fence is precisely the observed leaf plus one.
  wallet.ctx.vault_synced = true;
  auto result = restore();
  Check(result.isObject() && result["quarantined_coins"].getInt<int>() == 2 &&
            wallet.ctx.highwater.high_water_for(0, 0) == 1235,
        "pending spend both quarantines its owner and checkpoints its leaf");
  chain.pending.clear();
  wallet.lock();
  Device reopened;
  reopened.reopen("wallet", dir, chain, rpc, "local");
  if (!reopened.unlock())
    return 1;
  Check(reopened.ctx.signer->next_leaf_for(0, 0) == 1235 && reopened.ctx.highwater.high_water_for(0, 0) == 1235,
        "eviction and restart preserve the pending spend's leaf floor");

  (void)specie::walletd::enroll_device(reopened.ctx, "peer", 128);
  chain.pending = {pending_spend(fund.outputs[0], 1500), pending_spend(fund.outputs[1], LEAF_CAPACITY - 1)};
  UniValue params(UniValue::VARR);
  params.push_back(true);
  result = rpc.call(reopened.ctx, "rescan", std::move(params), err);
  Check(result.isObject() && reopened.ctx.highwater.high_water_for(0, 0) == 1501 &&
            reopened.ctx.signer->next_leaf_for(0, 0) == 1501,
        "the local pending leaf raises the floor while the peer's higher leaf stays in its own range");
  reopened.lock();
  sfs::remove_all(dir);
  return g_fail ? 1 : 0;
}
