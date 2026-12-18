// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests receive retirement and gap-limit-one discovery through the production wallet RPCs.
#include "bbox_harness.hpp"
#include "specie/wallet/bip39.h"
#include <crypto/hex_base.h>
#include <tx/transaction.hpp>

struct ReceiptChain : FakeChain {
  std::vector<WBlock> blocks;
  bool network_known = true;
  NodeStatus node_status() override { return network_known ? FakeChain::node_status() : NodeStatus{}; }
  std::vector<WTx> mempool;
  std::vector<uint8_t> last_wire;
  Hash broadcast(const std::vector<uint8_t>& wire) override {
    last_wire = wire;
    return FakeChain::broadcast(wire);
  }
  void append(std::vector<WTx> txs) {
    WBlock block;
    block.height = blocks.size();
    block.prev_hash = blocks.empty() ? Hash{} : blocks.back().hash;
    block.hash = mksalt(uint8_t(block.height + 1));
    block.txs = std::move(txs);
    blocks.push_back(std::move(block));
  }
  uint64_t get_block_count() override { return blocks.size(); }
  WBlock get_block(uint64_t h) override { return blocks.at(h); }
  Hash get_best_block_hash() override { return blocks.back().hash; }
  std::vector<WTx> get_mempool() override { return mempool; }
};

static void check_reserve(const sfs::path& dir, Rpc& rpc) {
  ReceiptChain chain;
  chain.append({});
  Device wallet;
  Bip39Seed seed{};
  seed.fill(0x52);  // Seed of the saved near-reserve tree.
  // Key generation records the owner root before the signing tree is needed.
  const auto unused = dir / "unspent-tree";
  sfs::create_directories(unused);
  {
    auto keys = KeyManager::open(unused.string(), seed, 0);
    keys.generate(0);
    WalletContext display;
    display.km = &keys;
    std::string error;
    const auto result = rpc.call(display, "getaddress", UniValue(UniValue::VARR), error);
    Check(result.isObject() && !result["at_reserve"].get_bool() && !sfs::exists(unused / "tree0"),
          "displaying an unused address leaves its signing tree uncreated");
  }
  wallet.setup("reserve", dir, seed, chain, rpc, "reserve-device");
  if (!wallet.unlock()) {
    Check(false, "initialize the wallet's durable ranges before restoring its saved tree");
    return;
  }
  wallet.lock();
  sfs::copy_file(SPECIE_SWEEP_TREE_FIXTURE, dir / "keys" / "tree0", sfs::copy_options::overwrite_existing);
  if (!wallet.unlock()) {
    Check(false, "unlock the wallet with its near-reserve tree");
    return;
  }
  std::string error;
  const auto owner = wallet.ctx.km->active_root();
  const auto address = encode_address(wallet.ctx.net, owner);
  auto check_display = [&](bool at_reserve, const char* message) {
    const auto result = rpc.call(wallet.ctx, "getaddress", UniValue(UniValue::VARR), error);
    Check(result.isObject() && result["address"].get_str() == address &&
              result["owner_root_hex"].get_str() == HexStr(owner) && result["address_index"].getInt<int>() == 0 &&
              result["at_reserve"].get_bool() == at_reserve && !wallet.ctx.km->next_ready(),
          message);
  };
  check_display(false, "above the reserve, display returns the current address");
  wallet.ctx.km->apply_leaf_fence(0, 0, LEAF_CAPACITY - LEAF_RESERVE_R);
  wallet.ctx.chain = nullptr;
  check_display(true, "at the reserve, display works offline");
  wallet.ctx.chain = &chain;

  WTx payment;
  payment.outputs = {{50000, owner, mksalt(31)}};
  chain.append({payment});
  wallet.tracker.sync(chain);
  check_display(true, "a confirmed receipt does not rotate the displayed address");
  chain.blocks.pop_back();
  wallet.tracker.sync(chain);
  check_display(true, "the current address stays visible after a reorg removes its only payment");
  for (const std::string method : {"getnewaddress", "rotateaddress", "createinvoice"}) {
    UniValue params(UniValue::VARR);
    if (method == "createinvoice")
      params.push_back(50000);
    Check(rpc.call(wallet.ctx, method.c_str(), std::move(params), error).isNull() &&
              error.starts_with("ADDRESS_NOT_RECEIVED"),
          method + " protects reserve-driven retirement");
  }
  Check(wallet.ctx.km->active_index() == 0 && !wallet.ctx.km->next_ready(), "reserve refusal leaves index zero active");
  chain.append({payment});
  const auto next = rpc.call(wallet.ctx, "getnewaddress", UniValue(UniValue::VARR), error);
  Check(next.isObject() && next["address_index"].getInt<int>() == 1, "a receipt allows reserve-driven retirement");
  wallet.lock();
}

int main() {
  const auto base = sfs::temp_directory_path() / ("wallet-receive-gap-" + std::to_string(getpid()));
  const std::string phrase =
      "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
  Rpc rpc;
  check_reserve(base / "reserve", rpc);
  ReceiptChain chain;
  chain.append({});
  Device wallet;
  wallet.setup("original", base / "original", bip39_to_seed(phrase), chain, rpc, "");
  if (!wallet.unlock())
    return 1;
  const auto first = wallet.ctx.km->active_root();
  std::string error;
  auto rotate = [&] { return rpc.call(wallet.ctx, "rotateaddress", UniValue(UniValue::VARR), error); };
  WTx payment;
  payment.txid = mksalt(10);
  payment.outputs = {{50000, first, mksalt(5)}};
  chain.mempool = {payment};
  for (int i = 0; i < 2; ++i) {
    Check(rotate().isNull() && error.starts_with("ADDRESS_NOT_RECEIVED"),
          "a mempool payment cannot authorize rotation");
  }
  wallet.restart();
  if (!wallet.ctx.km)
    return 1;
  Check(wallet.ctx.km->active_index() == 0 && !wallet.ctx.km->next_ready(),
        "refusals allocate no successor across restart");
  chain.append({payment});
  wallet.tracker.sync(chain);
  chain.blocks.back().txs.clear();
  chain.blocks.back().hash = mksalt(20);
  Check(rotate().isNull() && error.starts_with("ADDRESS_NOT_RECEIVED"),
        "a disconnected receipt cannot authorize rotation");

  chain.mempool.clear();
  chain.append({payment});
  WTx spend;
  Hash commitment{};
  Check(specie_commit(50000, first.data(), mksalt(5).data(), commitment.data()) == SPECIE_SIG_VALID,
        "valid receipt commitment");
  spend.txid = mksalt(11);
  spend.inputs = {{commitment, first, 3}};
  chain.append({spend});
  chain.network_known = false;
  Check(rotate().isNull() && error.starts_with("NODE_CHAIN_UNKNOWN") && wallet.ctx.km->active_index() == 0,
        "an unidentified chain cannot authorize rotation even with a receipt");
  Check(rpc.call(wallet.ctx, "getaddress", UniValue(UniValue::VARR), error).isObject() && error.empty(),
        "the current receive address remains readable without network identity");
  chain.network_known = true;
  auto result = rotate();
  Check(result.isObject() && result["address_index"].getInt<int>() == 1,
        "a spent receipt permits exactly one rotation: " + error);
  if (!result.isObject())
    return 1;
  const auto second = wallet.ctx.km->active_root();
  Check(rotate().isNull() && error.starts_with("ADDRESS_NOT_RECEIVED"), "the successor needs its own receipt");
  WTx second_payment;
  second_payment.txid = mksalt(12);
  second_payment.outputs = {{75000, second, mksalt(6)}};
  chain.append({second_payment});
  while (chain.blocks.size() < 12)
    chain.append({});
  const auto fork_height = chain.blocks.size() - 1;
  chain.append({});
  WRelease release;
  release.amount = 4000000;
  release.owner = second;
  release.salt = mksalt(17);
  release.slot = 57;
  chain.blocks.back().releases = {release};
  Hash released{};
  Check(specie_commit(release.amount, second.data(), release.salt.data(), released.data()) == SPECIE_SIG_VALID,
        "valid release opening");
  wallet.tracker.sync(chain);
  Check(wallet.tracker.balance(fork_height + 1).confirmed == 75000 + release.amount &&
            wallet.tracker.balance(fork_height + 1).immature == 0,
        "release is credited immediately without coinbase maturity");
  wallet.lock();

  Device restored;
  sfs::create_directories(base / "restored" / "keys");
  restored.reopen("phrase only", base / "restored", chain, rpc, "");
  UniValue import(UniValue::VARR);
  import.push_back(phrase);
  import.push_back(PASS);
  import.push_back(false);
  import.push_back(true);
  const auto imported = rpc.call(restored.ctx, "importmnemonic", std::move(import), error);
  Check(imported.isObject(), "import phrase into an empty wallet directory: " + error);
  UniValue scan(UniValue::VARR);
  scan.push_back(true);
  result = rpc.call(restored.ctx, "rescan", std::move(scan), error);
  Check(
      result.isObject() && result["highest_receive_index"].getInt<int>() == 1 &&
          result["balance_units"].getInt<int64_t>() == 75000 + release.amount &&
          restored.ctx.km->active_root() == second,
      "phrase-only discovery crosses spent index zero and recovers the ordinary payment and bridge release at index one: " +
          error);
  Check(restored.ctx.km && restored.ctx.km->tree_for(0, 1).cursor() == TIER2_RESTORE_LEAF_STRIDE,
        "recovery fences the successor");
  restored.lock();
  for (uint64_t i = 0; i < CONFIRM_DEPTH_D; ++i)
    chain.append({});
  if (!wallet.unlock())
    return 1;
  wallet.tracker.sync(chain);
  const bool sent = wallet.pay(error, HexStr(released));
  Check(sent, "send spends the bridge release by commitment: " + error);
  specie::tx::SpecieTransaction wire;
  Check(specie::tx::Deserialize(chain.last_wire, wire) && wire.inputs.size() == 1 &&
            wire.inputs[0].index == release.slot && wire.inputs[0].amount == release.amount &&
            wire.inputs[0].owner == second && wire.inputs[0].salt == release.salt,
        "signed wire carries the release's opening and placement slot");
  WTx confirmed;
  confirmed.txid = mksalt(18);
  confirmed.inputs = {{released, second, 0, release.slot}};
  chain.append({confirmed});
  wallet.tracker.sync(chain);
  Check(wallet.tracker.live_count(released) == 0, "confirmed input consumes the release");
  chain.blocks.resize(fork_height + 1);
  wallet.tracker.sync(chain);
  const auto coins = wallet.tracker.coins();
  Check(std::none_of(coins.begin(), coins.end(), [&](const Coin& c) { return c.commitment == released; }) &&
            wallet.tracker.balance(fork_height).confirmed == 75000,
        "disconnecting the release and its spend removes only the release balance");
  wallet.lock();
  sfs::remove_all(base);
  return g_fail ? 1 : 0;
}
