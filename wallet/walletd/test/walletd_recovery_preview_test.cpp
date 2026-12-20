// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Recovery quotes expose every destination output without creating a payment.
#include "bbox_harness.hpp"
#include "wallet_scan.hpp"
#include "wallet_payments.hpp"
#include "specie/wallet/fee_model.h"
#include <crypto/hex_base.h>

using namespace specie::walletd;

struct QuoteChain : FakeChain {
  WBlock receipt;
  std::map<uint64_t, WBlock> later_receipts;
  uint64_t base_fee = 0;
  uint64_t get_base_fee() override { return base_fee; }
  std::vector<WTx> pending;
  unsigned mempool_reads = 0;
  bool unavailable = false;
  bool changed = false;
  WBlock get_block(uint64_t height) override {
    if (auto it = later_receipts.find(height); it != later_receipts.end())
      return it->second;
    return height == receipt.height ? receipt : FakeChain::get_block(height);
  }
  Hash get_block_hash(uint64_t height) override {
    auto hash = get_block(height).hash;
    if (changed)
      hash[0] ^= 1;
    return hash;
  }
  std::vector<WTx> get_mempool() override {
    ++mempool_reads;
    if (unavailable)
      throw std::runtime_error("node unavailable");
    return pending;
  }
};
static void check_preview(const sfs::path& dir, Rpc& rpc) {
  QuoteChain chain;
  Device device;
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5A);
  device.setup("preview", dir, seed, chain, rpc, "primary");
  if (!device.unlock()) {
    Check(false, "open a wallet for the recovery quote");
    return;
  }
  const auto owner = device.ctx.km->active_root();
  const auto source = encode_address(Network::Regtest, owner);
  auto external = owner;
  external[0] ^= 1;
  const auto to = encode_address(Network::Regtest, external);
  std::string err;
  auto quote = [&](const std::string& dest) {
    UniValue p(UniValue::VARR);
    p.push_back(source);
    p.push_back(dest);
    return rpc.call(device.ctx, "previewrecoverysweep", p, err);
  };
  chain.receipt.height = 5;
  WTx fund;
  fund.outputs = {{uint64_t(A_MAX), owner, mksalt(51), 5}, {uint64_t(A_MAX), owner, mksalt(51), 9}};
  chain.receipt.txs = {fund};
  device.tracker.rewind_scan();
  sync_logged(device.ctx);
  const auto before = device.ctx.signer->next_leaf_for(0, 0);
  const auto result = quote(to);
  if (!result.isObject()) {
    Check(false, "obtain recovery quote: " + err);
    return;
  }
  Check(result["network"].get_str() == "regtest" && result["inputs"].size() == 2 &&
            result["inputs"][0].get_str() != result["inputs"][1].get_str() &&
            result["remaining_inputs"].getInt<int64_t>() == 0,
        "both live slots appear as separate inputs to one batch");
  const auto& outputs = result["outputs"];
  Check(outputs.size() == 2 && outputs[0]["address"].get_str() == to && outputs[1]["address"].get_str() == to &&
            outputs[0]["minimum_units"].getInt<int64_t>() + outputs[1]["minimum_units"].getInt<int64_t>() +
                    result["fee_ceiling_units"].getInt<int64_t>() ==
                2 * A_MAX,
        "every minimum receiving amount and the full fee are shown");
  Check(!quote(source).isObject() && err.find("RECOVERY_DESTINATION_OWNED") != std::string::npos,
        "refuse a destination on the recovered wallet");
  WTx contested;
  contested.inputs = {{device.tracker.coins().front().commitment, owner, DISASTER_LEAF_BEGIN + 8, 9}};
  chain.pending = {contested};
  const auto held = quote(to);
  Check(held.isObject() && held["inputs"].empty() && held["pending_inputs"].getInt<int64_t>() == 2 &&
            held["known_recovery_leaves"].getInt<int64_t>() == 1 && held["recorded_payments"].isArray() &&
            held["recorded_payments"].empty() && !held.exists("quote_id"),
        "a pending spend holds the entire twin group and records the recovery index");
  chain.pending.clear();
  const auto later = quote(to);
  Check(later.isObject() && later["known_recovery_leaves"].getInt<int64_t>() == 1,
        "an evicted recovery spend remains known");
  chain.unavailable = true;
  Check(!quote(to).isObject() && err.find("MEMPOOL_UNAVAILABLE") != std::string::npos,
        "an unavailable mempool cannot clear a quote");
  chain.unavailable = false;
  chain.changed = true;
  Check(!quote(to).isObject() && err.find("RESTORE_TIP_CHANGED") != std::string::npos,
        "reject a quote across a tip change");
  chain.changed = false;
  chain.base_fee = 4000000;
  const auto tip = chain.count - 1;
  const auto value = fee_ceiling_for(1, 1, chain.base_fee) + 2 * FLOOR_UNITS;
  WOutput twin{uint64_t(A_MAX), owner, mksalt(51), 5};
  fund.outputs = {{value, owner, mksalt(52), 3}, twin};
  chain.receipt.txs = {fund};
  WTx immature;
  immature.coinbase = true;
  immature.outputs = {{uint64_t(A_MAX), owner, mksalt(53)}};
  auto& coinbase_block = chain.later_receipts[tip - CONFIRM_DEPTH_D];
  coinbase_block.height = tip - CONFIRM_DEPTH_D;
  coinbase_block.txs = {immature};
  WTx shallow;
  twin.slot = 9;
  shallow.outputs = {twin};
  auto& tip_block = chain.later_receipts[tip];
  tip_block.height = tip;
  tip_block.txs = {shallow};
  device.tracker.rewind_scan();
  sync_logged(device.ctx);
  const auto confirmed_only = quote(to);
  Check(confirmed_only.isObject() && confirmed_only["inputs"].size() == 1 && confirmed_only["outputs"].size() == 1 &&
            confirmed_only["remaining_inputs"].getInt<int64_t>() == 3 &&
            confirmed_only["outputs"][0]["minimum_units"].getInt<int64_t>() +
                    confirmed_only["fee_ceiling_units"].getInt<int64_t>() ==
                int64_t(value),
        "only a complete confirmed group contributes to quoted batch capacity");
  Check(chain.broadcasts == 0 && device.ctx.used_coins.empty() && device.ctx.signer->size() == 0 &&
            device.ctx.signer->next_leaf_for(0, 0) == before,
        "quoting does not pay, freeze inputs or allocate signing leaves");
}

static void check_quote_review(const sfs::path& dir, Rpc& rpc) {
  QuoteChain chain;
  const auto tip = chain.count - 1;
  auto& tip_block = chain.later_receipts[tip];
  tip_block.height = tip;
  tip_block.hash[0] = 0x12;
  tip_block.hash[31] = 0xab;
  Bip39Seed seed{};
  seed.fill(0x5a);
  Device first;
  first.setup("review", dir, seed, chain, rpc, "primary");
  if (!first.unlock()) {
    Check(false, "open a wallet to compare recovery quotes");
    return;
  }
  const auto owner = first.ctx.km->active_root();
  const auto source = encode_address(Network::Regtest, owner);
  const auto to = encode_address(Network::Regtest, mksalt(47));
  WTx fund;
  fund.txid = mksalt(51);
  fund.outputs = {{1'000'000'000, owner, mksalt(5), 0}};
  chain.receipt.height = 5;
  chain.receipt.txs = {fund};
  auto rescan = [](Device& d) {
    d.tracker.rewind_scan();
    sync_logged(d.ctx);
  };
  std::string err;
  auto quote = [&](Device& d, const std::string& dest, const std::optional<std::string>& expected = std::nullopt) {
    UniValue p(UniValue::VARR);
    p.push_back(source);
    p.push_back(dest);
    if (expected)
      p.push_back(*expected);
    return rpc.call(d.ctx, "previewrecoverysweep", p, err);
  };
  rescan(first);
  const auto initial = quote(first, to);
  if (!initial["quote_id"].isStr()) {
    Check(false, "a fully placed recovery batch returns a review ID");
    return;
  }
  const auto id = initial["quote_id"].get_str();
  Check(id.size() == 64 && initial["source"].get_str() == source && initial["account"].getInt<int>() == 0 &&
            initial["tip_hash"].get_str() == "12" + std::string(60, '0') + "ab" &&
            initial["expiry_height"].getInt<uint64_t>() == tip + EXPIRY_DELTA_BLOCKS &&
            initial["input_slots"].write() == "[0]",
        "the quote identifies the account, node block, expiry and original slot zero");
  first.lock();
  Device reopened;
  reopened.reopen("reopened", dir, chain, rpc, "primary");
  if (!reopened.unlock()) {
    Check(false, "reopen the wallet for quote verification");
    return;
  }
  sync_logged(reopened.ctx);
  Check(quote(reopened, to, id).write() == initial.write(), "the same review survives a wallet restart");
  const auto cursor = reopened.ctx.signer->next_leaf_for(0, 0);
  auto refused = [&](const std::string& dest) {
    return quote(reopened, dest, id).isNull() && err.starts_with("RECOVERY_QUOTE_CHANGED:");
  };
  Check(refused(encode_address(Network::Regtest, mksalt(48))), "reject the old review for a different destination");
  const auto reads = chain.mempool_reads;
  for (const auto& malformed : {std::string{}, std::string(63, 'a'), std::string(64, 'z')})
    Check(quote(reopened, to, malformed).isNull() && err.starts_with("RECOVERY_QUOTE_ID_INVALID:"),
          "refuse a malformed quote ID");
  Check(chain.mempool_reads == reads, "malformed quote IDs fail before querying the mempool");

  auto& outputs = chain.receipt.txs.front().outputs;
  outputs[0].slot = 7;
  rescan(reopened);
  const auto moved = quote(reopened, to);
  Check(moved["inputs"].write() == initial["inputs"].write() && moved["input_slots"].write() == "[7]" && refused(to),
        "a moved singleton has the same coin selector but invalidates the review");
  outputs[0].slot = 0;
  tip_block.hash[31] ^= 1;
  rescan(reopened);
  Check(refused(to), "a different block at the same height invalidates the review");
  tip_block.hash[31] ^= 1;
  rescan(reopened);
  chain.base_fee = 4'000'000;
  Check(quote(reopened, to)["fee_ceiling_units"].write() != initial["fee_ceiling_units"].write() && refused(to),
        "a changed fee ceiling invalidates the review");
  chain.base_fee = 0;
  Check(quote(reopened, to, id).write() == initial.write(), "restoring the reviewed batch restores its ID");

  outputs[0].slot.reset();
  rescan(reopened);
  const auto missing = quote(reopened, to);
  Check(missing["inputs"].size() == 1 && !missing.exists("input_slots") && !missing.exists("quote_id") && refused(to),
        "a missing slot permits an estimate and prevents reuse of the earlier review");
  outputs[0].slot = 0;
  outputs.push_back({900'000'000, owner, mksalt(6), 0});
  rescan(reopened);
  const auto duplicate = quote(reopened, to);
  Check(duplicate["inputs"].size() == 2 && !duplicate.exists("quote_id") && refused(to),
        "two inputs at the same slot cannot produce a review ID");
  outputs.pop_back();
  rescan(reopened);

  WTx observed;
  observed.inputs = {{mksalt(55), owner, DISASTER_LEAF_BEGIN + 8, 17}};
  chain.pending = {observed};
  const auto known = quote(reopened, to);
  Check(known["known_recovery_leaves"].getInt<int>() == 1 && refused(to),
        "learning a recovery leaf invalidates an otherwise unchanged batch");
  chain.pending.clear();
  Check(quote(reopened, to, known["quote_id"].get_str()).write() == known.write(),
        "the review retains the observed recovery leaf after mempool eviction");
  Check(chain.broadcasts == 0 && reopened.ctx.used_coins.empty() && reopened.ctx.signer->size() == 0 &&
            reopened.ctx.signer->next_leaf_for(0, 0) == cursor,
        "review and recheck preserve the signing cursor, payment bindings and coins");
  reopened.lock();

  Device other;
  other.setup("different journal", dir / "independent", seed, chain, rpc, "primary");
  if (!other.unlock()) {
    Check(false, "open an independent journal to compare recovery observations");
    return;
  }
  rescan(other);
  observed.inputs[0].leaf_index = DISASTER_LEAF_BEGIN + 9;
  chain.pending = {observed};
  const auto different = quote(other, to);
  Check(different["known_recovery_leaves"].write() == known["known_recovery_leaves"].write() &&
            different["inputs"].write() == known["inputs"].write() &&
            different["outputs"].write() == known["outputs"].write() &&
            quote(other, to, known["quote_id"].get_str()).isNull() && err.starts_with("RECOVERY_QUOTE_CHANGED:"),
        "journals with equal counts but different observed leaves require separate reviews");
}

static void check_recorded_payments(const sfs::path& dir, Rpc& rpc) {
  QuoteChain chain;
  Device device;
  Bip39Seed seed{};
  seed.fill(0x5a);
  device.setup("journal", dir, seed, chain, rpc, "primary");
  if (!device.unlock()) {
    Check(false, "open a wallet to review its recovery journal");
    return;
  }
  const auto source = device.ctx.km->active_root();
  const auto change = device.ctx.km->generate_change(0);
  device.tracker.watch_owner(change);
  WTx fund;
  fund.txid = mksalt(1);
  fund.outputs = {{50'000'000, source, mksalt(2), 5}, {30'000'000, change, mksalt(3), 9}};
  chain.receipt.height = 5;
  chain.receipt.txs = {fund};
  device.tracker.rewind_scan();
  sync_logged(device.ctx);
  const auto coins = device.tracker.coins();
  const auto from = std::find_if(coins.begin(), coins.end(), [&](const Coin& c) { return c.owner == source; });
  const auto other = std::find_if(coins.begin(), coins.end(), [&](const Coin& c) { return c.owner == change; });
  if (from == coins.end() || other == coins.end()) {
    Check(false, "scan both funded addresses for the imported records");
    return;
  }
  const auto tip = chain.count - 1;
  const auto saved_destination = mksalt(4);
  auto record = [&](const Coin& coin, uint64_t expiry) {
    Tx tx;
    stamp_signing_domain(tx, Network::Regtest, tip);
    tx.inputs = {{coin}};
    tx.fee = 500'000;
    tx.expiry_height = expiry;
    tx.outputs = {{coin.amount - tx.fee, saved_destination, mksalt(5)}};
    Binding binding;
    binding.dig = node_digest(tx);
    binding.replay.network_id = tx.network_id;
    binding.replay.fork_id = tx.fork_id;
    binding.replay.fee_max = tx.fee;
    binding.replay.expiry_height = expiry;
    binding.replay.inputs = {coin.commitment};
    binding.replay.outputs = tx.outputs;
    binding.input_slots = {*coin.slot};
    return binding;
  };
  constexpr uint32_t leaf = LEAF_CAPACITY - 1;
  const auto saved = record(*from, tip + 2);
  VaultContent backup;
  backup.writer = VaultWriter{"archive", 1};
  backup.bindings.emplace(Path{0, 0, leaf}, saved);
  backup.bindings.emplace(Path{0, 0, DISASTER_LEAF_BEGIN + 4}, Binding{mksalt(6), {}});
  backup.bindings.emplace(Path{0, 0, DISASTER_LEAF_BEGIN - 1}, record(*from, tip + 1));
  backup.bindings.emplace(Path{1, 0, leaf}, record(*other, tip + 2));
  backup.recovery_leaves[{0, 0}].set(1);
  std::string err;
  if (device.import_blob(Vault::seal(device.ctx.vault_key, device.ctx.vault_scope(), backup), err) != 4) {
    Check(false, "import the passive backup with four bindings: " + err);
    return;
  }
  device.lock();
  Device reopened;
  reopened.reopen("reopened", dir, chain, rpc, "primary");
  if (!reopened.unlock()) {
    Check(false, "reopen the wallet from its durable records");
    return;
  }
  sync_logged(reopened.ctx);
  const auto cursor = reopened.ctx.km->durable_cursor(0, 0);
  const auto original = reopened.ctx.signer->bindings();
  UniValue args(UniValue::VARR);
  args.push_back(encode_address(Network::Regtest, source));
  args.push_back(encode_address(Network::Regtest, mksalt(7)));
  auto quote = [&] { return rpc.call(reopened.ctx, "previewrecoverysweep", args, err); };
  const auto first = quote();
  if (!first.isObject() || !first["recorded_payments"].isArray() || first["recorded_payments"].size() != 1) {
    Check(false, "a passive journal exposes only the selected source's recorded recovery payment: " + err);
    return;
  }
  const auto& row = first["recorded_payments"][0];
  const auto& to = row["destinations"];
  Check(first["known_recovery_leaves"].getInt<int>() == 3 && row["leaf"].getInt<int64_t>() == leaf &&
            row["txid"].get_str() == HexStr(saved.dig) && row["expiry_height"].getInt<int64_t>() == int64_t(tip + 2) &&
            row["status"].get_str() == "unobserved" && to.size() == 1 &&
            to[0].get_str() == encode_address(Network::Regtest, saved_destination),
        "the quote identifies the stored payment and its original destination after restart");
  WTx spend;
  spend.txid = saved.dig;
  spend.inputs = {{from->commitment, source, leaf, from->slot}};
  chain.pending = {spend};
  const auto reads = chain.mempool_reads;
  const auto pending = quote();
  Check(pending["recorded_payments"][0]["status"].get_str() == "pending" &&
            pending["pending_inputs"].getInt<int>() == 1 && chain.mempool_reads == reads + 1,
        "one mempool read identifies the journaled payment and its contested input");
  chain.pending.clear();
  chain.count = saved.replay.expiry_height + 1;
  sync_logged(reopened.ctx);
  Check(quote()["recorded_payments"][0]["status"].get_str() == "expired",
        "the record remains visible at its exact expiry boundary");
  auto& block = chain.later_receipts[tip + 1];
  block.height = tip + 1;
  block.txs = {spend};
  chain.count += CONFIRM_DEPTH_D;
  const auto settled_count = chain.count;
  reopened.tracker.rewind_scan();
  sync_logged(reopened.ctx);
  Check(quote()["recorded_payments"][0]["status"].get_str() == "settled",
        "a settled recovery payment stays settled past expiry");
  chain.later_receipts.clear();
  chain.count = tip + 1;
  reopened.tracker.rewind_scan();
  sync_logged(reopened.ctx);
  Check(quote().isNull() && err.starts_with("NODE_REGRESSED:") &&
            observe_payment(reopened.ctx, saved).status == "unobserved",
        "the payment is unobserved before expiry but a regressed chain cannot quote a fresh sweep");
  chain.count = settled_count;
  sync_logged(reopened.ctx);
  const auto caught_up = quote()["recorded_payments"][0];
  Check(caught_up["txid"].get_str() == HexStr(saved.dig) && caught_up["status"].get_str() == "expired",
        "once the node regains the durable height, the quote shows the expired record from the disconnected block");
  Check(chain.broadcasts == 0 && reopened.ctx.signer->bindings() == original &&
            reopened.ctx.km->durable_cursor(0, 0) == cursor,
        "reviewing prior payments preserves every binding and the signing cursor");
  WTx sibling_spends;
  sibling_spends.inputs = {{mksalt(28), change, DISASTER_LEAF_BEGIN + 1234, {}}, {mksalt(29), change, {}, {}}};
  auto& at_tip = chain.later_receipts[chain.count];
  at_tip.height = chain.count++;
  at_tip.txs = {sibling_spends};
  reopened.tracker.watch_owner(change);
  reopened.tracker.sync(chain);
  Check(!reopened.ctx.signer->recovery_records_for(1, 0).leaves.test(1234),
        "sibling leaf initially exists only in the tracker");
  Check(quote().isNull() && err.starts_with("RESTORE_UNFENCED:"),
        "a confirmed unindexed spend on the change branch blocks a receive-branch quote");
  reopened.lock();
  Check(reopened.unlock() && reopened.ctx.signer->recovery_records_for(1, 0).leaves.test(1234),
        "the quote durably retained the sibling's indexed spend even though it refused");
}

int main() {
  const auto dir = sfs::temp_directory_path() / ("specie-recovery-preview-" + std::to_string(::getpid()));
  Rpc rpc;
  check_preview(dir, rpc);
  check_recorded_payments(dir / "journal", rpc);
  check_quote_review(dir / "review", rpc);
  sfs::remove_all(dir);
  return g_fail ? 1 : 0;
}
