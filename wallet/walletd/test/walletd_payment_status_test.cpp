// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that each outbound tx has one truthful status in gethistory.
// The status derives from the wallet's verified state (scanned tip, reorg-safe tracker, bindings); the
// node mempool may only move a row between pending and dropped. Drives the real send and gethistory
// handlers through the RPC table and pins every transition: send -> pending -> dropped (mempool empty)
// -> confirming (included, shallow) -> settled (depth D, equal to settled_spend_txids) -> reorg
// un-spends -> dropped again -> expired (release height).
// Also checks that a legacy outbound row with no binding reads unknown, and that an unreadable node
// reads pending with Resend still offered.
#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"
#include "real_chain_client.hpp"
#include "node_tx.hpp"
#include "specie/wallet/abi.h"
#include "specie/wallet/address.h"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/salt_source.h"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <univalue.h>
#include <unistd.h>
#include <any>
#include <array>
#include <cstdio>
#include <filesystem>
#include <optional>
#include <set>
#include <string>
#include <vector>
namespace sfs = std::filesystem;
using namespace specie::wallet;
using specie::walletd::WalletContext;
using specie::walletd::EXPIRY_RELEASE_MARGIN_BLOCKS;
static int g_fail = 0;
static void Check(bool c, const std::string& w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w.c_str());
  if (!c)
    ++g_fail;
}
static Salt mksalt(uint8_t tag) {
  Salt s{};
  for (int b = 0; b < 48; ++b)
    s[b] = (b % 4 == 3) ? 0 : uint8_t((tag * 7 + b * 3 + 1) % 251);
  return s;
}
class CounterSalt : public SaltSource {
public:
  Salt next() override { return mksalt(uint8_t(0x40 + ctr_++)); }
  uint32_t ctr_ = 0;
};
static std::string hx(const Hash& h) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (auto b : h) {
    s += d[b >> 4];
    s += d[b & 15];
  }
  return s;
}
struct FakeChain : public specie::wallet::test::RegtestChainClient {
  uint64_t count = 200;
  int broadcasts = 0;
  std::vector<uint8_t> last_wire;
  std::optional<WBlock> funding;
  std::vector<WTx> mempool;
  bool mempool_unreadable = false;
  bool network_known = true;
  NodeStatus node_status() override { return network_known ? RegtestChainClient::node_status() : NodeStatus{}; }
  UniValue fee_header{UniValue::VOBJ};
  uint64_t get_base_fee() override { return specie::walletd::base_fee_from_header(fee_header); }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t get_block_count() override { return count; }
  Hash get_best_block_hash() override {
    Hash h{};
    h[0] = 0x13;
    return h;
  }
  WBlock get_block(uint64_t h) override {
    if (funding && funding->height == h)
      return *funding;
    WBlock b;
    b.height = h;
    return b;
  }
  CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
  Hash broadcast(const std::vector<uint8_t>& wire) override {
    last_wire = wire;
    Hash h{};
    h[0] = uint8_t(++broadcasts);
    return h;
  }
  std::vector<WTx> get_mempool() override {
    if (mempool_unreadable)
      throw std::runtime_error("node down");
    return mempool;
  }
};
struct Rpc {
  CRPCTable table;
  Rpc() {
    specie::walletd::RegisterWalletRpc(table);
    SetRPCWarmupFinished();
  }
  UniValue call(WalletContext& ctx, const char* method, UniValue params, std::string& err) {
    JSONRPCRequest req;
    req.strMethod = method;
    req.params = std::move(params);
    req.context = std::any(static_cast<WalletContext*>(&ctx));
    err.clear();
    try {
      return table.execute(req);
    } catch (const UniValue& e) {
      err = e["message"].isStr() ? e["message"].get_str() : e.write();
    } catch (const std::exception& e) {
      err = std::string("std::exception: ") + e.what();
    }
    return UniValue();
  }
};
static UniValue row_for(const UniValue& hist, const std::string& txid) {
  for (size_t i = 0; i < hist.size(); ++i)
    if (hist[i]["txid"].get_str() == txid && hist[i]["direction"].get_str() == "out")
      return hist[i];
  return UniValue();
}
static void configure(WalletContext& ctx,
                      const sfs::path& dir,
                      FakeChain& chain,
                      CoinTracker& tracker,
                      CounterSalt& salts) {
  ctx.net = Network::Regtest;
  ctx.seed_path = (dir / "seed.enc").string();
  ctx.keys_dir = (dir / "keys").string();
  ctx.origin_fresh_path = (dir / "keys" / "origin.fresh").string();
  ctx.binding_path = (dir / "bindings.dat").string();
  ctx.used_path = (dir / "used.dat").string();
  ctx.pending_dir = (dir / "pending").string();
  ctx.highwater_path = (dir / "keys" / "highwater").string();
  ctx.vault_path = (dir / "vault.bin").string();
  ctx.vault_location_path = (dir / "vault.location").string();
  ctx.vault_synced_path = (dir / "vault.synced").string();
  ctx.history_path = (dir / "history.dat").string();
  ctx.account = 0;
  ctx.chain = &chain;
  ctx.tracker = &tracker;
  ctx.salts = &salts;
  ctx.digest = specie::walletd::node_digest;
  ctx.serialize_signed = specie::walletd::node_serialize;
}

// Stop send after the binding is durable but before it can store or broadcast the wire.
static void check_interrupted_send(Rpc& rpc,
                                   WalletContext& original,
                                   const sfs::path& dir,
                                   FakeChain& chain,
                                   const std::string& passphrase,
                                   const std::string& recipient,
                                   bool twins) {
  std::string err;
  std::vector<uint8_t> expected_wire;
  Hash txid{};
  original.serialize_signed = [&](const SignedTx& tx) -> std::vector<uint8_t> {
    expected_wire = specie::walletd::node_serialize(tx);
    txid = tx.txid;
    throw std::runtime_error("interrupted before wire persistence");
  };
  UniValue payment(UniValue::VARR);
  payment.push_back(recipient);
  payment.push_back(int64_t(1'000'000));
  rpc.call(original, "send", payment, err);
  Check(err.find("interrupted before wire persistence") != std::string::npos && !expected_wire.empty(),
        "send reached serialization of the signed payment");
  Check(chain.broadcasts == 0 && !sfs::exists(dir / "pending" / (hx(txid) + ".wire")),
        "no broadcast or pending wire before restart");
  specie::walletd::wallet_lock(original);

  WalletContext reopened;
  CoinTracker tracker;
  CounterSalt salts;
  configure(reopened, dir, chain, tracker, salts);
  if (!specie::walletd::wallet_unlock(reopened, passphrase, err)) {
    Check(false, "reopen same wallet: " + err);
    return;
  }
  specie::walletd::load_durable_state(reopened);
  const Path path{0, 0, 0};
  Check(reopened.signer->size() == 1 && reopened.signer->is_bound(path) == txid,
        "the original leaf and digest survived restart");
  const auto cursor = reopened.signer->next_leaf_for(0, 0);
  UniValue replay(UniValue::VARR);
  replay.push_back(hx(txid));
  const auto result = rpc.call(reopened, "rebroadcast", replay, err);
  Check(err.empty() && result.isArray() && result.size() == 1 && result[0]["status"].get_str() == "resent",
        "rebroadcast by txid after restart: " + err);
  Check(chain.broadcasts == 1 && chain.last_wire == expected_wire, "only the identical signed payment was broadcast");
  Check(cursor == 1 && reopened.signer->next_leaf_for(0, 0) == cursor && reopened.signer->size() == 1,
        "exact replay consumes no leaf or new binding");
  if (twins) {
    chain.funding->txs.at(0).outputs.at(0).slot = 99;
    tracker.rewind_scan();
    (void)rpc.call(reopened, "rebroadcast", replay, err);
    Check(!err.empty() && chain.broadcasts == 1 && reopened.signer->next_leaf_for(0, 0) == cursor,
          "a different placement cannot be substituted into the original payment");
  }
  specie::walletd::wallet_lock(reopened);
}
int main(int argc, char** argv) {
  const sfs::path dir = sfs::temp_directory_path() / ("specie_wd_paystatus_" + std::to_string(::getpid()));
  sfs::remove_all(dir);
  sfs::create_directories(dir / "keys");
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5A);
  const std::string PASS = "correct horse";
  {
    std::vector<uint8_t> payload{'S'};
    payload.insert(payload.end(), seed.begin(), seed.end());
    at_rest_write((dir / "seed.enc").string(), PASS, payload);
  }
  FakeChain chain;
  CoinTracker tracker;
  CounterSalt salts;
  WalletContext ctx;
  configure(ctx, dir, chain, tracker, salts);
  std::string err;
  {
    std::string ce;
    Check(specie::walletd::declare_wallet_creation(ctx, seed, ce),
          "declare the wallet's creation before its first unlock");
  }
  Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km && ctx.signer, "unlock (keygen)");
  if (!ctx.km) {
    std::printf("FATAL: %s\n", err.c_str());
    return 1;
  }
  const OwnerRoot R = ctx.km->active_receive_address();
  tracker.watch_owner(R);
  const bool twins = argc == 2 && std::string(argv[1]) == "--restart-with-twins";
  WBlock b5;
  b5.height = 5;
  {
    WTx t;
    t.outputs = {{50'000'000, R, mksalt(1), 0}};
    if (twins) {
      t.outputs[0].slot = 11;
      t.outputs.push_back({50'000'000, R, mksalt(1), 27});
    }
    b5.txs = {t};
  }
  tracker.process_block(b5);
  Hash coin{};
  specie_commit(50'000'000, R.data(), mksalt(1).data(), coin.data());
  Rpc rpc;
  OwnerRoot dest{};
  dest[0] = 0x99;
  dest[1] = 0x11;
  const std::string to = encode_address(Network::Regtest, dest);
  if (twins || (argc == 2 && std::string(argv[1]) == "--restart-before-broadcast")) {
    chain.funding = b5;
    chain.fee_header.pushKV("basefee", 0);
    check_interrupted_send(rpc, ctx, dir, chain, PASS, to, twins);
    sfs::remove_all(dir);
    return g_fail ? 1 : 0;
  }
  auto hist = [&] {
    std::string e;
    UniValue h = rpc.call(ctx, "gethistory", UniValue(UniValue::VARR), e);
    if (!e.empty())
      std::printf("      gethistory error: %s\n", e.c_str());
    return h;
  };

  const auto cursor = ctx.km->tree_for(0, 0).cursor();
  const auto bindings = ctx.signer->size();
  auto check_fee_refusal = [&](bool manual_fee) {
    std::string e;
    UniValue p(UniValue::VARR);
    p.push_back(to);
    p.push_back(int64_t(1'000'000));
    if (manual_fee) {
      p.push_back(UniValue());
      p.push_back(int64_t(100'000));
    }
    const auto result = rpc.call(ctx, "send", std::move(p), e);
    Check(result.isNull() && e.find("BASE_FEE_UNAVAILABLE") != std::string::npos && chain.broadcasts == 0 &&
              ctx.signer->size() == bindings && ctx.km->tree_for(0, 0).cursor() == cursor && ctx.used_coins.empty(),
          "a failed fee read refuses the send before binding a leaf, freezing inputs or broadcasting");
  };
  check_fee_refusal(false);
  chain.fee_header.pushKV("basefee", "bad");
  check_fee_refusal(true);
  chain.fee_header = UniValue(UniValue::VOBJ);
  chain.fee_header.pushKV("basefee", 0);
  chain.network_known = false;
  {
    std::string e;
    UniValue p(UniValue::VARR);
    p.push_back(to);
    p.push_back(int64_t(1'000'000));
    const auto result = rpc.call(ctx, "send", p, e);
    Check(result.isNull() && e.find("NODE_CHAIN_UNKNOWN") != std::string::npos && chain.broadcasts == 0 &&
              ctx.signer->size() == bindings && ctx.km->tree_for(0, 0).cursor() == cursor && ctx.used_coins.empty(),
          "a synced node with unknown network cannot authorize a new signing leaf");
  }
  chain.network_known = true;

  std::printf("\n[0] buildtx preview carries expiry_height + expiry_window_blocks\n");
  {
    std::string e;
    UniValue p(UniValue::VARR);
    p.push_back(to);
    p.push_back(int64_t(1'000'000));
    const UniValue r = rpc.call(ctx, "buildtx", std::move(p), e);
    Check(!r.isNull() && e.empty(), "buildtx preview");
    Check(r.exists("expiry_height") &&
              r["expiry_height"].getInt<int64_t>() == int64_t((chain.count - 1) + EXPIRY_DELTA_BLOCKS),
          "preview expiry_height = tip + EXPIRY_DELTA");
    Check(r.exists("expiry_window_blocks") &&
              r["expiry_window_blocks"].getInt<int64_t>() == int64_t(EXPIRY_DELTA_BLOCKS),
          "preview expiry_window_blocks = EXPIRY_DELTA");
  }

  std::printf("\n[1] send -> pending (in the node mempool)\n");
  std::string txid;
  {
    std::string e;
    UniValue p(UniValue::VARR);
    p.push_back(to);
    p.push_back(int64_t(1'000'000));
    const UniValue r = rpc.call(ctx, "send", std::move(p), e);
    Check(!r.isNull() && e.empty() && chain.broadcasts == 1, "send broadcast");
    txid = r["txid"].get_str();
  }
  const uint64_t tip0 = chain.count - 1;
  const uint64_t expiry = tip0 + EXPIRY_DELTA_BLOCKS;
  const auto original_wire = chain.last_wire;
  const auto next_leaf = ctx.signer->next_leaf_for(0, 0);
  auto replay_status = [&](bool all = false) -> std::string {
    UniValue p(UniValue::VARR);
    if (!all)
      p.push_back(txid);
    const auto result = rpc.call(ctx, "rebroadcast", std::move(p), err);
    if (!err.empty() || !result.isArray() || result.size() != 1)
      return "unexpected replay response: " + err;
    return result[0]["status"].get_str();
  };
  {
    WTx m;
    const std::vector<unsigned char> tb = ParseHex(txid);
    std::copy(tb.begin(), tb.end(), m.txid.begin());
    chain.mempool = {m};
  }
  {
    const UniValue row = row_for(hist(), txid);
    Check(!row.isNull(), "gethistory has the outbound row");
    Check(row["status"].get_str() == "pending", "status = pending while the node mempool holds it");
    Check(row["in_mempool"].isBool() && row["in_mempool"].get_bool(), "in_mempool = true");
    Check(row["resendable"].get_bool(), "pending is resendable (stored wire)");
    Check(row["expiry_height"].getInt<int64_t>() == int64_t(expiry), "expiry_height = tip + EXPIRY_DELTA");
    Check(row["kind"].get_str() == "send", "kind = send");
    Check(row["height"].getInt<int64_t>() == 0, "no inclusion height yet");
  }

  std::printf("\n[2] mempool empty -> dropped\n");
  chain.mempool.clear();
  {
    const UniValue row = row_for(hist(), txid);
    Check(row["status"].get_str() == "dropped", "status = dropped when the readable mempool lacks it");
    Check(row["in_mempool"].isBool() && !row["in_mempool"].get_bool(), "in_mempool = false");
    Check(row["resendable"].get_bool(), "dropped is resendable");
  }

  std::printf("\n[2b] node unreadable -> pending without an in_mempool claim\n");
  chain.mempool_unreadable = true;
  {
    const UniValue row = row_for(hist(), txid);
    Check(row["status"].get_str() == "pending",
          "status = pending when the mempool is unreadable (never 'dropped' on no evidence)");
    Check(!row.exists("in_mempool"), "in_mempool absent when the node could not be asked");
    Check(row["resendable"].get_bool(), "Resend still offered");
  }
  chain.mempool_unreadable = false;

  std::printf("\n[3] included -> confirming; [4] depth D -> settled\n");
  const uint64_t h_inc = chain.count;
  {
    WBlock bs;
    bs.height = h_inc;
    {
      WTx t;
      const std::vector<unsigned char> tb = ParseHex(txid);
      std::copy(tb.begin(), tb.end(), t.txid.begin());
      WInput in;
      in.commitment = coin;
      in.owner = R;
      in.leaf_index = 0;
      t.inputs = {in};
      bs.txs = {t};
    }
    WTx twin = b5.txs.front();
    twin.txid[0] = 88;
    twin.outputs[0].slot = 99;
    bs.txs.push_back(twin);
    auto alternative = bs;
    alternative.txs.front().txid[0] ^= 1;
    tracker.process_block(alternative);
    chain.count = h_inc + 1;
    Check(row_for(hist(), txid)["status"].get_str() == "replaced",
          "a different live slot cannot hide the replacement of the original input");
    tracker.disconnect_block(h_inc);
    tracker.process_block(bs);
    chain.count = h_inc + 1;
  }
  {
    const UniValue row = row_for(hist(), txid);
    Check(row["status"].get_str() == "confirming", "status = confirming right after inclusion");
    Check(row["height"].getInt<int64_t>() == int64_t(h_inc), "height = inclusion height");
    Check(row["depth"].getInt<int64_t>() == 0, "depth = 0 at the inclusion tip");
    Check(!row["resendable"].get_bool(), "a confirming tx is not resendable");
  }
  chain.count = h_inc + CONFIRM_DEPTH_D;
  {
    const UniValue row = row_for(hist(), txid);
    Check(row["status"].get_str() == "confirming", "one short of depth D: still confirming");
  }
  chain.count = h_inc + CONFIRM_DEPTH_D + 1;
  {
    const UniValue row = row_for(hist(), txid);
    Check(row["status"].get_str() == "settled", "status = settled at depth D");
    Check(row["depth"].getInt<int64_t>() == int64_t(CONFIRM_DEPTH_D), "depth = D");
    const auto settled = specie::walletd::settled_spend_txids_for_test(ctx, chain.count - 1);
    Check(settled.count(txid) == 1, "settled <=> settled_spend_txids (display == prune predicate)");
  }

  chain.count = expiry + 1;
  Check(replay_status() == "confirmed" && chain.broadcasts == 1, "an included payment stays confirmed past expiry");

  std::printf("\n[5] reorg below inclusion -> dropped again\n");
  tracker.disconnect_block(h_inc);
  chain.count = h_inc;
  chain.mempool.clear();
  {
    const UniValue row = row_for(hist(), txid);
    Check(row["status"].get_str() == "dropped",
          "after disconnect the row is dropped again (never stuck on confirming)");
    Check(row["height"].getInt<int64_t>() == 0, "inclusion height cleared");
    Check(row["resendable"].get_bool(), "resendable again");
  }

  std::printf("\n[6] tip >= expiry -> expired, release at expiry + margin\n");
  chain.count = expiry + 1;
  {
    const UniValue row = row_for(hist(), txid);
    Check(row["status"].get_str() == "expired", "status = expired at tip >= expiry_height");
    Check(row["release_height"].getInt<int64_t>() == int64_t(expiry + EXPIRY_RELEASE_MARGIN_BLOCKS),
          "release_height = expiry + margin");
    Check(!row["resendable"].get_bool(), "an expired tx is not offered for Resend");
  }

  Check(replay_status() == "expired" && chain.broadcasts == 1, "replay by ID does not broadcast at the expiry tip");
  Check(replay_status(true) == "expired" && chain.broadcasts == 1, "replay-all also holds the expired payment");
  const auto broadcasts_before_reorg = chain.broadcasts;
  chain.count = expiry;
  Check(replay_status() == "resent" && chain.broadcasts == broadcasts_before_reorg + 1 &&
            chain.last_wire == original_wire,
        "after a reorg to expiry minus one the identical wire is eligible for the last inclusion block");
  Check(ctx.signer->next_leaf_for(0, 0) == next_leaf && ctx.signer->size() == 1,
        "expiry and replay after a reorg preserve the binding and leaf cursor");

  std::printf("\n[7] legacy row without a binding -> unknown\n");
  {
    std::string legacy(96, 'a');
    ctx.outbound.push_back(specie::walletd::OutboundTx{legacy, 5, "send", "rspc1legacy", 1, "", ""});
    const UniValue row = row_for(hist(), legacy);
    Check(!row.isNull() && row["status"].get_str() == "unknown", "no binding -> status = unknown");
  }

  std::printf("\n[8] inbound: confirming vs settled by depth\n");
  {
    const UniValue h = hist();
    bool saw_in = false, ok = true;
    for (size_t i = 0; i < h.size(); ++i)
      if (h[i]["direction"].get_str() == "in") {
        saw_in = true;
        ok = ok && h[i]["status"].get_str() == "settled" && h[i]["depth"].getInt<int64_t>() > int64_t(CONFIRM_DEPTH_D);
      }
    Check(saw_in && ok, "the funding coin (height 5) reads settled with its depth");
  }

  specie::walletd::wallet_lock(ctx);
  sfs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
