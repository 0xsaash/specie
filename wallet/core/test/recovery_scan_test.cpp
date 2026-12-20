// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// End-to-end wallet recovery test: an empty KeyManager restored from a seed scans a mock chain.
// The chain pays its addresses on both HD branches (receive and change); recovery must find the coins.
// It exercises the real path: ScanRecoveryView (full block-body scan), KeyManager::recover_against
// (gap-limit scan, maturity, spent-exclusion) and adopt_recovered (found roots become signable).
// It also checks the leaf fence derived from on-chain spends, saturation on hostile leaf indexes,
// that the owner-derivation cache never keys on the raw seed, and thread safety of that cache.
// The mock ABI backend makes chain and recovery derive the same owners; byte conformance to the
// spec owners is covered by wallet_recovery_conformance_test.

#include <array>
#include <atomic>
#include <cstdint>
#include <filesystem>
#include <thread>
#include <vector>

#include "specie/wallet/testutil/tx_sign_rawleaf.h"
#include "test_util.h"
#include "mock_chain_client.h"
#include "specie/wallet/abi.h"
#include "specie/wallet/coin.h"
#include "specie/wallet/key_manager.h"
#include "specie/wallet/recovery_scan.h"

using namespace specie::wallet;
using specie::wallet::mock::MockChainClient;
namespace fs = std::filesystem;

static Bip39Seed mkseed(uint8_t b) {
  Bip39Seed s{};
  for (auto& x : s)
    x = b;
  return s;
}
static Salt mksalt(uint8_t b) {
  Salt s{};
  s[0] = b;
  return s;
}
static Hash mkhash(uint8_t b) {
  Hash h{};
  h[0] = b;
  return h;
}

static OwnerRoot derive_owner(const Bip39Seed& seed, uint32_t a, uint32_t c, uint32_t i) {
  std::array<uint8_t, 48> s{};
  specie_derive_seed(seed.data(), a, c, i, s.data());
  OwnerRoot o{};
  specie_sig_keygen(s.data(), o.data());
  return o;
}
static Hash commitC(uint64_t a, const OwnerRoot& o, const Salt& s) {
  Hash c{};
  specie_commit(a, o.data(), s.data(), c.data());
  return c;
}

int main() {
  const Bip39Seed SEED = mkseed(0x42);

  const OwnerRoot A = derive_owner(SEED, 0, 0, 0);
  const OwnerRoot B = derive_owner(SEED, 0, 0, 1);
  const OwnerRoot E = derive_owner(SEED, 0, 0, 2);
  const OwnerRoot F = derive_owner(SEED, 0, 0, 3);
  const OwnerRoot C = derive_owner(SEED, 0, 1, 0);
  const OwnerRoot D = derive_owner(SEED, 0, 0, 30);

  const Salt sA = mksalt(0xA1), sB = mksalt(0xB2), sE = mksalt(0xE5), sF = mksalt(0xF6), sC = mksalt(0xC3),
             sD = mksalt(0xD4);

  MockChainClient cli;
  auto add_at = [&](uint64_t height, const std::vector<WTx>& txs) {
    WBlock b;
    b.height = height;
    b.hash = mkhash(uint8_t(height));
    b.txs = txs;
    cli.add_block(b);
  };
  auto coinbase = [&](const OwnerRoot& o, uint64_t amt, const Salt& s) {
    WTx t;
    t.coinbase = true;
    t.outputs = {{amt, o, s}};
    return t;
  };
  auto pay = [&](std::vector<WOutput> outs, std::vector<WInput> ins = {}) {
    WTx t;
    t.coinbase = false;
    t.outputs = std::move(outs);
    t.inputs = std::move(ins);
    return t;
  };

  add_at(0, {coinbase(A, 50'000'000, sA)});
  cli.add_empty_blocks(49);
  add_at(50, {pay({{10'000'000, B, sB}, {3'000'000, C, sC}})});
  cli.add_empty_blocks(9);
  add_at(60, {pay({{5'000'000, F, sF}})});
  cli.add_empty_blocks(9);
  add_at(70, {pay({}, {WInput{commitC(5'000'000, F, sF)}})});
  cli.add_empty_blocks(9);
  add_at(80, {pay({{99'000'000, D, sD}})});
  cli.add_empty_blocks(209);
  add_at(290, {coinbase(E, 50'000'000, sE)});
  cli.add_empty_blocks(10);
  CHECK(cli.get_block_count() == 301);

  fs::path dir = fs::temp_directory_path() / "uw_recscan_test";
  fs::remove_all(dir);
  fs::create_directories(dir);
  KeyManager km = KeyManager::open(dir.string(), SEED, 0);

  ScanRecoveryView view(cli);
  CHECK(view.tip_height() == 300);
  RecoveryResult r = km.recover_against(view, 128, 20);

  CHECK_MSG(!specie::wallet::owner_cache_retains_seed(SEED),
            "owner_cache does NOT retain the raw master seed (keyed by sha256 digest, not the seed)");

  CHECK(r.balance == 63'000'000);
  CHECK(r.immature == 50'000'000);
  CHECK(r.spendable.size() == 3);

  auto has = [&](const OwnerRoot& o, uint64_t amt) {
    for (const auto& c : r.spendable)
      if (c.owner == o && c.amount == amt)
        return true;
    return false;
  };
  CHECK(has(A, 50'000'000));
  CHECK(has(B, 10'000'000));
  CHECK(has(C, 3'000'000));
  CHECK(!has(F, 5'000'000));
  CHECK(!has(D, 99'000'000));
  auto hi = [&](uint32_t a, uint32_t c) -> long {
    auto it = r.highest_index.find({a, c});
    return it == r.highest_index.end() ? -1 : long(it->second);
  };
  CHECK(hi(0, 0) == 3);
  CHECK(hi(0, 1) == 0);

  km.adopt_recovered(r);
  auto roots = km.all_roots();
  auto known = [&](const OwnerRoot& o) {
    for (const auto& x : roots)
      if (x == o)
        return true;
    return false;
  };
  CHECK(known(A) && known(B) && known(C));
  const auto reopened = KeyManager::open(dir.string(), SEED, 0);
  CHECK_MSG(known(E) && reopened.locate_owner(E).has_value(),
            "an immature address retains its derivation path on restart");
  CHECK_MSG(known(F) && reopened.locate_owner(F).has_value(),
            "a spent-only address retains its derivation path on restart");
  Msg msg{};
  msg[0] = 9;
  CHECK(!unsafe_sign_leaf0(km, A, msg).empty());
  CHECK(!unsafe_sign_leaf0(km, C, msg).empty());

  fs::remove_all(dir);
  {
    const OwnerRoot root0 = derive_owner(SEED, 0, 0, 0);
    MockChainClient c2;
    auto add2 = [&](uint64_t h, const std::vector<WTx>& txs) {
      WBlock b;
      b.height = h;
      b.hash = mkhash(uint8_t(h));
      b.txs = txs;
      c2.add_block(b);
    };
    add2(0, {coinbase(root0, 50'000'000, sA)});
    WInput spend;
    spend.commitment = mkhash(0xEE);
    spend.owner = root0;
    spend.leaf_index = 42;
    add2(1, {pay({{1, B, sB}}, {spend})});
    c2.add_empty_blocks(400);

    ScanRecoveryView v(c2);
    auto hl = v.highest_leaf_used(root0);
    CHECK_MSG(hl.has_value() && *hl == 42, "highest_leaf_used reads the on-chain leaf_index (was: always nullopt)");
    CHECK_MSG(!v.highest_leaf_used(B).has_value(), "an owner that never spent has no fence");

    const RecoveryResult rr = recover(SEED, {0}, v);
    auto it = rr.leaf_fence.find({0, 0, 0});
    CHECK_MSG(
        it != rr.leaf_fence.end() && it->second == 43,
        "recover() populates leaf_fence = highest on-chain leaf + 1 (the cursor floor a restore MUST NOT start below)");
  }

  {
    MockChainClient chain;
    WInput low{mkhash(10), A, uint32_t(DISASTER_LEAF_BEGIN - 1)};
    WInput first{mkhash(11), A, uint32_t(DISASTER_LEAF_BEGIN)};
    WInput last{mkhash(12), A, uint32_t(LEAF_CAPACITY - 1)};
    WInput change{mkhash(13), C, uint32_t(DISASTER_LEAF_BEGIN)};
    WInput foreign{mkhash(14), mkhash(99), uint32_t(DISASTER_LEAF_BEGIN + 1)};
    WBlock block;
    block.txs = {pay({}, {low, last, foreign})};
    chain.add_block(block);
    chain.set_mempool({pay({}, {first, last, change})});
    const auto result = recover(SEED, {0}, ScanRecoveryView(chain), 128, 1);
    const auto& leaves = result.observed_recovery_leaves;
    const auto& a = leaves.at({0, 0, 0});
    const auto& c = leaves.at({0, 1, 0});
    CHECK_MSG(leaves.size() == 2 && a.count() == 2 && a.test(0) && a.test(a.size() - 1),
              "scan unions distinct observed recovery leaves from block and mempool for the same address");
    CHECK_MSG(c.count() == 1 && c.test(0) && result.spendable.empty(),
              "spent-only addresses carry independent recovery evidence");
  }

  {
    MockChainClient chain;
    WBlock block;
    block.txs = {pay({}, {WInput{mkhash(21), A, uint32_t(LEAF_CAPACITY)}})};
    chain.add_block(block);
    chain.set_mempool({pay({}, {WInput{mkhash(22), C, UINT32_MAX}})});
    const ScanRecoveryView view(chain);
    const auto result = recover(SEED, {0}, view, 128, 1);
    CHECK_MSG(view.spent_without_leaf_index(A) && view.spent_without_leaf_index(C) && !view.highest_leaf_used(A) &&
                  !view.highest_leaf_used(C) && result.unfenced_spent.size() == 2 &&
                  result.observed_recovery_leaves.empty(),
              "invalid confirmed and pending leaf indices leave both owned addresses unfenced");
  }

  {
    struct MaxLeafView : RecoveryChainView {
      std::vector<Out> received_by(const OwnerRoot&) const override { return {}; }
      bool ever_signed(const OwnerRoot&) const override { return false; }
      uint64_t tip_height() const override { return 100; }
      std::optional<uint64_t> highest_leaf_used(const OwnerRoot&) const override { return UINT64_MAX; }
    } mv;
    const RecoveryResult rr = recover(SEED, {0}, mv);
    auto it = rr.leaf_fence.find({0, 0, 0});
    CHECK_MSG(
        it != rr.leaf_fence.end() && it->second == UINT64_MAX,
        "restore fence SATURATES to UINT64_MAX on a hostile leaf_index (was: *hi+1 wrapped to 0 -> fence silently dropped)");
  }

  // --- THREAD SAFETY: the process-lifetime owner_cache is shared across recover() calls. Concurrent
  {
    struct MiniView : RecoveryChainView {
      std::vector<Out> received_by(const OwnerRoot&) const override { return {}; }
      bool ever_signed(const OwnerRoot&) const override { return false; }
      uint64_t tip_height() const override { return 10; }
    } mv;
    constexpr int NT = 8;
    std::atomic<int> done{0};
    std::vector<std::thread> ths;
    for (int t = 0; t < NT; t++)
      ths.emplace_back([t, &mv, &done] {
        for (int r = 0; r < 400; r++) {
          Bip39Seed s{};
          s[0] = uint8_t(t);
          s[1] = uint8_t(r);
          s[2] = uint8_t(r >> 8);
          (void)recover(s, {0}, mv, 128, 2);
        }
        done.fetch_add(1);
      });
    for (auto& th : ths)
      th.join();
    CHECK_MSG(done.load() == NT, "concurrent recover() over the shared owner_cache completes (no data race / crash)");
  }

  {
    MockChainClient c3;
    auto add3 = [&](uint64_t h, const std::vector<WTx>& txs) {
      WBlock b;
      b.height = h;
      b.hash = mkhash(uint8_t(h));
      b.txs = txs;
      c3.add_block(b);
    };
    const OwnerRoot r0 = derive_owner(SEED, 0, 0, 0);
    const OwnerRoot r1 = derive_owner(SEED, 0, 0, 1);
    add3(0, {pay({{7'000'000, r0, sA}, {4'000'000, r1, sB}})});
    c3.add_empty_blocks(200);

    ScanRecoveryView v(c3);
    const RecoveryResult rr = recover(SEED, {0}, v, 128, 1);
    auto found = [&](const OwnerRoot& o, uint64_t amt) {
      for (const auto& c : rr.spendable)
        if (c.owner == o && c.amount == amt)
          return true;
      return false;
    };
    CHECK_MSG(found(r0, 7'000'000), "recovery (gap=1) rediscovers the RETIRED address (index 0) coin");
    CHECK_MSG(found(r1, 4'000'000), "recovery (gap=1) rediscovers the ACTIVE address (index 1) coin");
    CHECK_MSG(rr.spendable.size() == 2, "both dense-prefix addresses found; nothing spurious beyond");
  }

  {
    const OwnerRoot r0 = derive_owner(SEED, 0, 0, 0);
    const OwnerRoot r1 = derive_owner(SEED, 0, 0, 1);
    MockChainClient c4;
    auto add4 = [&](uint64_t h, const std::vector<WTx>& txs) {
      WBlock b;
      b.height = h;
      b.hash = mkhash(uint8_t(h));
      b.txs = txs;
      c4.add_block(b);
    };
    add4(0, {pay({{6'000'000, r0, sA}, {2'000'000, r1, sB}})});
    WInput s0;
    s0.commitment = mkhash(0x50);
    s0.owner = r0;
    s0.leaf_index = 500;
    WInput s1;
    s1.commitment = mkhash(0x51);
    s1.owner = r1;
    s1.leaf_index = 5;
    add4(1, {pay({{1, B, sB}}, {s0}), pay({{1, B, sB}}, {s1})});
    c4.add_empty_blocks(200);

    const fs::path fd = fs::temp_directory_path() / "specie_peraddr_fence_test";
    fs::remove_all(fd);
    fs::create_directories(fd);
    KeyManager km = KeyManager::open(fd.string(), SEED, 0);
    ScanRecoveryView view(c4);
    const RecoveryResult r = km.recover_against(view, 128, 1);
    auto f0 = r.leaf_fence.find({0, 0, 0});
    auto f1 = r.leaf_fence.find({0, 0, 1});
    CHECK_MSG(f0 != r.leaf_fence.end() && f0->second == 501, "retired address (index 0) fence = 501");
    CHECK_MSG(f1 != r.leaf_fence.end() && f1->second == 6, "active address (index 1) fence = 6 (its OWN mark)");
    km.adopt_recovered(r);
    CHECK_MSG(km.tree_for(0, 0).cursor() == 501, "retired tree (0,0) cursor fenced to its high mark (501)");
    CHECK_MSG(km.tree_for(0, 1).cursor() == 6, "active tree (0,1) cursor fenced to ITS OWN mark (6), independently");
    fs::remove_all(fd);
  }

  {
    const OwnerRoot G = derive_owner(SEED, 0, 0, 0);
    MockChainClient c5;
    auto add5 = [&](uint64_t h, const std::vector<WTx>& txs) {
      WBlock b;
      b.height = h;
      b.hash = mkhash(uint8_t(h));
      b.txs = txs;
      c5.add_block(b);
    };
    add5(0, {pay({{8'000'000, G, sA}})});
    c5.add_empty_blocks(200);
    WInput mspend;
    mspend.commitment = commitC(8'000'000, G, sA);
    mspend.owner = G;
    c5.set_mempool({pay({{1, B, sB}}, {mspend})});

    ScanRecoveryView v(c5);
    CHECK_MSG(v.has_pending_spend(G), "mempool spend of an on-chain-unspent coin marks the owner pending");
    CHECK_MSG(!v.has_pending_spend(B), "an owner with no mempool spend is NOT pending (discriminator)");
    const RecoveryResult rr = recover(SEED, {0}, v, 128, 1);
    auto isq = [&](const OwnerRoot& o) {
      for (const auto& c : rr.quarantined)
        if (c.owner == o)
          return true;
      return false;
    };
    CHECK_MSG(isq(G),
              "recover() QUARANTINES a coin with a pending (mempool) spend — the branch an empty mock never hit");
    CHECK_MSG(rr.quarantined.size() == 1, "exactly the pending coin is quarantined, nothing spurious");
    bool spendable = false;
    for (const auto& c : rr.spendable)
      if (c.owner == G)
        spendable = true;
    CHECK_MSG(spendable, "the quarantined coin is still discovered as spendable (the flag governs sign-time refusal)");
  }

  {
    struct ThrowMempoolClient : MockChainClient {
      std::vector<WTx> get_mempool() override { throw std::runtime_error("mempool unavailable"); }
    };
    const OwnerRoot G = derive_owner(SEED, 0, 0, 0);
    ThrowMempoolClient c6;
    WBlock b;
    b.height = 0;
    b.hash = mkhash(0);
    b.txs = {pay({{5'000'000, G, sA}})};
    c6.add_block(b);
    c6.add_empty_blocks(200);
    bool refused = false;
    try {
      ScanRecoveryView view(c6);
    } catch (const std::runtime_error&) {
      refused = true;
    }
    CHECK_MSG(refused, "an unreadable mempool cannot produce a completed recovery scan");
  }

  {
    const OwnerRoot root0 = derive_owner(SEED, 0, 0, 0);
    MockChainClient c;
    auto add = [&](uint64_t h, const std::vector<WTx>& txs) {
      WBlock b;
      b.height = h;
      b.hash = mkhash(uint8_t(h));
      b.txs = txs;
      c.add_block(b);
    };
    add(0, {coinbase(root0, 50'000'000, sA)});
    WInput spend;
    spend.commitment = commitC(50'000'000, root0, sA);
    spend.owner = root0;
    add(1, {pay({{1, B, sB}}, {spend})});
    c.add_empty_blocks(200);

    ScanRecoveryView v(c);
    CHECK_MSG(v.spent_without_leaf_index(root0), "the view flags an owner that spent WITHOUT a leaf_index");
    CHECK_MSG(!v.highest_leaf_used(root0).has_value(), "no fence is computable (highest_leaf_used == nullopt)");
    const RecoveryResult rr = recover(SEED, {0}, v);
    bool flagged = false;
    for (const auto& fk : rr.unfenced_spent)
      if (fk.account == 0 && fk.change == 0 && fk.index == 0)
        flagged = true;
    CHECK_MSG(flagged, "recover() records the OWNED unfenceable address in unfenced_spent (rescan must refuse)");
    CHECK_MSG(rr.unfenced_spent.size() == 1, "exactly the affected address is flagged");

    MockChainClient c2;
    auto add2 = [&](uint64_t h, const std::vector<WTx>& txs) {
      WBlock b;
      b.height = h;
      b.hash = mkhash(uint8_t(h));
      b.txs = txs;
      c2.add_block(b);
    };
    add2(0, {coinbase(root0, 50'000'000, sA)});
    WInput ok;
    ok.commitment = commitC(50'000'000, root0, sA);
    ok.owner = root0;
    ok.leaf_index = 7;
    add2(1, {pay({{1, B, sB}}, {ok})});
    c2.add_empty_blocks(200);
    ScanRecoveryView v2(c2);
    const RecoveryResult rr2 = recover(SEED, {0}, v2);
    CHECK_MSG(rr2.unfenced_spent.empty(), "control: a spend WITH leaf_index flags nothing");
    auto it = rr2.leaf_fence.find({0, 0, 0});
    CHECK_MSG(it != rr2.leaf_fence.end() && it->second == 8, "control: the fence is set normally (7 + 1 = 8)");
  }

  TU_DONE();
}
