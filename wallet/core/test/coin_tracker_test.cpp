// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks CoinTracker over in-memory regtest fixtures.
// Covers body-scan coin discovery, coinbase maturity (x/128), spend detection, balances, and the
// invoice ledger (getcoin fast path and body scan).

#include <array>
#include <cstdint>
#include <set>
#include <vector>

#include "test_util.h"
#include "mock_chain_client.h"
#include "specie/wallet/abi.h"
#include "specie/wallet/coin_tracker.h"

#include <chrono>
#include <thread>

using namespace specie::wallet;
using specie::wallet::mock::MockChainClient;

static OwnerRoot mkowner(uint8_t b) {
  OwnerRoot o{};
  o[0] = b;
  return o;
}
static Salt mksalt(uint8_t b) {
  Salt s{};
  s[0] = b;
  return s;
}
static Hash mktxid(uint8_t b) {
  Hash h{};
  h[0] = b;
  return h;
}
static Hash commitC(uint64_t a, const OwnerRoot& o, const Salt& s) {
  Hash c{};
  specie_commit(a, o.data(), s.data(), c.data());
  return c;
}

int main() {
  const OwnerRoot A = mkowner(0xA1);
  const OwnerRoot B = mkowner(0xB2);

  {
    struct SwitchingChain : MockChainClient {
      bool switch_at_two = false;
      WBlock get_block(uint64_t height) override {
        if (height == 2 && switch_at_two) {
          switch_at_two = false;
          reorg_to(0);
          WBlock replacement;
          replacement.height = 1;
          replacement.hash = mktxid(0xB1);
          add_block(replacement);
          add_empty_blocks(1);
        }
        return MockChainClient::get_block(height);
      }
    } chain;

    chain.add_empty_blocks(1);
    WTx payment;
    payment.outputs = {{1000000, A, mksalt(1)}};
    WBlock paid;
    paid.height = 1;
    paid.hash = mktxid(0xA1);
    paid.txs = {payment};
    chain.add_block(paid);
    CoinTracker tracker;
    tracker.watch_owner(A);
    tracker.sync(chain);
    chain.add_empty_blocks(1);
    chain.switch_at_two = true;
    bool interrupted = false;
    try {
      tracker.sync(chain);
    } catch (const std::runtime_error& error) {
      interrupted = std::string(error.what()).find("CHAIN_SCAN_CHANGED") != std::string::npos;
    }
    CHECK_MSG(interrupted && tracker.last_scanned() == 1, "an unrelated child cannot advance the scan");
    CHECK_MSG(tracker.sync(chain) == 2 && tracker.scanned_hash_at(1) == mktxid(0xB1) &&
                  tracker.balance(2).confirmed == 0,
              "retry disconnects the orphan and scans the replacement history");
  }

  MockChainClient cli;
  CoinTracker t;
  t.watch_owner(A);

  {
    WTx cb;
    cb.txid = mktxid(0xC0);
    cb.coinbase = true;
    cb.outputs = {{50000000, A, mksalt(0x01)}};
    WBlock b;
    b.height = 0;
    b.hash = mktxid(0x00);
    b.txs = {cb};
    cli.add_block(b);
  }
  cli.add_empty_blocks(5);

  t.sync(cli);
  CHECK(t.coins().size() == 1);
  CHECK(t.balance(5).immature == 50000000);
  CHECK(t.balance(5).confirmed == 0);
  CHECK(t.spendable(5).empty());
  CHECK(t.coins()[0].maturity_progress(5) == 5);

  const Salt salt1 = mksalt(0x11);
  {
    WTx tx;
    tx.txid = mktxid(0x06);
    tx.outputs = {{1000000, A, salt1}, {500000, B, mksalt(0xB0)}};
    WBlock b;
    b.height = 6;
    b.hash = mktxid(0x66);
    b.txs = {tx};
    cli.add_block(b);
  }
  t.sync(cli);
  CHECK(t.coins().size() == 2);
  CHECK(t.balance(6).confirmed == 1000000);
  CHECK(t.balance(6).immature == 50000000);
  {
    CoinStatus st = cli.get_coin(commitC(1000000, A, salt1));
    CHECK(st.live);
    CHECK(st.amount == 1000000);
  }

  Hash inv_c = t.watch_invoice(1000000, A, salt1);
  CHECK(inv_c == commitC(1000000, A, salt1));
  CHECK(t.poll_invoices(cli) == 1);
  CHECK(t.poll_invoices(cli) == 0);

  t.watch_invoice(7, A, mksalt(0x77));
  CHECK(t.poll_invoices(cli) == 0);

  {
    WTx tx;
    tx.txid = mktxid(0x07);
    tx.inputs = {{commitC(1000000, A, salt1)}};
    tx.outputs = {{999998, B, mksalt(0xB1)}};
    WBlock b;
    b.height = 7;
    b.hash = mktxid(0x77);
    b.txs = {tx};
    cli.add_block(b);
  }
  t.sync(cli);
  CHECK(t.balance(7).confirmed == 0);
  CHECK(t.balance(7).immature == 50000000);
  CHECK(cli.get_coin(commitC(1000000, A, salt1)).live == false);

  const Salt salt3 = mksalt(0x33);
  Hash inv3 = t.watch_invoice(2000000, A, salt3);
  {
    WTx tx;
    tx.txid = mktxid(0x08);
    tx.outputs = {{2000000, A, salt3}};
    WBlock b;
    b.height = 8;
    b.hash = mktxid(0x88);
    b.txs = {tx};
    cli.add_block(b);
  }
  t.sync(cli);
  bool inv3_paid = false;
  for (const auto& iv : t.invoices())
    if (iv.commitment == inv3)
      inv3_paid = iv.paid;
  CHECK_MSG(inv3_paid, "invoice detected by body-scan");

  cli.add_empty_blocks(120);
  uint64_t tip = t.sync(cli);
  CHECK(tip == 128);
  CHECK(t.balance(128).immature == 0);
  CHECK(t.balance(128).confirmed == 52000000);
  CHECK(t.spendable(128).size() == 2);
  for (const auto& cn : t.coins())
    if (cn.coinbase)
      CHECK(cn.maturity_progress(128) == 128);

  {
    Coin ord;
    ord.coinbase = false;
    ord.height = 100;
    CHECK(!ord.confirmed(100 + CONFIRM_DEPTH_D - 1, CONFIRM_DEPTH_D));
    CHECK(ord.confirmed(100 + CONFIRM_DEPTH_D, CONFIRM_DEPTH_D));
    Coin cb;
    cb.coinbase = true;
    cb.height = 100;
    CHECK(!cb.confirmed(100 + CONFIRM_DEPTH_D, CONFIRM_DEPTH_D));
    CHECK(!cb.confirmed(100 + COINBASE_MATURITY_BLOCKS - 1, CONFIRM_DEPTH_D));
    CHECK(cb.confirmed(100 + COINBASE_MATURITY_BLOCKS, CONFIRM_DEPTH_D));
  }

  {
    const OwnerRoot X = mkowner(0x77);
    const Salt s0 = mksalt(0x21), s1 = mksalt(0x22);
    const Hash Xcoin = commitC(2000000, X, s0);
    const Hash Xchange = commitC(1500000, X, s1);
    MockChainClient c2;
    CoinTracker tr;
    tr.watch_owner(X);
    {
      WTx tx;
      tx.txid = mktxid(0x10);
      tx.outputs = {{2000000, X, s0}};
      WBlock b;
      b.height = 0;
      b.hash = mktxid(0xA0);
      b.txs = {tx};
      c2.add_block(b);
    }
    {
      WTx tx;
      tx.txid = mktxid(0x11);
      tx.inputs = {{Xcoin}};
      tx.outputs = {{1500000, X, s1}};
      WBlock b;
      b.height = 1;
      b.hash = mktxid(0xB1);
      b.txs = {tx};
      c2.add_block(b);
    }
    tr.sync(c2);
    bool spent_pre = false, change_pre = false;
    for (const auto& c : tr.coins()) {
      if (c.commitment == Xcoin)
        spent_pre = c.spent;
      if (c.commitment == Xchange)
        change_pre = true;
    }
    CHECK_MSG(spent_pre, "pre-reorg: the input coin is marked spent");
    CHECK_MSG(change_pre, "pre-reorg: the change coin is tracked");

    c2.reorg_to(0);
    {
      WBlock b;
      b.height = 1;
      b.hash = mktxid(0xC1);
      c2.add_block(b);
    }
    tr.sync(c2);
    bool live_post = false, change_gone = true;
    for (const auto& c : tr.coins()) {
      if (c.commitment == Xcoin)
        live_post = !c.spent;
      if (c.commitment == Xchange)
        change_gone = false;
    }
    CHECK_MSG(live_post, "reorg: the input coin's stale spent-mark cleared -> live again (was: stuck spent)");
    CHECK_MSG(change_gone, "reorg: the orphaned change coin was DROPPED (was: phantom-spendable, binds a leaf)");
  }

  {
    MockChainClient c3;
    CoinTracker t3;
    std::string reorg_msg;
    t3.set_reorg_logger([&](const std::string& m) { reorg_msg = m; });
    c3.add_empty_blocks(2021);
    CHECK_MSG(t3.sync(c3) == 2020, "deep-reorg setup: synced to tip 2020");
    c3.reorg_to(3);
    t3.sync(c3);
    CHECK_MSG(reorg_msg.find("reorg deeper than REORG_TRACK_DEPTH") != std::string::npos,
              "deep reorg is DETECTED + logged, not silently assumed-ancestor (was: silent)");
    CHECK_MSG(t3.last_scanned() == 3, "deep reorg forces a full rescan that resynced to the new tip (3)");
  }

  {
    MockChainClient c4;
    CoinTracker t4;
    t4.watch_owner(A);
    t4.watch_owner(B);
    const Salt sA1 = mksalt(0x41), sA2 = mksalt(0x42), sA3 = mksalt(0x43), sB1 = mksalt(0x51);
    {
      WTx tx;
      tx.txid = mktxid(0xF0);
      tx.outputs = {{100, A, sA1}, {200, A, sA2}, {300, A, sA3}, {400, B, sB1}};
      WBlock b;
      b.height = 0;
      b.hash = mktxid(0xE0);
      b.txs = {tx};
      c4.add_block(b);
    }
    t4.sync(c4);
    CHECK_MSG(t4.distinct_spend_txids_for(A) == 0, "chain_floor: nothing spent yet -> 0");

    {
      WTx tx;
      tx.txid = mktxid(0xF1);
      tx.inputs = {{commitC(100, A, sA1), A, 3}, {commitC(200, A, sA2), A, 3}};
      tx.outputs = {{250, B, mksalt(0x52)}};
      WBlock b;
      b.height = 1;
      b.hash = mktxid(0xE1);
      b.txs = {tx};
      c4.add_block(b);
    }
    t4.sync(c4);
    CHECK_MSG(t4.distinct_spend_txids_for(A) == 1,
              "chain_floor: 2 A-coins spent by ONE tx = ONE leaf (counts distinct txids, not spent coins)");

    {
      WTx tx;
      tx.txid = mktxid(0xF2);
      tx.inputs = {{commitC(300, A, sA3), A, 42}, {commitC(400, B, sB1), B, 0}};
      tx.outputs = {{650, A, mksalt(0x44)}};
      WBlock b;
      b.height = 2;
      b.hash = mktxid(0xE2);
      b.txs = {tx};
      c4.add_block(b);
    }
    t4.sync(c4);
    CHECK_MSG(t4.distinct_spend_txids_for(A) == 2, "chain_floor: cross-address tx = +1 to A (now 2)");
    CHECK_MSG(t4.distinct_spend_txids_for(B) == 1, "chain_floor: same cross-address tx = +1 to B (once, not twice)");

    CHECK_MSG(t4.observed_leaf_floor(A, {{0, LEAF_CAPACITY}}) == 43, "gaps advance the floor past leaf 42");
    CHECK_MSG(t4.observed_leaf_floor(A, {{0, 42}}) == 4, "a peer leaf at the range end is excluded");
    CHECK_MSG(t4.observed_leaf_floor(B, {{0, LEAF_CAPACITY}}) == 1, "leaf zero belongs to its own address");

    c4.reorg_to(1);
    t4.sync(c4);
    CHECK_MSG(t4.distinct_spend_txids_for(A) == 1, "chain_floor: reorg-out drops A back to 1 (spent_txid cleared)");
    CHECK_MSG(t4.distinct_spend_txids_for(B) == 0, "reorg removes the active-chain spend");
    CHECK_MSG(t4.observed_leaf_floor(A, {{0, LEAF_CAPACITY}}) == 43, "disconnect preserves observed signing leaves");
  }

  {
    CoinTracker r;
    const OwnerRoot mine = mkowner(0x11);
    const OwnerRoot planted = mkowner(0x99);
    r.watch_owner(mine);
    r.watch_owner(planted);
    WTx tx;
    tx.txid = mktxid(0x10);
    tx.outputs.push_back({1000000, mine, mksalt(0x01)});
    tx.outputs.push_back({2000000, planted, mksalt(0x02)});
    WBlock b;
    b.height = 6;
    b.hash = mktxid(0x77);
    b.txs = {tx};
    r.process_block(b);
    CHECK_MSG(r.coins().size() == 2, "both owners' coins tracked before reconciliation");
    const size_t dropped = r.retain_owners(std::set<OwnerRoot>{mine});
    CHECK_MSG(dropped == 1, "retain_owners drops the 1 foreign owner");
    CHECK_MSG(r.coins().size() == 1 && r.coins()[0].owner == mine,
              "the planted owner's coin is evicted; only the wallet's own coin remains");
  }

  {
    CoinTracker m;
    const OwnerRoot mine = mkowner(0x42);
    m.watch_owner(mine);
    const uint64_t poison = static_cast<uint64_t>(A_MAX) + 1;
    WTx tx;
    tx.txid = mktxid(0xD0);
    tx.outputs.push_back({poison, mkowner(0xEE), mksalt(0x0E)});
    tx.outputs.push_back({7000000, mine, mksalt(0x42)});
    WBlock b;
    b.height = 42;
    b.hash = mktxid(0x42);
    b.txs = {tx};
    bool threw = false;
    try {
      m.process_block(b);
    } catch (...) {
      threw = true;
    }
    CHECK_MSG(!threw, "one malformed node output must not throw out of process_block (would wedge sync)");
    CHECK_MSG(m.coins().size() == 1 && m.coins()[0].amount == 7000000,
              "the good coin in the same block is still claimed; the malformed output is skipped");
  }

  {
    Coin bad;
    bad.coinbase = true;
    bad.height = UINT64_MAX - 10;
    CHECK_MSG(!bad.mature(1000), "coin at UINT64_MAX-10 is NOT mature at tip 1000 (height+128 must not wrap)");
    CHECK_MSG(!bad.confirmed(1000, 6),
              "coin at UINT64_MAX-10 is NOT confirmed at tip 1000 (no overflow -> not signable)");

    Coin ok;
    ok.coinbase = true;
    ok.height = 100;
    CHECK_MSG(ok.mature(100 + COINBASE_MATURITY_BLOCKS), "normal coinbase matures at exactly depth 128");
    CHECK_MSG(!ok.mature(100 + COINBASE_MATURITY_BLOCKS - 1), "normal coinbase not mature one block short");
    CHECK_MSG(ok.confirmed(100 + COINBASE_MATURITY_BLOCKS, 6), "normal coinbase confirmed once matured");
  }

  {
    MockChainClient c;
    CoinTracker bt;
    const OwnerRoot O = mkowner(0x77);
    bt.watch_owner(O);
    for (uint8_t h = 0; h < 10; h++) {
      WTx tx;
      tx.txid = mktxid(uint8_t(h + 1));
      tx.outputs = {{1000, O, mksalt(uint8_t(h + 1))}};
      WBlock b;
      b.height = h;
      b.hash = mktxid(uint8_t(0x50 + h));
      b.txs = {tx};
      c.add_block(b);
    }
    CHECK_MSG(bt.sync(c, 3) == 2, "bounded sync: first call reaches height 2 (3 blocks), not the tip");
    CHECK_MSG(bt.coins().size() == 3, "only the first 3 blocks' coins ingested so far");
    CHECK_MSG(bt.sync(c, 3) == 5, "resumes to height 5");
    CHECK_MSG(bt.sync(c, 3) == 8, "resumes to height 8");
    CHECK_MSG(bt.sync(c, 3) == 9, "reaches the tip (9), never over-runs it");
    CHECK_MSG(bt.coins().size() == 10, "all 10 coins ingested after the chunked catch-up");
    CoinTracker ut;
    ut.watch_owner(O);
    CHECK_MSG(ut.sync(c, 0) == 9 && ut.coins().size() == 10, "unbounded (max_blocks=0) reaches the tip in one call");
  }

  {
    struct SlowMock : MockChainClient {
      WBlock get_block(uint64_t h) override {
        std::this_thread::sleep_for(std::chrono::milliseconds(15));
        return MockChainClient::get_block(h);
      }
    };
    SlowMock c;
    CoinTracker dt;
    const OwnerRoot O = mkowner(0x79);
    dt.watch_owner(O);
    for (uint8_t h = 0; h < 40; h++) {
      WTx tx;
      tx.txid = mktxid(uint8_t(h + 1));
      tx.outputs = {{1000, O, mksalt(uint8_t(h + 1))}};
      WBlock b;
      b.height = h;
      b.hash = mktxid(uint8_t(0x90 + h));
      b.txs = {tx};
      c.add_block(b);
    }
    const uint64_t r1 = dt.sync(c, 0, std::chrono::steady_clock::now() + std::chrono::milliseconds(120));
    CHECK_MSG(r1 < 39, "a 120 ms deadline over a ~600 ms scan returns a PARTIAL height (not the tip)");
    CHECK_MSG(dt.coins().size() == r1 + 1, "state is block-consistent at the cut (coins == blocks scanned)");
    CHECK_MSG(dt.sync(c, 0) == 39 && dt.coins().size() == 40,
              "the next (unbounded) call resumes from the cut and reaches the tip");
    CoinTracker pt;
    pt.watch_owner(O);
    CHECK_MSG(pt.sync(c, 0, std::chrono::steady_clock::now() - std::chrono::seconds(1)) == 0 && pt.coins().size() == 1,
              "an already-expired deadline still scans ONE block (progress is guaranteed per call)");
  }

  {
    struct CountingMock : MockChainClient {
      int bodies = 0, hashes = 0;
      WBlock get_block(uint64_t h) override {
        ++bodies;
        return MockChainClient::get_block(h);
      }
      Hash get_block_hash(uint64_t h) override {
        ++hashes;
        return MockChainClient::get_block(h).hash;
      }
    };
    CountingMock c;
    CoinTracker t;
    const OwnerRoot O = mkowner(0x7A);
    t.watch_owner(O);
    for (uint8_t h = 0; h < 5; h++) {
      WTx tx;
      tx.txid = mktxid(uint8_t(h + 1));
      tx.outputs = {{1000, O, mksalt(uint8_t(h + 1))}};
      WBlock b;
      b.height = h;
      b.hash = mktxid(uint8_t(0xA0 + h));
      b.txs = {tx};
      c.add_block(b);
    }
    CHECK_MSG(t.sync(c, 0) == 4, "initial sync reaches the tip");
    c.bodies = 0;
    c.hashes = 0;
    CHECK_MSG(t.sync(c, 0) == 4, "a second sync with no new blocks");
    CHECK_MSG(c.bodies == 0 && c.hashes == 1,
              "... made ONE hash fetch and ZERO body fetches (the reorg check compares a hash)");
  }

  {
    CoinTracker twins;
    twins.watch_owner(A);
    const auto salt = mksalt(17);
    const auto commitment = commitC(1000000, A, salt);
    WTx receipt;
    receipt.outputs = {{1000000, A, salt, 11}, {1000000, A, salt, 27}};
    WBlock credit;
    credit.height = 1;
    credit.txs = {receipt};
    twins.process_block(credit);
    twins.process_block(credit);
    CHECK(twins.live_count(commitment) == 2);
    CHECK(twins.balance(1).confirmed == 2000000);
    WTx spend;
    spend.inputs = {{commitment, A, 0, 27}};
    WBlock debit;
    debit.height = 2;
    debit.txs = {spend};
    twins.process_block(debit);
    twins.process_block(debit);
    CHECK(twins.live_count(commitment) == 1);
    for (const auto& coin : twins.coins())
      CHECK(coin.spent == (coin.slot == 27));
    twins.disconnect_block(2);
    CHECK(twins.live_count(commitment) == 2);
    CHECK(twins.balance(2).confirmed == 2000000);
  }

  TU_DONE();
}
