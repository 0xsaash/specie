// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the Indexer's spend, fee and reorg handling, driven by MockChainClient (no node).
// A send marks its input spent, its fee is inputs minus outputs, and the recipient gains a coin.
// A reorg rolls the spend back and un-spends the input. Also checks input provenance, the
// query routes and the store snapshot round trip.
// Live acceptance against a real node is covered by wallet/scripts/indexer_verify.sh.

#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <string>

#include "mock_chain_client.h"
#include "test_util.h"
#include "specie/wallet/abi.h"
#include "specie/wallet/address.h"

#include "index_store.hpp"
#include "indexer.hpp"
#include "routes.hpp"

using namespace specie::wallet;
using specie::indexer::Indexer;
using specie::indexer::MemIndexStore;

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
  h[31] = b;
  return h;
}
static Hash mkblockhash(uint8_t b) {
  Hash h{};
  h[0] = 0xbb;
  h[1] = b;
  return h;
}
static Hash commit(uint64_t a, const OwnerRoot& o, const Salt& s) {
  Hash c{};
  specie_commit(a, o.data(), s.data(), c.data());
  return c;
}

int main() {
  const OwnerRoot A = mkowner(0xA1), B = mkowner(0xB2);
  const std::string addrA = encode_address(Network::Regtest, A);
  const std::string addrB = encode_address(Network::Regtest, B);

  const Salt sCb0 = mksalt(1), sCb1 = mksalt(2), sB = mksalt(3), sChg = mksalt(4);
  const Hash cb0Commit = commit(50'000'000, A, sCb0);

  WTx cb0;
  cb0.txid = mktxid(10);
  cb0.coinbase = true;
  cb0.outputs.push_back(WOutput{50'000'000, A, sCb0});
  WBlock b0;
  b0.height = 0;
  b0.hash = mkblockhash(0);
  b0.txs = {cb0};
  b0.time = 1781000000;
  b0.mediantime = 1781000007;

  WTx cb1;
  cb1.txid = mktxid(11);
  cb1.coinbase = true;
  cb1.outputs.push_back(WOutput{50'000'000, A, sCb1});
  WTx send;
  send.txid = mktxid(12);
  send.coinbase = false;
  send.inputs.push_back(WInput{cb0Commit, {}, {}});
  send.outputs.push_back(WOutput{30'000'000, B, sB});
  send.outputs.push_back(WOutput{19'000'000, A, sChg});
  WBlock b1;
  b1.height = 1;
  b1.hash = mkblockhash(1);
  b1.txs = {cb1, send};
  b1.time = 1781000600;
  b1.mediantime = 1781000601;

  mock::MockChainClient chain;
  chain.add_block(b0);
  chain.add_block(b1);
  MemIndexStore store;
  Indexer ix(chain, store, Network::Regtest);
  ix.sync_once();

  auto st = store.stats();
  CHECK_MSG(st.tip == 1, "tip == 1");
  CHECK_MSG(st.coins == 4, "4 coins indexed (2 coinbase + payment + change)");
  CHECK_MSG(st.utxos == 3, "3 utxos (A's block0 coinbase is now spent)");
  CHECK_MSG(st.unspent_supply == 99'000'000, "unspent supply = 50e6 + 30e6 + 19e6 (fee not in any output)");

  auto a = store.address(addrA);
  CHECK_MSG(a && a->balance == 69'000'000, "A balance = cb1(50e6) + change(19e6); cb0 spent");
  auto bsum = store.address(addrB);
  CHECK_MSG(bsum && bsum->balance == 30'000'000, "B balance = 30e6 (received the payment)");

  auto sendRow = store.tx(mktxid(12));
  CHECK_MSG(sendRow && sendRow->fee == 1'000'000, "send fee = inputs(50e6) - outputs(49e6) = 1e6");
  CHECK_MSG(sendRow && !sendRow->coinbase && sendRow->nin == 1 && sendRow->nout == 2, "send shape 1-in/2-out");

  auto prov = store.inputs_for_tx(mktxid(12));
  CHECK_MSG(prov.size() == 1, "provenance: send has 1 input");
  CHECK_MSG(prov.size() == 1 && prov[0].amount == 50'000'000 && prov[0].owner == A,
            "provenance: input echoes amount(50e6)+owner(A)");
  CHECK_MSG(prov.size() == 1 && prov[0].created_height == 0 && prov[0].coinbase,
            "provenance: created at h0, coinbase-origin");
  CHECK_MSG(prov.size() == 1 && prov[0].created_time == 1781000007,
            "provenance: created_time = block0 mediantime (preferred)");
  {
    const std::string pj =
        specie::indexer::route(store, "/tx/" + specie::indexer::tohex(mktxid(12)) + "/input-provenance");
    CHECK_MSG(pj.find("\"created_height\":0") != std::string::npos &&
                  pj.find("\"created_time\":1781000007") != std::string::npos &&
                  pj.find("\"coinbase\":true") != std::string::npos &&
                  pj.find("\"amount\":50000000") != std::string::npos,
              "/tx/<send>/input-provenance route shape");
  }

  mock::MockChainClient fork;
  fork.add_block(b0);
  WBlock b1prime;
  b1prime.height = 1;
  b1prime.hash = mkblockhash(0x99);
  b1prime.txs = {cb1};
  fork.add_block(b1prime);
  Indexer ix2(fork, store, Network::Regtest);
  ix2.sync_once();

  auto st2 = store.stats();
  CHECK_MSG(st2.tip == 1, "tip still 1 after reorg");
  CHECK_MSG(store.hash_at(1) && *store.hash_at(1) == mkblockhash(0x99), "block1 is now the fork's block");
  CHECK_MSG(!store.tx(mktxid(12)), "the send tx was rolled back (gone)");
  CHECK_MSG(!store.address(addrB), "B's coin was rolled back (B no longer seen)");
  auto a2 = store.address(addrA);
  CHECK_MSG(a2 && a2->balance == 100'000'000, "A's block0 coinbase is un-spent again: 50e6 + 50e6");

  using specie::indexer::route;
  CHECK_MSG(route(store, "/stats").find("\"unspent_supply\":100000000") != std::string::npos, "/stats supply");
  CHECK_MSG(route(store, "/tip").find("\"height\":1") != std::string::npos, "/tip height");
  CHECK_MSG(route(store, "/block/1").find("\"tx_count\":1") != std::string::npos, "/block/1 (fork coinbase-only)");
  CHECK_MSG(route(store, "/block/999").empty(), "/block/999 -> 404 (empty)");
  CHECK_MSG(route(store, "/tx/" + specie::indexer::tohex(mktxid(11))).find("\"coinbase\":true") != std::string::npos,
            "/tx/{cb1}");
  CHECK_MSG(route(store, "/tx/" + specie::indexer::tohex(mktxid(12))).empty(), "/tx/{rolled-back send} -> 404");
  CHECK_MSG(route(store, "/address/" + addrA).find("\"balance\":100000000") != std::string::npos, "/address/{A}");
  CHECK_MSG(route(store, "/nope").empty(), "unknown path -> 404 (empty)");

  const std::string snap = (std::filesystem::temp_directory_path() / "specie_indexer_test.dat").string();
  store.save(snap);
  MemIndexStore loaded;
  CHECK_MSG(loaded.load(snap), "snapshot load succeeds");
  CHECK_MSG(loaded.indexed_height() == store.indexed_height(), "reloaded tip matches");
  {
    auto s1 = store.stats(), s2 = loaded.stats();
    CHECK_MSG(s1.blocks == s2.blocks && s1.txs == s2.txs && s1.coins == s2.coins &&
                  s1.unspent_supply == s2.unspent_supply,
              "reloaded stats match");
    auto la = loaded.address(addrA);
    CHECK_MSG(la && la->balance == 100'000'000, "reloaded A balance matches");
    CHECK_MSG(loaded.block(1) && store.block(1) && loaded.block(1)->hash == store.block(1)->hash &&
                  loaded.tx(mktxid(11)).has_value(),
              "reloaded block1 hash + cb1 tx present");
  }
  {
    const auto write = [](const std::string& p, const std::vector<uint8_t>& b) {
      std::ofstream f(p, std::ios::binary | std::ios::trunc);
      f.write(reinterpret_cast<const char*>(b.data()), std::streamsize(b.size()));
    };
    const std::string bad = (std::filesystem::temp_directory_path() / "specie_indexer_bad.dat").string();

    const int64_t tip_before = loaded.indexed_height();
    const auto bal_before = loaded.address(addrA);

    write(bad, {'S', 'P', 'I', 'X'});
    CHECK_MSG(!loaded.load(bad), "truncated snapshot -> load fails (fail closed)");

    std::vector<uint8_t> huge = {'S', 'P', 'I', 'X', 2, 0, 0, 0};
    for (int i = 0; i < 8; ++i)
      huge.push_back(0xff);
    write(bad, huge);
    CHECK_MSG(!loaded.load(bad), "absurd block count -> load fails (bounded, no OOM)");

    write(bad, {'X', 'X', 'X', 'X', 1, 0, 0, 0});
    CHECK_MSG(!loaded.load(bad), "wrong magic -> load fails");

    CHECK_MSG(loaded.indexed_height() == tip_before, "a failed load leaves the tip untouched");
    auto bal_after = loaded.address(addrA);
    CHECK_MSG(bal_after && bal_before && bal_after->balance == bal_before->balance,
              "a failed load leaves the live index un-poisoned (A balance intact)");

    std::vector<uint8_t> good;
    {
      std::ifstream in(snap, std::ios::binary);
      good.assign(std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>());
    }
    CHECK_MSG(good.size() > 32 + 8, "the good snapshot carries a body + a 32-byte digest");
    {
      MemIndexStore ok;
      CHECK_MSG(ok.load(snap), "sanity: the intact snapshot still loads");
    }

    auto flippedBody = good;
    flippedBody[16] ^= 0x01;
    write(bad, flippedBody);
    CHECK_MSG(!loaded.load(bad), "a flipped BODY byte -> integrity digest rejects the snapshot");

    auto flippedDigest = good;
    flippedDigest.back() ^= 0x80;
    write(bad, flippedDigest);
    CHECK_MSG(!loaded.load(bad), "a flipped DIGEST byte -> rejected");

    auto truncd = good;
    truncd.pop_back();
    write(bad, truncd);
    CHECK_MSG(!loaded.load(bad), "a truncated digest -> rejected");

    CHECK_MSG(loaded.indexed_height() == tip_before, "integrity failures leave the tip untouched");
    std::filesystem::remove(bad);
  }

  std::error_code ec;
  std::filesystem::remove(snap, ec);

  auto cbBlock = [&](uint64_t h, const OwnerRoot& o, uint8_t hb, uint8_t tb) {
    WTx cb;
    cb.txid = mktxid(tb);
    cb.coinbase = true;
    cb.outputs.push_back(WOutput{50'000'000, o, mksalt(tb)});
    WBlock b;
    b.height = h;
    b.hash = mkblockhash(hb);
    b.txs = {cb};
    return b;
  };
  const WBlock g0 = cbBlock(0, A, 0x10, 20);
  mock::MockChainClient chainA;
  chainA.add_block(g0);
  chainA.add_block(cbBlock(1, A, 0x11, 21));
  chainA.add_block(cbBlock(2, A, 0x12, 22));
  chainA.add_block(cbBlock(3, A, 0x13, 23));
  MemIndexStore store4;
  Indexer(chainA, store4, Network::Regtest).sync_once();
  CHECK_MSG(store4.indexed_height() == 3 && store4.stats().coins == 4, "chain A indexed (4 coinbase to A)");

  mock::MockChainClient fork4;
  fork4.add_block(g0);
  fork4.add_block(cbBlock(1, B, 0x21, 31));
  fork4.add_block(cbBlock(2, B, 0x22, 32));
  fork4.add_block(cbBlock(3, B, 0x23, 33));
  Indexer(fork4, store4, Network::Regtest).sync_once();
  CHECK_MSG(store4.indexed_height() == 3, "tip still 3 after deep reorg");
  CHECK_MSG(store4.block(1) && store4.block(1)->hash == mkblockhash(0x21), "height1 walked back to the fork");
  CHECK_MSG(store4.block(3) && store4.block(3)->hash == mkblockhash(0x23), "height3 is the fork's");
  {
    auto fa = store4.address(addrA);
    CHECK_MSG(fa && fa->balance == 50'000'000, "A keeps only the shared block0 coinbase (1,2,3 rolled back)");
    auto fb = store4.address(addrB);
    CHECK_MSG(fb && fb->balance == 150'000'000 && fb->coin_count == 3, "B has the 3 re-indexed fork coinbases");
  }

  {
    mock::MockChainClient mc;
    mc.add_block(b0);
    MemIndexStore ms;
    Indexer(mc, ms, Network::Regtest).sync_once();
    CHECK_MSG(ms.balance_for_owner(A) == 50'000'000 && ms.unconfirmed_for_owner(A) == 0,
              "pre-mempool: A confirmed 50e6, unconfirmed 0");

    WTx pend;
    pend.txid = mktxid(0x7E);
    pend.coinbase = false;
    pend.inputs.push_back(WInput{cb0Commit, {}, {}});
    pend.outputs.push_back(WOutput{30'000'000, B, mksalt(0x50)});
    pend.outputs.push_back(WOutput{19'000'000, A, mksalt(0x51)});
    ms.set_mempool({pend});

    CHECK_MSG(ms.balance_for_owner(A) == 50'000'000, "A confirmed still 50e6 (mempool spend not mined)");
    CHECK_MSG(ms.balance_for_owner(B) == 0, "B confirmed still 0 (pending receive not mined)");
    CHECK_MSG(ms.unconfirmed_for_owner(B) == 30'000'000, "B unconfirmed +30e6 (pending receive)");
    CHECK_MSG(ms.unconfirmed_for_owner(A) == -31'000'000, "A unconfirmed = +19e6 change - 50e6 spent");

    auto hb = ms.history_for_owner(B);
    CHECK_MSG(hb.size() == 1 && hb[0].first == mktxid(0x7E) && hb[0].second == 0, "B history: 1 pending tx @ height 0");
    auto ha = ms.history_for_owner(A);
    CHECK_MSG(!ha.empty() && ha.back().first == mktxid(0x7E) && ha.back().second == 0,
              "A history ends with the pending tx @ height 0");

    auto mo = ms.mempool_owners();
    CHECK_MSG(std::find(mo.begin(), mo.end(), A) != mo.end() && std::find(mo.begin(), mo.end(), B) != mo.end(),
              "mempool_owners = {A (resolved input), B (output)}");

    auto ub = ms.unspent_for_owner(B);
    CHECK_MSG(ub.size() == 1 && ub[0].tx_hash == mktxid(0x7E) && ub[0].height == 0 && ub[0].value == 30'000'000,
              "B listunspent: 1 pending utxo (30e6 @ height 0)");
    auto ua = ms.unspent_for_owner(A);
    uint64_t ua_sum = 0;
    for (const auto& e : ua)
      ua_sum += e.value;
    CHECK_MSG(ua.size() == 2 && ua_sum == 69'000'000, "A listunspent: cb0(50e6) + pending change(19e6)");

    auto mt = ms.mempool_txids();
    CHECK_MSG(mt.size() == 1 && mt[0] == mktxid(0x7E), "mempool_txids = [pending]");
    CHECK_MSG(route(ms, "/mempool").find("\"count\":1") != std::string::npos &&
                  route(ms, "/mempool").find(specie::indexer::tohex(mktxid(0x7E))) != std::string::npos,
              "/mempool route: count 1 + the pending txid");

    const uint64_t v1 = ms.mempool_version();
    ms.set_mempool({});
    CHECK_MSG(ms.mempool_version() != v1 && ms.unconfirmed_for_owner(B) == 0 && ms.history_for_owner(B).empty(),
              "cleared mempool: version bumped, B unconfirmed back to 0, no pending history");
  }

  {
    using specie::indexer::jstr;
    CHECK_MSG(jstr("abc") == "\"abc\"", "jstr: plain string round-trips");
    CHECK_MSG(jstr("a\"b") == "\"a\\\"b\"", "jstr: double-quote escaped");
    CHECK_MSG(jstr("a\\b") == "\"a\\\\b\"", "jstr: backslash escaped");
    CHECK_MSG(jstr(std::string("a\nb")) == "\"a\\nb\"", "jstr: newline escaped");
    CHECK_MSG(jstr(std::string(1, '\x01')) == "\"\\u0001\"", "jstr: control byte -> \\u00xx");
    const std::string body = specie::indexer::route(store, std::string("/address/ab\"cd"));
    CHECK_MSG(body.find("\"address\":\"ab\\\"cd\"") != std::string::npos,
              "/address echoes the raw segment JSON-ESCAPED (was: a raw quote broke/injected the JSON)");
  }

  // Mid-pass reorg must not splice old-branch blocks beneath new-branch blocks.
  {
    struct MidPassReorgChain : ChainClient {
      mock::MockChainClient* a;
      mock::MockChainClient* b;
      bool armed = false;
      bool switched = false;
      mock::MockChainClient& cur() { return switched ? *b : *a; }
      uint64_t get_block_count() override { return cur().get_block_count(); }
      Hash get_best_block_hash() override { return cur().get_best_block_hash(); }
      uint64_t get_base_fee() override { return 0; }
      bool node_network_synced() override { return true; }
      uint64_t node_prune_height() override { return 0; }
      Hash get_block_hash(uint64_t h) override {
        const Hash r = cur().get_block_hash(h);
        // Flip to branch B right after handle_reorg confirms the old tip at height 3.
        if (armed && !switched && h == 3)
          switched = true;
        return r;
      }
      WBlock get_block(uint64_t h) override { return cur().get_block(h); }
      CoinStatus get_coin(const Hash& c) override { return cur().get_coin(c); }
    };

    const WBlock r0 = cbBlock(0, A, 0x40, 40);
    const WBlock r1 = cbBlock(1, A, 0x41, 41);
    mock::MockChainClient brA;
    brA.add_block(r0);
    brA.add_block(r1);
    brA.add_block(cbBlock(2, A, 0x42, 42));
    brA.add_block(cbBlock(3, A, 0x43, 43));
    brA.add_block(cbBlock(4, A, 0x44, 44));

    mock::MockChainClient brB;
    brB.add_block(r0);
    brB.add_block(r1);
    brB.add_block(cbBlock(2, B, 0x52, 52));
    brB.add_block(cbBlock(3, B, 0x53, 53));
    brB.add_block(cbBlock(4, B, 0x54, 54));
    brB.add_block(cbBlock(5, B, 0x55, 55));

    // Seed store with A0..A3 first, then let the next pass see count=5 on A and switch to B
    // right after handle_reorg verifies height 3.
    mock::MockChainClient brA3;
    brA3.add_block(r0);
    brA3.add_block(r1);
    brA3.add_block(cbBlock(2, A, 0x42, 42));
    brA3.add_block(cbBlock(3, A, 0x43, 43));

    MemIndexStore sp;
    Indexer(brA3, sp, Network::Regtest).sync_once();
    CHECK_MSG(sp.indexed_height() == 3, "precondition: A0..A3 indexed");

    MidPassReorgChain race;
    race.a = &brA;
    race.b = &brB;
    race.armed = true;
    Indexer(race, sp, Network::Regtest).sync_once();

    CHECK_MSG(race.switched, "mid-pass reorg hook fired after handle_reorg verified height 3");
    CHECK_MSG(sp.indexed_height() == 5, "mid-pass reorg reconciled to B tip (height 5)");
    CHECK_MSG(sp.hash_at(2) && *sp.hash_at(2) == mkblockhash(0x52), "height 2 rolled back to B2 (not spliced A2)");
    CHECK_MSG(sp.hash_at(3) && *sp.hash_at(3) == mkblockhash(0x53), "height 3 rolled back to B3 (not spliced A3)");
    CHECK_MSG(sp.hash_at(5) && *sp.hash_at(5) == mkblockhash(0x55), "height 5 is B5");
    auto sa = sp.address(addrA);
    auto sb = sp.address(addrB);
    CHECK_MSG(sa && sa->balance == 100'000'000, "A keeps only shared r0+r1 (A2, A3 rolled back)");
    CHECK_MSG(sb && sb->balance == 200'000'000, "B has all 4 fork coinbases (B2..B5)");

    // Shorter-chain reorg: node reorganizes from height 5 down to a shorter chain at height 3.
    mock::MockChainClient shorter;
    shorter.add_block(r0);
    shorter.add_block(r1);
    shorter.add_block(cbBlock(2, A, 0x62, 62));
    shorter.add_block(cbBlock(3, A, 0x63, 63));
    Indexer(shorter, sp, Network::Regtest).sync_once();

    CHECK_MSG(sp.indexed_height() == 3, "shorter-chain reorg rolls back tip from 5 to 3 without throwing");
    CHECK_MSG(!sp.block(4) && !sp.block(5), "blocks above the shorter tip are removed");
    CHECK_MSG(sp.hash_at(2) && *sp.hash_at(2) == mkblockhash(0x62), "height 2 matches shorter branch");
    CHECK_MSG(sp.hash_at(3) && *sp.hash_at(3) == mkblockhash(0x63), "height 3 matches shorter branch");
    auto sa2 = sp.address(addrA);
    CHECK_MSG(sa2 && sa2->balance == 200'000'000, "A has r0, r1 and shorter-branch blocks 2, 3");
    CHECK_MSG(!sp.address(addrB), "B's coins from the longer abandoned branch are rolled back");
  }

  // Bridge release coins must be indexed (balance, UTXOs, supply, spend fee, provenance, reorg).
  {
    const OwnerRoot C = mkowner(0xC3);
    const std::string addrC = encode_address(Network::Regtest, C);
    const Salt relSalt = mksalt(0x71);
    const uint64_t relNet = 900'000;
    const Hash relCommit = commit(relNet, C, relSalt);

    mock::MockChainClient rc;
    WBlock rb0 = cbBlock(0, A, 0x80, 80);
    WBlock rb1 = cbBlock(1, A, 0x81, 81);
    rb1.releases.push_back(WRelease{relNet, C, relSalt, mktxid(0x91), mktxid(0x92), 910'000, 10'000});

    WBlock rb2 = cbBlock(2, A, 0x82, 82);
    WTx spendRel;
    spendRel.txid = mktxid(0x88);
    spendRel.coinbase = false;
    spendRel.inputs.push_back(WInput{relCommit});
    spendRel.outputs.push_back(WOutput{850'000, B, mksalt(0x72)});
    rb2.txs.push_back(spendRel);

    rc.add_block(rb0);
    rc.add_block(rb1);
    MemIndexStore rstore;
    Indexer(rc, rstore, Network::Regtest).sync_once();

    auto ac = rstore.address(addrC);
    CHECK_MSG(ac && ac->balance == relNet && ac->utxo_count == 1 && ac->coin_count == 1,
              "bridge release coin gives recipient balance and UTXO");
    CHECK_MSG(rstore.balance_for_owner(C) == relNet, "balance_for_owner includes bridge release");
    auto uc = rstore.unspent_for_owner(C);
    CHECK_MSG(uc.size() == 1 && uc[0].tx_hash == rb1.hash && uc[0].tx_pos == 1 && uc[0].value == relNet,
              "release UTXO uses block hash and vout offset past coinbase");
    CHECK_MSG(rstore.stats().unspent_supply == 100'000'000 + relNet,
              "unspent_supply includes minted bridge release coin");

    // Spend the bridge release coin in block 2: fee must be in_sum - out_sum (50_000), not 0.
    rc.add_block(rb2);
    Indexer(rc, rstore, Network::Regtest).sync_once();
    auto stx = rstore.tx(mktxid(0x88));
    CHECK_MSG(stx && stx->fee == 50'000, "spend of bridge release coin computes exact fee (not 0)");
    auto prov = rstore.inputs_for_tx(mktxid(0x88));
    CHECK_MSG(prov.size() == 1 && prov[0].amount == relNet && prov[0].owner == C && !prov[0].coinbase &&
                  prov[0].created_height == 1,
              "release spend provenance records net amount, owner, height, and coinbase=false");
    auto ac2 = rstore.address(addrC);
    auto ab2 = rstore.address(addrB);
    CHECK_MSG(ac2 && ac2->balance == 0 && ac2->utxo_count == 0, "C spent its release coin");
    CHECK_MSG(ab2 && ab2->balance == 850'000 && ab2->utxo_count == 1, "B received 850_000 from release spend");
    CHECK_MSG(rstore.stats().unspent_supply == 150'000'000 + 850'000,
              "unspent_supply reflects coinbases + net release minus spend fee");

    // Reorg rolling back block 2 unspends the release coin; rolling back block 1 removes it.
    rstore.rollback_above(1);
    CHECK_MSG(rstore.balance_for_owner(C) == relNet && !rstore.address(addrB),
              "rollback past spend restores release coin unspent");
    rstore.rollback_above(0);
    CHECK_MSG(!rstore.address(addrC) && rstore.stats().unspent_supply == 50'000'000,
              "rollback past release block removes released coin and restores supply");
  }

  // Atomic block indexing: a throw mid-block (after put_coin, mark_spent, put_tx) must roll back
  // the entire block so zero partial rows survive a crash or reorg.
  {
    struct ThrowOnPutBlockStore : MemIndexStore {
      uint64_t fail_height = 0;
      bool armed = false;
      void put_block(const specie::indexer::BlockRow& b) override {
        if (armed && b.height == fail_height)
          throw std::runtime_error("injected mid-block DB fault on put_block");
        MemIndexStore::put_block(b);
      }
    };

    const Salt sRel = mksalt(0xA7);
    WBlock ab0 = cbBlock(0, A, 0x90, 90);
    const Hash a0Commit = commit(50'000'000, A, mksalt(90));
    WBlock ab1 = cbBlock(1, A, 0x91, 91);
    WTx spend0;
    spend0.txid = mktxid(0x95);
    spend0.coinbase = false;
    spend0.inputs.push_back(WInput{a0Commit});
    spend0.outputs.push_back(WOutput{49'000'000, B, mksalt(0x96)});
    ab1.txs.push_back(spend0);
    ab1.releases.push_back(WRelease{100'000, B, sRel, mktxid(0x97), mktxid(0x98), 101'000, 1'000});

    mock::MockChainClient ac;
    ac.add_block(ab0);
    ac.add_block(ab1);

    ThrowOnPutBlockStore astore;
    astore.fail_height = 1;
    astore.armed = true;
    Indexer(ac, astore, Network::Regtest).sync_once();

    CHECK_MSG(astore.indexed_height() == 0, "mid-block fault leaves indexed_height at parent (0)");
    CHECK_MSG(!astore.block(1), "failed block 1 row not persisted");
    CHECK_MSG(!astore.tx(mktxid(0x95)), "failed block 1 tx row rolled back");
    CHECK_MSG(!astore.address(addrB), "failed block 1 output and release coins rolled back");
    auto aa = astore.address(addrA);
    CHECK_MSG(aa && aa->balance == 50'000'000 && aa->utxo_count == 1,
              "block 0 coin remains unspent after block 1 transaction rollback");
    CHECK_MSG(astore.stats().coins == 1 && astore.stats().txs == 1 && astore.stats().unspent_supply == 50'000'000,
              "no partial rows remain in store after mid-block failure");

    // Reorg to a different block 1 after the failed attempt leaves zero stale rows
    // from aborted ab1.
    astore.armed = false;
    mock::MockChainClient ac_fork;
    ac_fork.add_block(ab0);
    ac_fork.add_block(cbBlock(1, A, 0x92, 92));
    Indexer(ac_fork, astore, Network::Regtest).sync_once();
    CHECK_MSG(astore.indexed_height() == 1 && !astore.address(addrB) && !astore.tx(mktxid(0x95)),
              "reorg after aborted block 1 has zero leftover partial rows");
    CHECK_MSG(astore.stats().unspent_supply == 100'000'000, "supply equals clean fork coinbases");
  }

  TU_DONE();
}
