// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// pg_index_store_test: runs the IndexStore conformance scenario against a live PostgresIndexStore.
// The scenario is the same one indexer_test drives against MemIndexStore: index a small chain, check
// stats, address balances and fees, reorg rollback, and the mempool overlay (unconfirmed balance,
// listunspent, ids feeding /mempool).
//
// Gated on env SPECIE_TEST_PG=<libpq conninfo>, e.g. "host=/tmp port=5433 dbname=specie_indexer".
// With it unset the test prints a skip and exits 77, which ctest reports as Skipped.

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <string>

#include "mock_chain_client.h"
#include "test_util.h"
#include "specie/wallet/abi.h"
#include "specie/wallet/address.h"

#include "indexer.hpp"
#include "postgres_index_store.hpp"

using namespace specie::wallet;
using specie::indexer::Indexer;
using specie::indexer::PostgresIndexStore;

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
  const char* conninfo = std::getenv("SPECIE_TEST_PG");
  if (!conninfo || !*conninfo) {
    std::printf("  [SKIP] pg_index_store_test: set SPECIE_TEST_PG=<libpq conninfo> to run\n");
    // Exit 77 is ctest's SKIP_RETURN_CODE: a skip must not read as a pass, since no DB was used.
    return 77;
  }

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
  send.inputs.push_back(WInput{cb0Commit});
  send.outputs.push_back(WOutput{30'000'000, B, sB});
  send.outputs.push_back(WOutput{19'000'000, A, sChg});
  WBlock b1;
  b1.height = 1;
  b1.hash = mkblockhash(1);
  b1.txs = {cb1, send};

  PostgresIndexStore pg(conninfo, true);

  mock::MockChainClient chain;
  chain.add_block(b0);
  chain.add_block(b1);
  Indexer(chain, pg, Network::Regtest).sync_once();

  auto st = pg.stats();
  CHECK_MSG(st.tip == 1, "pg: tip == 1");
  CHECK_MSG(st.coins == 4, "pg: 4 coins (2 coinbase + payment + change)");
  CHECK_MSG(st.utxos == 3, "pg: 3 utxos (A's block0 coinbase spent)");
  CHECK_MSG(st.unspent_supply == 99'000'000, "pg: unspent supply = 99e6");

  auto a = pg.address(addrA);
  CHECK_MSG(a && a->balance == 69'000'000, "pg: A balance = cb1(50e6)+change(19e6)");
  auto bsum = pg.address(addrB);
  CHECK_MSG(bsum && bsum->balance == 30'000'000, "pg: B balance = 30e6");

  auto sendRow = pg.tx(mktxid(12));
  CHECK_MSG(sendRow && sendRow->fee == 1'000'000 && !sendRow->coinbase && sendRow->nin == 1 && sendRow->nout == 2,
            "pg: send fee 1e6, shape 1-in/2-out");
  CHECK_MSG(pg.balance_for_owner(A) == 69'000'000 && pg.balance_for_owner(B) == 30'000'000, "pg: balance_for_owner");
  CHECK_MSG(pg.hash_at(1) && *pg.hash_at(1) == mkblockhash(1), "pg: hash_at(1)");

  auto hb = pg.history_for_owner(B);
  CHECK_MSG(hb.size() == 1 && hb[0].first == mktxid(12) && hb[0].second == 1, "pg: B history = 1 tx @ h1");

  auto prov = pg.inputs_for_tx(mktxid(12));
  CHECK_MSG(prov.size() == 1 && prov[0].amount == 50'000'000 && prov[0].owner == A && prov[0].created_height == 0 &&
                prov[0].coinbase && prov[0].created_time == 1781000007,
            "pg: provenance = 1 input, cb0 @ h0, created_time = block0 mediantime");

  WTx pend;
  pend.txid = mktxid(0x7E);
  pend.coinbase = false;
  pend.inputs.push_back(WInput{commit(19'000'000, A, sChg)});
  pend.outputs.push_back(WOutput{12'000'000, B, mksalt(0x50)});
  pend.outputs.push_back(WOutput{6'000'000, A, mksalt(0x51)});
  pg.set_mempool({pend});
  CHECK_MSG(pg.balance_for_owner(B) == 30'000'000, "pg: B confirmed unchanged by mempool");
  CHECK_MSG(pg.unconfirmed_for_owner(B) == 12'000'000, "pg: B unconfirmed +12e6");
  CHECK_MSG(pg.unconfirmed_for_owner(A) == -13'000'000, "pg: A unconfirmed = +6e6 change - 19e6 spent");
  auto ub = pg.unspent_for_owner(B);
  CHECK_MSG(ub.size() == 2 && ub.back().height == 0 && ub.back().value == 12'000'000,
            "pg: B listunspent = confirmed 30e6 + pending 12e6@h0");
  auto mt = pg.mempool_txids();
  CHECK_MSG(mt.size() == 1 && mt[0] == mktxid(0x7E), "pg: mempool_txids = [pending]");
  pg.set_mempool({});
  CHECK_MSG(pg.unconfirmed_for_owner(B) == 0 && pg.mempool_txids().empty(), "pg: cleared mempool");

  mock::MockChainClient fork;
  fork.add_block(b0);
  WBlock b1p;
  b1p.height = 1;
  b1p.hash = mkblockhash(0x99);
  b1p.txs = {cb1};
  fork.add_block(b1p);
  Indexer(fork, pg, Network::Regtest).sync_once();
  CHECK_MSG(pg.indexed_height() == 1 && pg.hash_at(1) && *pg.hash_at(1) == mkblockhash(0x99),
            "pg: reorg to fork block");
  CHECK_MSG(!pg.tx(mktxid(12)), "pg: send tx rolled back");
  CHECK_MSG(!pg.address(addrB), "pg: B no longer seen after reorg");
  auto a2 = pg.address(addrA);
  CHECK_MSG(a2 && a2->balance == 100'000'000, "pg: A's cb0 un-spent again (50e6 + 50e6)");

  // Transaction rollback leaves zero partial rows in Postgres.
  pg.begin_tx();
  pg.put_coin(
      specie::indexer::
          CoinRow{commit(123'456, B, mksalt(0xEE)), 123'456, B, addrB, mkblockhash(0xFE), 0, 2, false, false, {}, 0});
  pg.put_block(specie::indexer::BlockRow{2, mkblockhash(0xFE), 1, 1781000200});
  pg.rollback_tx();
  CHECK_MSG(pg.indexed_height() == 1 && !pg.block(2) && !pg.address(addrB),
            "pg: rollback_tx discards uncommitted block and coin rows and restores tip");

  TU_DONE();
}
