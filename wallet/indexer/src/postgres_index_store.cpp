// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// libpq-backed IndexStore.
// Ids (commitment, owner, txid) are 48-byte width-24 Words stored as lowercase-hex TEXT; the
// block hash is a 32-byte value tail-zero-padded into a Word. Amounts and heights are BIGINT,
// flags BOOLEAN. Writes use INSERT ... ON CONFLICT ... DO UPDATE so re-indexing a height is
// idempotent. The mempool overlay is in memory and reuses the delta logic of MemIndexStore
// (spends are resolved by commitment through a coins lookup).

#include "postgres_index_store.hpp"

#include <algorithm>
#include <set>
#include <cstring>
#include <stdexcept>

#include <libpq-fe.h>

namespace specie::indexer {

namespace {

// Throws on a malformed value: a damaged row must not decode to zeros and be served as a
// valid-looking but wrong owner or commitment.
std::array<uint8_t, 48> hex_to_48(const char* h) {
  auto nib = [](char c) -> int {
    if (c >= '0' && c <= '9')
      return c - '0';
    if (c >= 'a' && c <= 'f')
      return c - 'a' + 10;
    if (c >= 'A' && c <= 'F')
      return c - 'A' + 10;
    return -1;
  };
  if (!h || std::strlen(h) != 96)
    throw std::runtime_error("PostgresIndexStore: expected 96-hex, got a corrupt/short DB value");
  std::array<uint8_t, 48> o{};
  for (int i = 0; i < 48; ++i) {
    const int hi = nib(h[i * 2]), lo = nib(h[i * 2 + 1]);
    if (hi < 0 || lo < 0)
      throw std::runtime_error("PostgresIndexStore: non-hex character in a DB value (corrupt row)");
    o[i] = uint8_t((hi << 4) | lo);
  }
  return o;
}

PGresult* run(PGconn* c, const char* sql, const std::vector<std::string>& params) {
  std::vector<const char*> vals;
  vals.reserve(params.size());
  for (const auto& s : params)
    vals.push_back(s.c_str());
  PGresult* r =
      PQexecParams(c, sql, int(params.size()), nullptr, vals.empty() ? nullptr : vals.data(), nullptr, nullptr, 0);
  const ExecStatusType st = PQresultStatus(r);
  if (st != PGRES_COMMAND_OK && st != PGRES_TUPLES_OK) {
    std::string err = PQresultErrorMessage(r);
    PQclear(r);
    throw std::runtime_error("PostgresIndexStore: " + err + " [" + std::string(sql) + "]");
  }
  return r;
}

void cmd(PGconn* c, const char* sql, const std::vector<std::string>& params = {}) {
  PQclear(run(c, sql, params));
}

void exec_multi(PGconn* c, const char* sql) {
  PGresult* r = PQexec(c, sql);
  const ExecStatusType st = PQresultStatus(r);
  const bool ok = (st == PGRES_COMMAND_OK || st == PGRES_TUPLES_OK);
  std::string err = ok ? "" : PQresultErrorMessage(r);
  PQclear(r);
  if (!ok)
    throw std::runtime_error("PostgresIndexStore: " + err);
}

uint64_t u64(const char* s) {
  return s && *s ? std::strtoull(s, nullptr, 10) : 0;
}
int64_t i64(const char* s) {
  return s && *s ? std::strtoll(s, nullptr, 10) : 0;
}

}

PostgresIndexStore::PostgresIndexStore(const std::string& conninfo, bool reset) {
  conn_ = PQconnectdb(conninfo.c_str());
  if (PQstatus(conn_) != CONNECTION_OK) {
    std::string err = PQerrorMessage(conn_);
    PQfinish(conn_);
    conn_ = nullptr;
    throw std::runtime_error("PostgresIndexStore: connect failed: " + err);
  }
  exec_multi(
      conn_,
      "CREATE TABLE IF NOT EXISTS blocks (height BIGINT PRIMARY KEY, hash TEXT NOT NULL, tx_count BIGINT NOT NULL,"
      "  time BIGINT NOT NULL DEFAULT 0);"
      "CREATE TABLE IF NOT EXISTS txs (txid TEXT PRIMARY KEY, height BIGINT NOT NULL, coinbase BOOLEAN NOT NULL,"
      "  nin BIGINT NOT NULL, nout BIGINT NOT NULL, fee BIGINT NOT NULL);"
      "CREATE TABLE IF NOT EXISTS coins (commitment TEXT PRIMARY KEY, amount BIGINT NOT NULL, owner TEXT NOT NULL,"
      "  address TEXT NOT NULL, created_txid TEXT NOT NULL, vout BIGINT NOT NULL, height BIGINT NOT NULL,"
      "  coinbase BOOLEAN NOT NULL, spent BOOLEAN NOT NULL, spent_txid TEXT NOT NULL, spent_height BIGINT NOT NULL,"
      "  spent_vin BIGINT NOT NULL DEFAULT 0);"
      "CREATE INDEX IF NOT EXISTS coins_owner_idx ON coins(owner);"
      "CREATE INDEX IF NOT EXISTS coins_addr_idx ON coins(address);"
      "CREATE INDEX IF NOT EXISTS coins_height_idx ON coins(height);"
      "CREATE INDEX IF NOT EXISTS coins_spent_txid_idx ON coins(spent_txid);"
      "CREATE INDEX IF NOT EXISTS txs_height_idx ON txs(height);");
  if (reset)
    exec_multi(conn_, "TRUNCATE blocks, txs, coins;");
  recompute_tip();
}

PostgresIndexStore::~PostgresIndexStore() {
  if (conn_)
    PQfinish(conn_);
}

void PostgresIndexStore::recompute_tip() {
  PGresult* r = run(conn_, "SELECT COALESCE(MAX(height), -1) FROM blocks", {});
  tip_ = PQntuples(r) ? i64(PQgetvalue(r, 0, 0)) : -1;
  PQclear(r);
}

void PostgresIndexStore::begin_tx() {
  cmd(conn_, "BEGIN");
  in_tx_ = true;
  pre_tx_tip_ = tip_;
}

void PostgresIndexStore::commit_tx() {
  cmd(conn_, "COMMIT");
  in_tx_ = false;
}

void PostgresIndexStore::rollback_tx() {
  if (!in_tx_)
    return;
  in_tx_ = false;
  tip_ = pre_tx_tip_;
  try {
    cmd(conn_, "ROLLBACK");
  } catch (...) {
  }
}

void PostgresIndexStore::put_block(const BlockRow& b) {
  cmd(conn_,
      "INSERT INTO blocks(height,hash,tx_count,time) VALUES($1,$2,$3,$4) "
      "ON CONFLICT(height) DO UPDATE SET hash=EXCLUDED.hash, tx_count=EXCLUDED.tx_count, time=EXCLUDED.time",
      {std::to_string(b.height), tohex(b.hash), std::to_string(b.tx_count), std::to_string(b.time)});
  if (int64_t(b.height) > tip_)
    tip_ = int64_t(b.height);
}

void PostgresIndexStore::put_tx(const TxRow& t) {
  cmd(conn_,
      "INSERT INTO txs(txid,height,coinbase,nin,nout,fee) VALUES($1,$2,$3,$4,$5,$6) "
      "ON CONFLICT(txid) DO UPDATE SET height=EXCLUDED.height, coinbase=EXCLUDED.coinbase, "
      "nin=EXCLUDED.nin, nout=EXCLUDED.nout, fee=EXCLUDED.fee",
      {tohex(t.txid),
       std::to_string(t.height),
       t.coinbase ? "t" : "f",
       std::to_string(t.nin),
       std::to_string(t.nout),
       std::to_string(t.fee)});
}

void PostgresIndexStore::put_coin(const CoinRow& c) {
  cmd(conn_,
      "INSERT INTO coins(commitment,amount,owner,address,created_txid,vout,height,coinbase,spent,spent_txid,spent_height,spent_vin) "
      "VALUES($1,$2,$3,$4,$5,$6,$7,$8,$9,$10,$11,$12) "
      "ON CONFLICT(commitment) DO UPDATE SET amount=EXCLUDED.amount, owner=EXCLUDED.owner, address=EXCLUDED.address, "
      "created_txid=EXCLUDED.created_txid, vout=EXCLUDED.vout, height=EXCLUDED.height, coinbase=EXCLUDED.coinbase, "
      "spent=EXCLUDED.spent, spent_txid=EXCLUDED.spent_txid, spent_height=EXCLUDED.spent_height, spent_vin=EXCLUDED.spent_vin",
      {tohex(c.commitment),
       std::to_string(c.amount),
       tohex(c.owner),
       c.address,
       tohex(c.created_txid),
       std::to_string(c.vout),
       std::to_string(c.height),
       c.coinbase ? "t" : "f",
       c.spent ? "t" : "f",
       tohex(c.spent_txid),
       std::to_string(c.spent_height),
       std::to_string(c.spent_vin)});
}

uint64_t PostgresIndexStore::mark_spent(const Hash& commitment, const Hash& spent_txid, uint64_t height, uint32_t vin) {
  PGresult* r = run(
      conn_,
      "UPDATE coins SET spent=true, spent_txid=$2, spent_height=$3, spent_vin=$4 WHERE commitment=$1 RETURNING amount",
      {tohex(commitment), tohex(spent_txid), std::to_string(height), std::to_string(vin)});
  const uint64_t amt = PQntuples(r) ? u64(PQgetvalue(r, 0, 0)) : 0;
  PQclear(r);
  return amt;
}

void PostgresIndexStore::rollback_above(int64_t keep) {
  const std::string k = std::to_string(keep);
  cmd(conn_, "BEGIN");
  try {
    cmd(conn_, "DELETE FROM blocks WHERE height>$1", {k});
    cmd(conn_, "DELETE FROM txs WHERE height>$1", {k});
    cmd(conn_, "DELETE FROM coins WHERE height>$1", {k});
    cmd(conn_,
        "UPDATE coins SET spent=false, spent_txid='', spent_height=0, spent_vin=0 WHERE spent=true AND spent_height>$1",
        {k});
    cmd(conn_, "COMMIT");
  } catch (...) {
    try {
      cmd(conn_, "ROLLBACK");
    } catch (...) {
    }
    throw;
  }
  recompute_tip();
}

std::optional<Hash> PostgresIndexStore::hash_at(uint64_t h) const {
  PGresult* r = run(conn_, "SELECT hash FROM blocks WHERE height=$1", {std::to_string(h)});
  std::optional<Hash> out;
  if (PQntuples(r))
    out = hex_to_48(PQgetvalue(r, 0, 0));
  PQclear(r);
  return out;
}

int64_t PostgresIndexStore::indexed_height() const {
  return tip_;
}

Stats PostgresIndexStore::stats() const {
  Stats s;
  s.tip = tip_;
  PGresult* r =
      run(conn_,
          "SELECT (SELECT COUNT(*) FROM blocks), (SELECT COUNT(*) FROM txs), (SELECT COUNT(*) FROM coins), "
          "(SELECT COUNT(*) FROM coins WHERE NOT spent), (SELECT COALESCE(SUM(amount),0) FROM coins WHERE NOT spent)",
          {});
  if (PQntuples(r)) {
    s.blocks = u64(PQgetvalue(r, 0, 0));
    s.txs = u64(PQgetvalue(r, 0, 1));
    s.coins = u64(PQgetvalue(r, 0, 2));
    s.utxos = u64(PQgetvalue(r, 0, 3));
    s.unspent_supply = u64(PQgetvalue(r, 0, 4));
  }
  PQclear(r);
  return s;
}

std::optional<AddressSummary> PostgresIndexStore::address(const std::string& addr) const {
  PGresult* r = run(conn_,
                    "SELECT COUNT(*), COALESCE(SUM(amount),0), COUNT(*) FILTER (WHERE NOT spent), "
                    "COALESCE(SUM(amount) FILTER (WHERE NOT spent),0) FROM coins WHERE address=$1",
                    {addr});
  std::optional<AddressSummary> out;
  if (PQntuples(r) && u64(PQgetvalue(r, 0, 0)) > 0) {
    AddressSummary a;
    a.address = addr;
    a.coin_count = u64(PQgetvalue(r, 0, 0));
    a.received = u64(PQgetvalue(r, 0, 1));
    a.utxo_count = u64(PQgetvalue(r, 0, 2));
    a.balance = u64(PQgetvalue(r, 0, 3));
    out = a;
  }
  PQclear(r);
  return out;
}

std::optional<BlockRow> PostgresIndexStore::block(uint64_t h) const {
  PGresult* r = run(conn_, "SELECT height,hash,tx_count,time FROM blocks WHERE height=$1", {std::to_string(h)});
  std::optional<BlockRow> out;
  if (PQntuples(r)) {
    BlockRow b;
    b.height = u64(PQgetvalue(r, 0, 0));
    b.hash = hex_to_48(PQgetvalue(r, 0, 1));
    b.tx_count = uint32_t(u64(PQgetvalue(r, 0, 2)));
    b.time = i64(PQgetvalue(r, 0, 3));
    out = b;
  }
  PQclear(r);
  return out;
}

std::optional<TxRow> PostgresIndexStore::tx(const Hash& txid) const {
  PGresult* r = run(conn_, "SELECT txid,height,coinbase,nin,nout,fee FROM txs WHERE txid=$1", {tohex(txid)});
  std::optional<TxRow> out;
  if (PQntuples(r)) {
    TxRow t;
    t.txid = hex_to_48(PQgetvalue(r, 0, 0));
    t.height = u64(PQgetvalue(r, 0, 1));
    t.coinbase = PQgetvalue(r, 0, 2)[0] == 't';
    t.nin = uint32_t(u64(PQgetvalue(r, 0, 3)));
    t.nout = uint32_t(u64(PQgetvalue(r, 0, 4)));
    t.fee = u64(PQgetvalue(r, 0, 5));
    out = t;
  }
  PQclear(r);
  return out;
}

std::vector<InputProvenance> PostgresIndexStore::inputs_for_tx(const Hash& txid) const {
  PGresult* r = run(conn_,
                    "SELECT c.amount, c.owner, c.height, COALESCE(b.time,0), c.coinbase "
                    "FROM coins c LEFT JOIN blocks b ON b.height = c.height "
                    "WHERE c.spent_txid=$1 ORDER BY c.spent_vin",
                    {tohex(txid)});
  std::vector<InputProvenance> out;
  for (int i = 0; i < PQntuples(r); ++i)
    out.push_back(InputProvenance{u64(PQgetvalue(r, i, 0)),
                                  hex_to_48(PQgetvalue(r, i, 1)),
                                  i64(PQgetvalue(r, i, 2)),
                                  i64(PQgetvalue(r, i, 3)),
                                  PQgetvalue(r, i, 4)[0] == 't'});
  PQclear(r);
  return out;
}

std::vector<OwnerRoot> PostgresIndexStore::distinct_owners() const {
  PGresult* r = run(conn_, "SELECT DISTINCT owner FROM coins", {});
  std::vector<OwnerRoot> out;
  out.reserve(PQntuples(r));
  for (int i = 0; i < PQntuples(r); ++i)
    out.push_back(hex_to_48(PQgetvalue(r, i, 0)));
  PQclear(r);
  return out;
}

std::vector<std::pair<Hash, uint64_t>> PostgresIndexStore::history_for_owner(const OwnerRoot& owner) const {
  PGresult* r = run(conn_,
                    "SELECT created_txid, height FROM coins WHERE owner=$1 "
                    "UNION SELECT spent_txid, spent_height FROM coins WHERE owner=$1 AND spent ORDER BY 2",
                    {tohex(owner)});
  std::vector<std::pair<Hash, uint64_t>> out;
  for (int i = 0; i < PQntuples(r); ++i)
    out.push_back({hex_to_48(PQgetvalue(r, i, 0)), u64(PQgetvalue(r, i, 1))});
  PQclear(r);
  std::sort(out.begin(), out.end(), [](const auto& a, const auto& b) { return a.second < b.second; });
  for (const auto& tx : mempool_) {
    bool touches = false;
    for (const auto& o : tx.outputs)
      if (o.owner == owner) {
        touches = true;
        break;
      }
    if (!touches)
      for (const auto& in : tx.inputs) {
        OwnerRoot oo{};
        uint64_t amt = 0;
        if (lookup_coin(in.commitment, oo, amt) && oo == owner) {
          touches = true;
          break;
        }
      }
    if (touches)
      out.push_back({tx.txid, 0});
  }
  return out;
}

uint64_t PostgresIndexStore::balance_for_owner(const OwnerRoot& owner) const {
  PGresult* r = run(conn_, "SELECT COALESCE(SUM(amount),0) FROM coins WHERE owner=$1 AND NOT spent", {tohex(owner)});
  const uint64_t b = PQntuples(r) ? u64(PQgetvalue(r, 0, 0)) : 0;
  PQclear(r);
  return b;
}

bool PostgresIndexStore::lookup_coin(const Hash& commitment, OwnerRoot& owner, uint64_t& amount) const {
  PGresult* r = run(conn_, "SELECT owner, amount FROM coins WHERE commitment=$1", {tohex(commitment)});
  bool found = PQntuples(r) > 0;
  if (found) {
    owner = hex_to_48(PQgetvalue(r, 0, 0));
    amount = u64(PQgetvalue(r, 0, 1));
  }
  PQclear(r);
  return found;
}

void PostgresIndexStore::set_mempool(std::vector<WTx> txs) {
  mempool_ = std::move(txs);
  ++mempool_ver_;
}
uint64_t PostgresIndexStore::mempool_version() const {
  return mempool_ver_;
}

std::vector<OwnerRoot> PostgresIndexStore::mempool_owners() const {
  std::set<OwnerRoot> s;
  for (const auto& tx : mempool_) {
    for (const auto& o : tx.outputs)
      s.insert(o.owner);
    for (const auto& in : tx.inputs) {
      OwnerRoot oo{};
      uint64_t amt = 0;
      if (lookup_coin(in.commitment, oo, amt))
        s.insert(oo);
    }
  }
  return {s.begin(), s.end()};
}

int64_t PostgresIndexStore::unconfirmed_for_owner(const OwnerRoot& owner) const {
  int64_t delta = 0;
  for (const auto& tx : mempool_) {
    for (const auto& o : tx.outputs)
      if (o.owner == owner)
        delta += int64_t(o.amount);
    for (const auto& in : tx.inputs) {
      OwnerRoot oo{};
      uint64_t amt = 0;
      if (lookup_coin(in.commitment, oo, amt) && oo == owner)
        delta -= int64_t(amt);
    }
  }
  return delta;
}

std::vector<Utxo> PostgresIndexStore::unspent_for_owner(const OwnerRoot& owner) const {
  PGresult* r = run(conn_,
                    "SELECT created_txid, vout, height, amount FROM coins WHERE owner=$1 AND NOT spent ORDER BY height",
                    {tohex(owner)});
  std::vector<Utxo> out;
  for (int i = 0; i < PQntuples(r); ++i)
    out.push_back(Utxo{hex_to_48(PQgetvalue(r, i, 0)),
                       uint32_t(u64(PQgetvalue(r, i, 1))),
                       i64(PQgetvalue(r, i, 2)),
                       u64(PQgetvalue(r, i, 3))});
  PQclear(r);
  for (const auto& tx : mempool_)
    for (uint32_t v = 0; v < tx.outputs.size(); ++v)
      if (tx.outputs[v].owner == owner)
        out.push_back(Utxo{tx.txid, v, 0, tx.outputs[v].amount});
  return out;
}

std::vector<Hash> PostgresIndexStore::mempool_txids() const {
  std::vector<Hash> out;
  out.reserve(mempool_.size());
  for (const auto& tx : mempool_)
    out.push_back(tx.txid);
  return out;
}

}
