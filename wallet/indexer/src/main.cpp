// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// specie-indexer: the explorer's backend, built on the wallet's chain-reading library.
// Connects to the node over cookie-auth JSON-RPC (RealChainClient), indexes all owners into a
// store (in-memory MemIndexStore, or PostgresIndexStore behind the same interface), and either
// reports stats / an address summary or serves the REST and Electrum query APIs.
//
// Usage:
//   specie-indexer --node-endpoint=127.0.0.1:29591 --node-cookie=<datadir>/.cookie \
//                  [--chain=regtest] [--poll=SECS] [--address=rspc1...]
//
// --poll=0 (default): one catch-up pass, print, exit. --poll=N: re-sync every N seconds (reorg-safe).
// The Postgres connection string is read from the SPECIE_INDEXER_POSTGRES environment variable.

#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <mutex>
#include <string>
#include <thread>

#include "electrum.hpp"
#include "indexer.hpp"
#include "real_chain_client.hpp"
#include "serve.hpp"
#include "specie/wallet/address.h"
#ifdef SPECIE_INDEXER_POSTGRES
#include "postgres_index_store.hpp"
#endif

using namespace specie;

static wallet::Network parse_net(const std::string& s) {
  if (s == "main" || s == "mainnet")
    return wallet::Network::Mainnet;
  if (s == "test" || s == "testnet")
    return wallet::Network::Testnet;
  return wallet::Network::Regtest;
}

int main(int argc, char** argv) {
  std::string host = "127.0.0.1", cookie, chain = "regtest", addr, bind = "127.0.0.1", datadir, pg_conninfo;
  int port = 29591, poll = 0, serve_port = 0, electrum_port = 0;
  for (int i = 1; i < argc; ++i) {
    const std::string a = argv[i];
    auto val = [&](const char* k) { return a.substr(std::string(k).size()); };
    if (a.rfind("--node-endpoint=", 0) == 0) {
      const std::string e = val("--node-endpoint=");
      const auto c = e.find(':');
      if (c != std::string::npos) {
        host = e.substr(0, c);
        port = std::stoi(e.substr(c + 1));
      }
    } else if (a.rfind("--node-cookie=", 0) == 0)
      cookie = val("--node-cookie=");
    else if (a.rfind("--chain=", 0) == 0)
      chain = val("--chain=");
    else if (a.rfind("--poll=", 0) == 0)
      poll = std::stoi(val("--poll="));
    else if (a.rfind("--address=", 0) == 0)
      addr = val("--address=");
    else if (a.rfind("--serve=", 0) == 0)
      serve_port = std::stoi(val("--serve="));
    else if (a.rfind("--electrum=", 0) == 0)
      electrum_port = std::stoi(val("--electrum="));
    else if (a.rfind("--bind=", 0) == 0)
      bind = val("--bind=");
    else if (a.rfind("--datadir=", 0) == 0)
      datadir = val("--datadir=");
    else if (a.rfind("--postgres=", 0) == 0)
      pg_conninfo = val("--postgres=");
    else if (a == "-h" || a == "--help") {
      std::printf(
          "specie-indexer --node-endpoint=host:port --node-cookie=PATH "
          "[--chain=regtest] [--poll=SECS] [--address=ADDR] [--serve=PORT] [--electrum=PORT] [--bind=IP] [--postgres=CONNINFO]\n"
          "  Indexes ALL owners into a store (in-memory + snapshot by default; Postgres with --postgres).\n"
          "  --serve=PORT:    poll the node + read-only JSON API (/stats /tip /mempool /block /tx /address).\n"
          "  --electrum=PORT: Electrum-protocol TCP server for the explorer's address pages.\n"
          "  --postgres=STR:  use a PostgreSQL store (libpq conninfo); needs a build with SPECIE_INDEXER_POSTGRES.\n"
          "                   Prefer the SPECIE_INDEXER_POSTGRES env var (or PGPASSWORD/~/.pgpass) so the\n"
          "                   DB password is not on the command line (visible in `ps`).\n");
      return 0;
    }
  }
  if (cookie.empty()) {
    std::fprintf(stderr, "specie-indexer: need --node-cookie=PATH\n");
    return 1;
  }

  if (pg_conninfo.empty()) {
    if (const char* env = std::getenv("SPECIE_INDEXER_POSTGRES"))
      pg_conninfo = env;
  } else if (pg_conninfo.find("password=") != std::string::npos) {
    std::fprintf(stderr,
                 "specie-indexer: WARNING: a password on --postgres= is visible in `ps` and shell "
                 "history. Prefer SPECIE_INDEXER_POSTGRES=<conninfo> (env), or PGPASSWORD / ~/.pgpass "
                 "with a password-less conninfo.\n");
  }

  walletd::RealChainClient client(host, port, cookie);

  std::unique_ptr<indexer::IndexStore> store_owned;
  indexer::MemIndexStore* mem = nullptr;
  if (!pg_conninfo.empty()) {
#ifdef SPECIE_INDEXER_POSTGRES
    store_owned = std::make_unique<indexer::PostgresIndexStore>(pg_conninfo);
    std::printf("[indexer] using PostgresIndexStore (tip=%lld)\n", (long long)store_owned->indexed_height());
#else
    std::fprintf(stderr, "specie-indexer: --postgres given but built without SPECIE_INDEXER_POSTGRES\n");
    return 1;
#endif
  } else {
    auto m = std::make_unique<indexer::MemIndexStore>();
    mem = m.get();
    store_owned = std::move(m);
  }
  indexer::IndexStore& store = *store_owned;
  indexer::Indexer ix(client, store, parse_net(chain));

  const std::string snap = (mem && !datadir.empty()) ? (datadir + "/index.dat") : std::string();
  if (!snap.empty() && mem->load(snap))
    std::printf("[indexer] loaded snapshot %s (tip=%lld)\n", snap.c_str(), (long long)store.indexed_height());

  if (serve_port > 0 || electrum_port > 0) {
    std::mutex mtx;
    std::atomic<bool> run{true};
    const int every = poll > 0 ? poll : 5;
    std::thread poller([&] {
      uint64_t consecutive_failures = 0;
      while (run.load()) {
        {
          std::lock_guard<std::mutex> lk(mtx);
          try {
            ix.sync_once();
            ix.sync_mempool();
            if (!snap.empty())
              mem->save(snap);
            consecutive_failures = 0;
          } catch (const std::exception& e) {
            ++consecutive_failures;
            std::fprintf(stderr,
                         "[indexer] poll sync failed (consecutive=%llu): %s\n",
                         (unsigned long long)consecutive_failures,
                         e.what());
          } catch (...) {
            ++consecutive_failures;
            std::fprintf(stderr,
                         "[indexer] poll sync failed (consecutive=%llu): unknown error\n",
                         (unsigned long long)consecutive_failures);
          }
        }
        for (int s = 0; s < every && run.load(); ++s)
          std::this_thread::sleep_for(std::chrono::seconds(1));
      }
    });

    indexer::ElectrumServer electrum(store, mtx, electrum_port);
    std::thread electrum_thread;
    if (electrum_port > 0 && serve_port > 0)
      electrum_thread = std::thread([&] { electrum.run(); });

    int rc = 0;
    if (serve_port > 0) {
      rc = indexer::serve(store, mtx, bind, serve_port);
    } else {
      rc = electrum.run();
    }

    run.store(false);
    electrum.stop();
    if (electrum_thread.joinable())
      electrum_thread.detach();
    poller.join();
    return rc;
  }

  do {
    try {
      ix.sync_once();
      if (!snap.empty())
        mem->save(snap);
    } catch (const std::exception& e) {
      std::fprintf(stderr, "[indexer] sync failed: %s (reporting loaded state)\n", e.what());
    }
    const auto s = store.stats();
    std::printf("[indexer] tip=%lld blocks=%llu txs=%llu coins=%llu utxos=%llu unspent_supply=%llu units\n",
                (long long)s.tip,
                (unsigned long long)s.blocks,
                (unsigned long long)s.txs,
                (unsigned long long)s.coins,
                (unsigned long long)s.utxos,
                (unsigned long long)s.unspent_supply);
    if (!addr.empty()) {
      if (auto a = store.address(addr))
        std::printf("[addr %s] balance=%llu received=%llu coins=%llu utxos=%llu\n",
                    addr.c_str(),
                    (unsigned long long)a->balance,
                    (unsigned long long)a->received,
                    (unsigned long long)a->coin_count,
                    (unsigned long long)a->utxo_count);
      else
        std::printf("[addr %s] not seen\n", addr.c_str());
    }
    if (poll > 0)
      std::this_thread::sleep_for(std::chrono::seconds(poll));
  } while (poll > 0);
  return 0;
}
