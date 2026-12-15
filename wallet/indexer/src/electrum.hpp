// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Electrum-protocol server over the indexer, for btc-rpc-explorer address pages.
// Speaks newline-delimited JSON-RPC 2.0 over a raw TCP socket (BTCEXP_ADDRESS_API=electrumx).
// It builds no new index: it maps the Electrum scripthash back to a Specie owner Word and
// answers from the existing index store.
//
// scripthash = reverse_bytes(sha256(owner_word_48_bytes)), lowercase hex (Electrum LE convention).
// The explorer treats the raw 48-byte owner Word as the scriptPubKey, so both sides hash the
// same bytes. Amounts are base units (1 coin = 1e6).

#ifndef SPECIE_INDEXER_ELECTRUM_HPP
#define SPECIE_INDEXER_ELECTRUM_HPP

#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>

#include <atomic>
#include <cstdint>
#include <cstdio>
#include <map>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

#include <univalue.h>

#include "specie/wallet/sha256.h"
#include "index_store.hpp"

namespace specie::indexer {

// Returns the Electrum scripthash of an owner: reversed sha256 as lowercase hex.
inline std::string owner_scripthash(const OwnerRoot& owner) {
  auto h = specie::wallet::sha256(owner.data(), owner.size());
  std::array<uint8_t, 32> r;
  for (int i = 0; i < 32; ++i)
    r[i] = h[31 - i];
  return tohex(r);
}

// Serves Electrum JSON-RPC requests from an IndexStore, with a bounded number of connections.
class ElectrumServer {
  IndexStore& store_;
  std::mutex& mtx_;
  int port_;
  std::atomic<bool> run_{true};
  static constexpr int MAX_CONNS = 64;
  std::atomic<int> active_conns_{0};

  std::mutex cache_mtx_;
  std::map<std::string, OwnerRoot> sh2owner_;
  int64_t cache_tip_ = -2;
  uint64_t cache_mver_ = 0;

  void refresh_cache() {
    int64_t tip;
    uint64_t mver;
    std::vector<OwnerRoot> owners;
    {
      std::lock_guard<std::mutex> lk(mtx_);
      tip = store_.indexed_height();
      mver = store_.mempool_version();
      {
        std::lock_guard<std::mutex> ck(cache_mtx_);
        if (tip == cache_tip_ && mver == cache_mver_)
          return;
      }
      owners = store_.distinct_owners();
      const auto mo = store_.mempool_owners();
      owners.insert(owners.end(), mo.begin(), mo.end());
    }
    std::map<std::string, OwnerRoot> m;
    for (const auto& o : owners)
      m[owner_scripthash(o)] = o;
    std::lock_guard<std::mutex> ck(cache_mtx_);
    sh2owner_.swap(m);
    cache_tip_ = tip;
    cache_mver_ = mver;
  }
  bool owner_for(const std::string& sh, OwnerRoot& out) {
    refresh_cache();
    std::lock_guard<std::mutex> ck(cache_mtx_);
    auto it = sh2owner_.find(sh);
    if (it == sh2owner_.end())
      return false;
    out = it->second;
    return true;
  }

  static std::string sh_param(const UniValue& params) {
    return (params.isArray() && params.size() > 0 && params[0].isStr()) ? params[0].get_str() : "";
  }

  std::string handle(const std::string& line) {
    UniValue req;
    if (!req.read(line) || !req.isObject())
      return "";
    const UniValue id = req.exists("id") ? req["id"] : UniValue(UniValue::VNULL);
    const std::string method = req.exists("method") && req["method"].isStr() ? req["method"].get_str() : "";
    const UniValue& params = req["params"];

    UniValue result(UniValue::VNULL);
    bool known = true;
    if (method == "server.version") {
      result.setArray();
      result.push_back(UniValue("SpecieElectrum 0.1"));
      result.push_back(UniValue("1.4"));
    } else if (method == "server.ping") {
      result = UniValue(UniValue::VNULL);
    } else if (method == "server.banner") {
      result = UniValue("Specie indexer — Electrum interface");
    } else if (method == "server.donation_address") {
      result = UniValue("");
    } else if (method == "server.features") {
      result.setObject();
    } else if (method == "blockchain.headers.subscribe") {
      int64_t tip;
      std::string hash;
      {
        std::lock_guard<std::mutex> lk(mtx_);
        tip = store_.indexed_height();
        if (tip >= 0)
          if (auto b = store_.block(uint64_t(tip)))
            hash = tohex(b->hash);
      }
      result.setObject();
      result.pushKV("height", int64_t(tip < 0 ? 0 : tip));
      result.pushKV("hex", hash);
    } else if (method == "blockchain.scripthash.get_balance") {
      OwnerRoot o{};
      int64_t conf = 0, unconf = 0;
      if (owner_for(sh_param(params), o)) {
        std::lock_guard<std::mutex> lk(mtx_);
        conf = int64_t(store_.balance_for_owner(o));
        unconf = store_.unconfirmed_for_owner(o);
      }
      result.setObject();
      result.pushKV("confirmed", conf);
      result.pushKV("unconfirmed", unconf);
    } else if (method == "blockchain.scripthash.get_history") {
      result.setArray();
      OwnerRoot o{};
      if (owner_for(sh_param(params), o)) {
        std::vector<std::pair<Hash, uint64_t>> h;
        {
          std::lock_guard<std::mutex> lk(mtx_);
          h = store_.history_for_owner(o);
        }
        for (const auto& e : h) {
          UniValue x(UniValue::VOBJ);
          x.pushKV("tx_hash", tohex(e.first));
          x.pushKV("height", int64_t(e.second));
          result.push_back(x);
        }
      }
    } else if (method == "blockchain.scripthash.listunspent") {
      result.setArray();
      OwnerRoot o{};
      if (owner_for(sh_param(params), o)) {
        std::vector<Utxo> u;
        {
          std::lock_guard<std::mutex> lk(mtx_);
          u = store_.unspent_for_owner(o);
        }
        for (const auto& e : u) {
          UniValue x(UniValue::VOBJ);
          x.pushKV("tx_hash", tohex(e.tx_hash));
          x.pushKV("tx_pos", int64_t(e.tx_pos));
          x.pushKV("height", e.height);
          x.pushKV("value", int64_t(e.value));
          result.push_back(x);
        }
      }
    } else {
      known = false;
    }

    UniValue resp(UniValue::VOBJ);
    resp.pushKV("jsonrpc", "2.0");
    resp.pushKV("id", id);
    if (known) {
      resp.pushKV("result", result);
    } else {
      UniValue err(UniValue::VOBJ);
      err.pushKV("code", -32601);
      err.pushKV("message", "method not found: " + method);
      resp.pushKV("error", err);
    }
    return resp.write();
  }

  void serve_conn(int fd) {
    struct timeval tv{};
    tv.tv_sec = 30;
    tv.tv_usec = 0;
    ::setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
    static constexpr size_t MAX_LINE = 1u << 20;
    std::string buf;
    char tmp[4096];
    while (run_.load()) {
      ssize_t n = ::recv(fd, tmp, sizeof(tmp), 0);
      if (n <= 0)
        break;
      buf.append(tmp, size_t(n));
      if (buf.size() > MAX_LINE)
        break;
      size_t pos;
      while ((pos = buf.find('\n')) != std::string::npos) {
        std::string line = buf.substr(0, pos);
        buf.erase(0, pos + 1);
        if (line.empty())
          continue;
        std::string out = handle(line);
        if (!out.empty()) {
          out += "\n";
          ::send(fd, out.data(), out.size(), 0);
        }
      }
    }
    ::close(fd);
  }

public:
  ElectrumServer(IndexStore& s, std::mutex& m, int port) : store_(s), mtx_(m), port_(port) {}
  void stop() {
    run_.store(false);
    while (active_conns_.load() > 0)
      std::this_thread::sleep_for(std::chrono::milliseconds(10));
  }

  int run() {
    int srv = ::socket(AF_INET, SOCK_STREAM, 0);
    if (srv < 0)
      return 1;
    int yes = 1;
    ::setsockopt(srv, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof(yes));
    sockaddr_in addr{};
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.sin_port = htons(uint16_t(port_));
    if (::bind(srv, reinterpret_cast<sockaddr*>(&addr), sizeof(addr)) != 0) {
      std::fprintf(stderr, "[electrum] bind 127.0.0.1:%d failed\n", port_);
      ::close(srv);
      return 1;
    }
    ::listen(srv, 16);
    std::printf("[electrum] listening on tcp://127.0.0.1:%d "
                "(blockchain.scripthash.get_history / get_balance / listunspent)\n",
                port_);
    while (run_.load()) {
      int fd = ::accept(srv, nullptr, nullptr);
      if (fd < 0) {
        if (!run_.load())
          break;
        continue;
      }
      if (active_conns_.load() >= MAX_CONNS) {
        ::close(fd);
        continue;
      }
      active_conns_.fetch_add(1);
      std::thread([this, fd] {
        serve_conn(fd);
        active_conns_.fetch_sub(1);
      }).detach();
    }
    ::close(srv);
    return 0;
  }
};

}

#endif
