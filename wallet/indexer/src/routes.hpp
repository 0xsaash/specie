// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Read-only query router mapping a URL path to a JSON body.
// It does not depend on any HTTP library, so it can be unit-tested directly; serve.hpp wraps it
// with libevent's evhttp. route() returns an empty string when the path has no match (404).
// Ids in paths are validated as hex before lookup, so malformed input is a 404, not a lookup.

#ifndef SPECIE_INDEXER_ROUTES_HPP
#define SPECIE_INDEXER_ROUTES_HPP

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>

#include "index_store.hpp"

namespace specie::indexer {

// Returns s as a JSON string literal, escaping quotes, backslashes and control characters.
inline std::string jstr(const std::string& s) {
  std::string out = "\"";
  for (unsigned char c : s) {
    switch (c) {
    case '"':
      out += "\\\"";
      break;
    case '\\':
      out += "\\\\";
      break;
    case '\b':
      out += "\\b";
      break;
    case '\f':
      out += "\\f";
      break;
    case '\n':
      out += "\\n";
      break;
    case '\r':
      out += "\\r";
      break;
    case '\t':
      out += "\\t";
      break;
    default:
      if (c < 0x20) {
        char u[8];
        std::snprintf(u, sizeof(u), "\\u%04x", c);
        out += u;
      } else
        out += char(c);
    }
  }
  out += "\"";
  return out;
}

// Maps a request path to its JSON body from the store, or "" if the path is unknown.
inline std::string route(IndexStore& st, const std::string& path) {
  if (path == "/" || path == "/stats") {
    const auto s = st.stats();
    return "{\"tip\":" + std::to_string(s.tip) + ",\"blocks\":" + std::to_string(s.blocks) +
           ",\"txs\":" + std::to_string(s.txs) + ",\"coins\":" + std::to_string(s.coins) +
           ",\"utxos\":" + std::to_string(s.utxos) + ",\"unspent_supply\":" + std::to_string(s.unspent_supply) + "}";
  }
  if (path == "/tip") {
    const auto s = st.stats();
    std::string h;
    if (s.tip >= 0)
      if (auto b = st.block(uint64_t(s.tip)))
        h = tohex(b->hash);
    return "{\"height\":" + std::to_string(s.tip) + ",\"hash\":" + jstr(h) + "}";
  }
  if (path == "/mempool") {
    const auto ids = st.mempool_txids();
    std::string out = "{\"count\":" + std::to_string(ids.size()) + ",\"txids\":[";
    for (size_t i = 0; i < ids.size(); ++i) {
      if (i)
        out += ",";
      out += jstr(tohex(ids[i]));
    }
    return out + "]}";
  }
  auto starts = [&](const char* p) { return path.rfind(p, 0) == 0; };
  // Strict hex decode: a lenient parser would turn garbage into a valid-looking zero id lookup.
  auto decode96 = [](const std::string& hx, Hash& out) -> bool {
    if (hx.size() != 96)
      return false;
    auto nib = [](char c) -> int {
      if (c >= '0' && c <= '9')
        return c - '0';
      if (c >= 'a' && c <= 'f')
        return c - 'a' + 10;
      if (c >= 'A' && c <= 'F')
        return c - 'A' + 10;
      return -1;
    };
    for (size_t i = 0; i < 48; ++i) {
      const int hi = nib(hx[i * 2]), lo = nib(hx[i * 2 + 1]);
      if (hi < 0 || lo < 0)
        return false;
      out[i] = uint8_t((hi << 4) | lo);
    }
    return true;
  };
  if (starts("/block/")) {
    const uint64_t h = std::strtoull(path.c_str() + 7, nullptr, 10);
    auto b = st.block(h);
    if (!b)
      return "";
    return "{\"height\":" + std::to_string(b->height) + ",\"hash\":" + jstr(tohex(b->hash)) +
           ",\"tx_count\":" + std::to_string(b->tx_count) + "}";
  }
  if (starts("/tx/") && path.size() == 4 + 96 + 17 && path.compare(4 + 96, 17, "/input-provenance") == 0) {
    const std::string hx = path.substr(4, 96);
    Hash t{};
    if (!decode96(hx, t))
      return "";
    const auto vin = st.inputs_for_tx(t);
    std::string out = "{\"txid\":" + jstr(hx) + ",\"vin\":[";
    for (size_t i = 0; i < vin.size(); ++i) {
      if (i)
        out += ",";
      out += "{\"amount\":" + std::to_string(vin[i].amount) + ",\"owner\":" + jstr(tohex(vin[i].owner)) +
             ",\"created_height\":" + std::to_string(vin[i].created_height) +
             ",\"created_time\":" + std::to_string(vin[i].created_time) +
             ",\"coinbase\":" + (vin[i].coinbase ? "true" : "false") + "}";
    }
    return out + "]}";
  }
  if (starts("/tx/")) {
    const std::string hx = path.substr(4);
    Hash t{};
    if (!decode96(hx, t))
      return "";
    auto x = st.tx(t);
    if (!x)
      return "";
    return "{\"txid\":" + jstr(tohex(x->txid)) + ",\"height\":" + std::to_string(x->height) +
           ",\"coinbase\":" + (x->coinbase ? "true" : "false") + ",\"nin\":" + std::to_string(x->nin) +
           ",\"nout\":" + std::to_string(x->nout) + ",\"fee\":" + std::to_string(x->fee) + "}";
  }
  if (starts("/address/")) {
    const std::string a = path.substr(9);
    auto s = st.address(a);
    if (!s)
      return "{\"address\":" + jstr(a) + ",\"balance\":0,\"received\":0,\"coin_count\":0,\"utxo_count\":0}";
    return "{\"address\":" + jstr(s->address) + ",\"balance\":" + std::to_string(s->balance) +
           ",\"received\":" + std::to_string(s->received) + ",\"coin_count\":" + std::to_string(s->coin_count) +
           ",\"utxo_count\":" + std::to_string(s->utxo_count) + "}";
  }
  return "";
}

}

#endif
