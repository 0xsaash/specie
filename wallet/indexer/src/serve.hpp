// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Minimal read-only JSON/HTTP API over the index, built on libevent's evhttp.
// Endpoints an explorer UI consumes:
//   GET /stats              -> {tip,blocks,txs,coins,utxos,unspent_supply}
//   GET /tip                -> {height,hash}
//   GET /block/{height}     -> {height,hash,tx_count}
//   GET /tx/{txid}          -> {txid,height,coinbase,nin,nout,fee}
//   GET /tx/{txid}/input-provenance -> per-input creation provenance
//   GET /address/{addr}     -> {address,balance,received,coin_count,utxo_count}
//   GET /mempool            -> the unconfirmed overlay
// The poller thread writes the store under a mutex; each request reads under the same mutex.

#ifndef SPECIE_INDEXER_SERVE_HPP
#define SPECIE_INDEXER_SERVE_HPP

#include <event2/buffer.h>
#include <event2/event.h>
#include <event2/http.h>

#include <cstdio>
#include <mutex>
#include <string>

#include "index_store.hpp"
#include "routes.hpp"

namespace specie::indexer {

struct ServeCtx {
  IndexStore* store;
  std::mutex* mtx;
};

inline void gen_cb(struct evhttp_request* req, void* arg) {
  auto* ctx = static_cast<ServeCtx*>(arg);
  const std::string uri = evhttp_request_get_uri(req) ? evhttp_request_get_uri(req) : "/";
  const std::string path = uri.substr(0, uri.find('?'));
  std::string body;
  {
    std::lock_guard<std::mutex> lk(*ctx->mtx);
    body = route(*ctx->store, path);
  }
  auto* out = evhttp_request_get_output_buffer(req);
  evhttp_add_header(evhttp_request_get_output_headers(req), "Content-Type", "application/json");
  evhttp_add_header(evhttp_request_get_output_headers(req), "Access-Control-Allow-Origin", "*");
  if (body.empty()) {
    evbuffer_add_printf(out, "{\"error\":\"not found\"}");
    evhttp_send_reply(req, 404, "Not Found", out);
    return;
  }
  evbuffer_add(out, body.data(), body.size());
  evhttp_send_reply(req, 200, "OK", out);
}

// Runs the HTTP event loop until exit; returns nonzero if it cannot bind.
inline int serve(IndexStore& store, std::mutex& mtx, const std::string& bind, int port) {
  struct event_base* base = event_base_new();
  if (!base)
    return 1;
  struct evhttp* http = evhttp_new(base);
  if (!http) {
    event_base_free(base);
    return 1;
  }
  ServeCtx ctx{&store, &mtx};
  evhttp_set_gencb(http, gen_cb, &ctx);
  if (evhttp_bind_socket(http, bind.c_str(), uint16_t(port)) != 0) {
    std::fprintf(stderr, "[indexer] could not bind %s:%d\n", bind.c_str(), port);
    evhttp_free(http);
    event_base_free(base);
    return 1;
  }
  std::printf("[indexer] REST API on http://%s:%d  (/stats /tip /block/{h} /tx/{txid} /address/{addr})\n",
              bind.c_str(),
              port);
  event_base_dispatch(base);
  evhttp_free(http);
  event_base_free(base);
  return 0;
}

}

#endif
