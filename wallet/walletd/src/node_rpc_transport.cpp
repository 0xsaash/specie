// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Cookie-authenticated node RPC transport, deadlines, and cooperative cancellation.
#include <event2/buffer.h>
#include <event2/event.h>
#include <event2/http.h>
#include <atomic>
#include <chrono>
#include <fstream>
#include "wallet_log.hpp"
#include "real_chain_client.hpp"
#include <univalue.h>
#include <stdexcept>
#include <iterator>

namespace specie::walletd {
namespace {
std::string base64(const std::string& in) {
  static const char* T = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  std::string out;
  int val = 0, bits = -6;
  for (unsigned char c : in) {
    val = (val << 8) + c;
    bits += 8;
    while (bits >= 0) {
      out.push_back(T[(val >> bits) & 0x3f]);
      bits -= 6;
    }
  }
  if (bits > -6)
    out.push_back(T[((val << 8) >> (bits + 8)) & 0x3f]);
  while (out.size() % 4)
    out.push_back('=');
  return out;
}

std::string read_file(const std::string& p) {
  std::ifstream f(p, std::ios::binary);
  return std::string((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}

std::atomic<bool> g_node_io_abort{false};
std::atomic<bool> g_node_io_shutdown{false};
std::atomic<int> g_call_timeout_s{15};
inline bool node_io_stop_requested() {
  return g_node_io_abort.load() || g_node_io_shutdown.load();
}

struct Resp {
  int code = 0;
  std::string body;
  bool timed_out = false;
  bool aborted = false;
};
struct LoopCtl {
  event_base* base;
  Resp* r;
};
void on_resp(evhttp_request* req, void* arg) {
  auto* c = static_cast<LoopCtl*>(arg);
  Resp* r = c->r;
  if (req) {
    r->code = evhttp_request_get_response_code(req);
    evbuffer* buf = evhttp_request_get_input_buffer(req);
    const size_t n = evbuffer_get_length(buf);
    r->body.resize(n);
    if (n)
      evbuffer_remove(buf, r->body.data(), n);
  } else {
    r->code = -1;
  }
  event_base_loopbreak(c->base);
}
void on_deadline(evutil_socket_t, short, void* arg) {
  auto* c = static_cast<LoopCtl*>(arg);
  c->r->timed_out = true;
  event_base_loopbreak(c->base);
}
void on_abort_poll(evutil_socket_t, short, void* arg) {
  auto* c = static_cast<LoopCtl*>(arg);
  if (!node_io_stop_requested())
    return;
  c->r->aborted = true;
  event_base_loopbreak(c->base);
}

Resp http_post(const std::string& host, int port, const std::string& auth_b64, const std::string& body, int timeout_s) {
  Resp r;
  event_base* base = event_base_new();
  LoopCtl ctl{base, &r};
  evhttp_connection* conn = evhttp_connection_base_new(base, nullptr, host.c_str(), static_cast<uint16_t>(port));
  evhttp_connection_set_timeout(conn, timeout_s);
  evhttp_connection_set_max_body_size(conn, NODE_RESPONSE_MAX_BYTES);
  event* deadline = evtimer_new(base, on_deadline, &ctl);
  {
    timeval tv{};
    tv.tv_sec = timeout_s;
    evtimer_add(deadline, &tv);
  }
  event* abort_poll = event_new(base, -1, EV_PERSIST, on_abort_poll, &ctl);
  {
    timeval tv{};
    tv.tv_usec = 200000;
    event_add(abort_poll, &tv);
  }
  evhttp_request* req = evhttp_request_new(on_resp, &ctl);
  auto* oh = evhttp_request_get_output_headers(req);
  evhttp_add_header(oh, "Host", host.c_str());
  evhttp_add_header(oh, "Authorization", ("Basic " + auth_b64).c_str());
  evhttp_add_header(oh, "Content-Type", "application/json");
  evhttp_add_header(oh, "Connection", "close");
  evbuffer* ob = evhttp_request_get_output_buffer(req);
  evbuffer_add(ob, body.data(), body.size());
  evhttp_make_request(conn, req, EVHTTP_REQ_POST, "/");
  event_base_dispatch(base);
  event_free(deadline);
  event_free(abort_poll);
  evhttp_connection_free(conn);
  event_base_free(base);
  return r;
}

}

void request_node_io_abort() {
  g_node_io_abort = true;
}
void clear_node_io_abort() {
  g_node_io_abort = false;
}
bool node_io_abort_requested() {
  return node_io_stop_requested();
}
void start_node_io_session() {
  g_node_io_shutdown = false;
  clear_node_io_abort();
}
void request_node_io_shutdown() {
  g_node_io_shutdown = true;
}
void set_node_call_timeout_s(int seconds) {
  g_call_timeout_s = seconds < 1 ? 1 : seconds;
}

UniValue RealChainClient::rpc_call(const std::string& method, const std::string& params_json, int timeout_s) {
  if (timeout_s < 0)
    timeout_s = g_call_timeout_s.load();
  const auto t0 = std::chrono::steady_clock::now();
  auto ms = [&] {
    return std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
  };
  auto fail = [&](const std::string& why) {
    wlog(LogLevel::Debug, "node", "-> " + method + " FAIL (" + std::to_string(ms()) + "ms): " + why);
    return std::runtime_error("RealChainClient: " + why);
  };
  if (node_io_stop_requested())
    throw fail("node I/O aborted (walletlock or shutdown requested) before " + method);
  const std::string cookie = read_file(cookie_path_);
  if (cookie.empty())
    throw fail("cookie not found at " + cookie_path_);
  const std::string body = R"({"jsonrpc":"2.0","id":1,"method":")" + method + R"(","params":)" + params_json + "}";
  const Resp r = http_post(host_, port_, base64(cookie), body, timeout_s);
  if (r.aborted)
    throw fail("node I/O aborted (walletlock or shutdown requested) during " + method);
  if (r.timed_out)
    throw fail("no complete response within the " + std::to_string(timeout_s) + "s TOTAL deadline for " + method +
               " (node hung or slow-dripping)");
  if (r.code == 401)
    throw fail("401 (bad cookie) for " + method);
  if (r.code != 200)
    throw fail("HTTP " + std::to_string(r.code) + " for " + method);
  UniValue resp;
  if (!resp.read(r.body))
    throw fail("malformed JSON response for " + method);
  const UniValue& err = resp["error"];
  if (!err.isNull()) {
    std::string emsg = err.isObject() && err.exists("message") ? err["message"].get_str() : err.write();
    throw fail("RPC error in " + method + ": " + emsg);
  }
  wlog(LogLevel::Debug, "node", "-> " + method + " ok (" + std::to_string(ms()) + "ms)");
  return resp["result"];
}
}
