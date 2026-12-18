// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// HTTP surface for light clients: read-only GET endpoints under /light/ that map onto a fixed set
// of RPC methods (block count, headers, aggregate proof bytes, membership proof).
// Responses carry permissive CORS headers so browser clients can call it directly.
// The expensive endpoints (aggregate, headers, membership) are throttled per client address, with
// a bounded bucket map and amortized pruning so an address-rotating flood cannot grow memory or
// lock time without limit.

#include <rpc/light_serve.hpp>

#include <httprpc.h>
#include <httpserver.h>
#include <netaddress.h>
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <univalue.h>

#include <any>
#include <atomic>
#include <chrono>
#include <limits>
#include <map>
#include <mutex>
#include <optional>
#include <stdexcept>
#include <string>

namespace {

std::atomic<int> g_light_inflight{0};

struct LightInflightGuard {
  bool acquired{false};
  LightInflightGuard() {
    int cur = g_light_inflight.load(std::memory_order_relaxed);
    while (cur < kLightMaxConcurrent) {
      if (g_light_inflight.compare_exchange_weak(cur, cur + 1, std::memory_order_acq_rel)) {
        acquired = true;
        return;
      }
    }
  }
  ~LightInflightGuard() {
    if (acquired)
      g_light_inflight.fetch_sub(1, std::memory_order_acq_rel);
  }
  LightInflightGuard(const LightInflightGuard&) = delete;
  LightInflightGuard& operator=(const LightInflightGuard&) = delete;
};

std::string Endpoint(const std::string& uri) {
  std::string path = uri.substr(0, uri.find('?'));
  static const std::string kPfx = "/light/";
  if (path.rfind(kPfx, 0) == 0)
    path = path.substr(kPfx.size());
  return path;
}

UniValue MakeRpc(const std::string& method, const UniValue& params) {
  UniValue r(UniValue::VOBJ);
  r.pushKV("jsonrpc", "2.0");
  r.pushKV("id", 1);
  r.pushKV("method", method);
  r.pushKV("params", params);
  return r;
}

constexpr auto kLightWindow = std::chrono::seconds{60};

std::mutex g_light_rate_mutex;
struct LightBucket {
  std::chrono::steady_clock::time_point window_start;
  int served;
};
std::map<std::string, LightBucket> g_light_rate;
std::chrono::steady_clock::time_point g_light_last_prune{};

void HTTPReq_Light(const std::any& context, HTTPRequest* req) {
  req->WriteHeader("Access-Control-Allow-Origin", "*");
  req->WriteHeader("Access-Control-Allow-Methods", "GET");
  if (req->GetRequestMethod() != HTTPRequestMethod::GET) {
    req->WriteReply(HTTP_BAD_METHOD, "light: GET only");
    return;
  }
  LightInflightGuard slot;
  if (!slot.acquired) {
    req->WriteHeader("Retry-After", "1");
    req->WriteReply(HTTP_SERVICE_UNAVAILABLE, "light: busy (admin RPC worker slots reserved)");
    return;
  }

  const std::string uri = req->GetURI();
  const std::string ep = Endpoint(uri);
  // Malformed requests are charged too, so the budget counts every request.
  if (ep == "aggregate" || ep == "headers") {
    // Keyed on the direct peer address; X-Forwarded-For is not trusted because any client can set it.
    // Behind a reverse proxy all users share one budget, so rate-limit at the proxy instead.
    const std::string ip = LightRateKey(req->GetPeer());
    if (!LightRateAllowed(ip, kLightAggPerMinute)) {
      req->WriteHeader("Retry-After", "60");
      req->WriteReply(HTTP_SERVICE_UNAVAILABLE, "light: rate limited (8/min per IP for aggregate/headers)");
      return;
    }
  } else if (ep == "membership") {
    const std::string mkey = "m:" + LightRateKey(req->GetPeer());
    if (!LightRateAllowed(mkey, kLightMembershipPerMinute)) {
      req->WriteHeader("Retry-After", "60");
      req->WriteReply(HTTP_SERVICE_UNAVAILABLE, "light: rate limited (per IP for membership)");
      return;
    }
  }

  std::map<std::string, std::string> q;
  std::string qerr;
  if (!LightParseQueryStrict(uri, q, qerr)) {
    req->WriteReply(HTTP_BAD_REQUEST, "light: bad query (" + qerr + ")");
    return;
  }

  // The hardcoded endpoint-to-method allowlist below is the security boundary:
  // /light can only ever invoke these read-only RPC methods.
  std::string method;
  UniValue params(UniValue::VARR);
  try {
    auto require_only = [&](std::initializer_list<const char*> allowed) {
      for (const auto& [k, _] : q) {
        bool ok = false;
        for (const char* a : allowed) {
          if (k == a) {
            ok = true;
            break;
          }
        }
        if (!ok)
          throw std::runtime_error("unexpected query parameter ?" + k);
      }
    };
    auto num = [&](const char* k) -> int {
      const auto it = q.find(k);
      if (it == q.end())
        throw std::runtime_error(std::string("missing ?") + k);
      const auto v = LightParseNonNegInt(it->second);
      if (!v)
        throw std::runtime_error(std::string("invalid integer ?") + k);
      return *v;
    };
    auto str = [&](const char* k) -> const std::string& {
      const auto it = q.find(k);
      if (it == q.end())
        throw std::runtime_error(std::string("missing ?") + k);
      return it->second;
    };
    if (ep == "blockcount") {
      require_only({});
      method = "getblockcount";
    } else if (ep == "bestblockhash") {
      require_only({});
      method = "getbestblockhash";
    } else if (ep == "blockhash") {
      require_only({"height"});
      method = "getblockhash";
      params.push_back(num("height"));
    } else if (ep == "header") {
      require_only({"hash"});
      method = "getblockheader";
      params.push_back(str("hash"));
      params.push_back(false);
    } else if (ep == "headers") {
      require_only({"start", "count"});
      method = "getblockheadersbytes";
      params.push_back(num("start"));
      params.push_back(num("count"));
    } else if (ep == "aggregate") {
      require_only({"hash"});
      method = "getaggregatebytes";
      if (!q.empty()) {
        const std::string& h = str("hash");
        if (h.empty())
          throw std::runtime_error("empty ?hash");
        params.push_back(h);
      }
    } else if (ep == "membership") {
      require_only({"commitment"});
      method = "getmembershipproof";
      params.push_back(str("commitment"));
    } else {
      req->WriteReply(HTTP_NOT_FOUND,
                      "light: endpoints = blockcount | bestblockhash | blockhash?height= | header?hash= | "
                      "headers?start=&count= | aggregate[?hash=] | membership?commitment=");
      return;
    }
  } catch (const std::exception& e) {
    req->WriteReply(HTTP_BAD_REQUEST, std::string("light: bad request (") + e.what() + ")");
    return;
  }

  JSONRPCRequest jreq;
  jreq.context = context;
  jreq.peerAddr = req->GetPeer().ToStringAddrPort();
  jreq.URI = uri;
  HTTPStatusCode status;
  const UniValue reply = ExecuteHTTPRPC(MakeRpc(method, params), jreq, status);
  req->WriteHeader("Content-Type", "application/json");
  if (reply.isNull())
    req->WriteReply(status);
  else
    req->WriteReply(status, reply.write() + "\n");
}

}

// Strict query parser: rejects duplicate keys, percent-encoding, and malformed segments.
bool LightParseQueryStrict(const std::string& uri, std::map<std::string, std::string>& out, std::string& err) {
  out.clear();
  err.clear();
  const auto qpos = uri.find('?');
  if (qpos == std::string::npos)
    return true;
  if (uri.find('?', qpos + 1) != std::string::npos) {
    err = "multiple '?' in URI";
    return false;
  }
  const std::string qs = uri.substr(qpos + 1);
  if (qs.empty())
    return true;
  if (qs.find('%') != std::string::npos) {
    err = "percent-encoding not permitted";
    return false;
  }
  size_t i = 0;
  while (i <= qs.size()) {
    const auto amp = qs.find('&', i);
    const std::string kv = qs.substr(i, amp == std::string::npos ? std::string::npos : amp - i);
    if (kv.empty()) {
      err = "empty query segment";
      return false;
    }
    const auto eq = kv.find('=');
    if (eq == std::string::npos || eq == 0 || kv.find('=', eq + 1) != std::string::npos) {
      err = "malformed query key=value";
      return false;
    }
    const std::string key = kv.substr(0, eq);
    const std::string val = kv.substr(eq + 1);
    if (!out.emplace(key, val).second) {
      err = "duplicate query parameter ?" + key;
      return false;
    }
    if (amp == std::string::npos)
      break;
    i = amp + 1;
  }
  return true;
}

std::optional<int> LightParseNonNegInt(const std::string& s) {
  if (s.empty() || s.size() > 10)
    return std::nullopt;
  if (s.size() > 1 && s[0] == '0')
    return std::nullopt;
  uint64_t v = 0;
  for (unsigned char c : s) {
    if (c < '0' || c > '9')
      return std::nullopt;
    v = v * 10 + static_cast<uint64_t>(c - '0');
    if (v > static_cast<uint64_t>(std::numeric_limits<int>::max()))
      return std::nullopt;
  }
  return static_cast<int>(v);
}

// Returns the rate-limit bucket key for a peer; an IPv6 address maps to its /64 prefix.
std::string LightRateKey(const CNetAddr& peer) {
  if (peer.IsIPv6()) {
    const std::vector<unsigned char> b = peer.GetAddrBytes();
    if (b.size() >= 8) {
      std::string key = "6/64:";
      key.append(reinterpret_cast<const char*>(b.data()), 8);
      return key;
    }
  }
  return peer.ToStringAddr();
}

// Returns true if the key is within its per-minute budget, using the real clock.
bool LightRateAllowed(const std::string& key, int per_minute) {
  return LightRateAllowedAt(key, per_minute, std::chrono::steady_clock::now());
}

// Rate gate with an injected clock; takes a slot in the key's 60 s window or refuses.
bool LightRateAllowedAt(const std::string& key, int per_minute, std::chrono::steady_clock::time_point now) {
  std::lock_guard<std::mutex> lk(g_light_rate_mutex);

  if (now - g_light_last_prune >= kLightWindow) {
    for (auto it = g_light_rate.begin(); it != g_light_rate.end();)
      it = (now - it->second.window_start >= kLightWindow) ? g_light_rate.erase(it) : std::next(it);
    g_light_last_prune = now;
  }

  auto it = g_light_rate.find(key);
  if (it == g_light_rate.end()) {
    // At the bucket cap a new key is served untracked (fails open): availability for new clients
    // is preferred over denying them, and the per-IP budget is a courtesy control.
    if (g_light_rate.size() >= kLightRateMaxBuckets)
      return true;
    LightBucket& nb = g_light_rate[key];
    nb.window_start = now;
    nb.served = 1;
    return true;
  }
  LightBucket& b = it->second;
  if (now - b.window_start >= kLightWindow) {
    b.window_start = now;
    b.served = 0;
  }
  if (b.served >= per_minute)
    return false;
  ++b.served;
  return true;
}

std::size_t LightRateBucketCountForTest() {
  std::lock_guard<std::mutex> lk(g_light_rate_mutex);
  return g_light_rate.size();
}

void LightRateResetForTest() {
  std::lock_guard<std::mutex> lk(g_light_rate_mutex);
  g_light_rate.clear();
  g_light_last_prune = std::chrono::steady_clock::time_point{};
}

// Registers the /light/ HTTP handler.
void RegisterLightServe(const std::any& context) {
  RegisterHTTPHandler("/light/", false, [context](HTTPRequest* req, const std::string&) {
    HTTPReq_Light(context, req);
  });
}
