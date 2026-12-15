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
#include <chrono>
#include <map>
#include <mutex>
#include <stdexcept>
#include <string>

namespace {

std::map<std::string, std::string> ParseQuery(const std::string& uri) {
  std::map<std::string, std::string> q;
  const auto qpos = uri.find('?');
  if (qpos == std::string::npos)
    return q;
  size_t i = qpos + 1;
  while (i <= uri.size()) {
    const auto amp = uri.find('&', i);
    const std::string kv = uri.substr(i, amp == std::string::npos ? std::string::npos : amp - i);
    const auto eq = kv.find('=');
    if (eq != std::string::npos && eq > 0)
      q[kv.substr(0, eq)] = kv.substr(eq + 1);
    if (amp == std::string::npos)
      break;
    i = amp + 1;
  }
  return q;
}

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
  const std::string uri = req->GetURI();
  const std::string ep = Endpoint(uri);
  const auto q = ParseQuery(uri);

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

  // The hardcoded endpoint-to-method allowlist below is the security boundary:
  // /light can only ever invoke these read-only RPC methods.
  std::string method;
  UniValue params(UniValue::VARR);
  try {
    auto num = [&](const char* k) -> int {
      const auto it = q.find(k);
      if (it == q.end())
        throw std::runtime_error(std::string("missing ?") + k);
      return std::stoi(it->second);
    };
    auto str = [&](const char* k) -> const std::string& {
      const auto it = q.find(k);
      if (it == q.end())
        throw std::runtime_error(std::string("missing ?") + k);
      return it->second;
    };
    if (ep == "blockcount") {
      method = "getblockcount";
    } else if (ep == "bestblockhash") {
      method = "getbestblockhash";
    } else if (ep == "blockhash") {
      method = "getblockhash";
      params.push_back(num("height"));
    } else if (ep == "header") {
      method = "getblockheader";
      params.push_back(str("hash"));
      params.push_back(false);
    } else if (ep == "headers") {
      method = "getblockheadersbytes";
      params.push_back(num("start"));
      params.push_back(num("count"));
    } else if (ep == "aggregate") {
      method = "getaggregatebytes";
      if (uri.find('?') != std::string::npos) {
        const std::string& h = str("hash");
        if (h.empty())
          throw std::runtime_error("empty ?hash");
        params.push_back(h);
      }
    } else if (ep == "membership") {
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
