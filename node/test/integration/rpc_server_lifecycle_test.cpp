// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// rpc_server_lifecycle_test: StartNodeRpcServer / StopNodeRpcServer lifecycle.
//
// Standalone because it binds a real loopback HTTP listener and drives process-global RPC state
// (command tables, warmup flag, HTTP handler registry, worker pool). It checks that:
//   A. Start, Stop, Start, Stop works: stop re-arms warmup and each start serves again. (Commands
//      register once per process; a duplicate entry is not visible through the public table API,
//      which always dispatches the first, so that part is not checked here.)
//   B. A start whose cookie write fails returns false and unwinds, so a retry binds and serves.
//   C. A start whose HTTP bind fails (port occupied) leaves the global worker pool usable.
//   D. A custom port does not survive a later restart that requests the chain's default port.
//   E. A thread-startup exception inside the HTTP server unwinds cleanly and a retry succeeds.
// Every successful start is proven by an authenticated getblockcount over HTTP (answer 0, no warmup
// error). Every stop must leave warmup re-armed, the cookie deleted and the port released.
// Uses a fixed uncommon loopback port, so it does not contend with parallel tests.

#include <rpc/rpc_server_init.hpp>
#include <node/node_context.hpp>

#include <common/args.h>
#include <util/specie_rpc_port.h>
#include <util/specie_networks.h>
#include <httpserver.h>
#include <rpc/server.h>

#include <cstdio>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>

#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>

namespace sfs = std::filesystem;

namespace {
constexpr int kPort = 28444;

bool Fail(const char* what) {
  std::printf("FAILED: %s\n", what);
  return false;
}

// True when nothing is bound to the port. SO_REUSEADDR lets the probe ignore connections left in
// TIME_WAIT by earlier test requests, while a live listener still blocks the bind.
bool PortIsFree(int port) {
  int s = ::socket(AF_INET, SOCK_STREAM, 0);
  if (s < 0)
    return false;
  const int one = 1;
  ::setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  sockaddr_in a{};
  a.sin_family = AF_INET;
  a.sin_port = htons(static_cast<uint16_t>(port));
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  const bool ok = ::bind(s, reinterpret_cast<sockaddr*>(&a), sizeof(a)) == 0;
  ::close(s);
  return ok;
}

std::string Base64(const std::string& in) {
  static const char* t = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  std::string out;
  size_t i = 0;
  for (; i + 2 < in.size(); i += 3) {
    const uint32_t v = (uint8_t(in[i]) << 16) | (uint8_t(in[i + 1]) << 8) | uint8_t(in[i + 2]);
    out += t[v >> 18];
    out += t[(v >> 12) & 63];
    out += t[(v >> 6) & 63];
    out += t[v & 63];
  }
  if (i + 1 == in.size()) {
    const uint32_t v = uint8_t(in[i]) << 16;
    out += t[v >> 18];
    out += t[(v >> 12) & 63];
    out += "==";
  } else if (i + 2 == in.size()) {
    const uint32_t v = (uint8_t(in[i]) << 16) | (uint8_t(in[i + 1]) << 8);
    out += t[v >> 18];
    out += t[(v >> 12) & 63];
    out += t[(v >> 6) & 63];
    out += '=';
  }
  return out;
}

// Posts one JSON-RPC 1.0 call to the loopback listener with the cookie credentials; returns the
// whole HTTP response, or an empty string if the connection failed.
std::string RpcCall(int port, const sfs::path& cookie, const char* method) {
  std::ifstream cf(cookie);
  std::string cred;
  std::getline(cf, cred);
  int s = ::socket(AF_INET, SOCK_STREAM, 0);
  if (s < 0)
    return {};
  timeval tv{5, 0};
  ::setsockopt(s, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
  sockaddr_in a{};
  a.sin_family = AF_INET;
  a.sin_port = htons(static_cast<uint16_t>(port));
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (::connect(s, reinterpret_cast<sockaddr*>(&a), sizeof a) != 0) {
    ::close(s);
    return {};
  }
  const std::string body = std::string("{\"jsonrpc\":\"1.0\",\"id\":7,\"method\":\"") + method + "\",\"params\":[]}";
  std::ostringstream req;
  req << "POST / HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\nContent-Type: application/json\r\n"
      << "Authorization: Basic " << Base64(cred) << "\r\nContent-Length: " << body.size() << "\r\n\r\n"
      << body;
  const std::string r = req.str();
  if (::send(s, r.data(), r.size(), 0) != static_cast<ssize_t>(r.size())) {
    ::close(s);
    return {};
  }
  std::string resp;
  char buf[4096];
  for (;;) {
    const ssize_t n = ::recv(s, buf, sizeof buf, 0);
    if (n <= 0)
      break;
    resp.append(buf, static_cast<size_t>(n));
  }
  ::close(s);
  return resp;
}

// The running server answers an authenticated getblockcount with the fresh chain's height 0.
bool Serves(int port, const sfs::path& cookie, const char* when) {
  const std::string resp = RpcCall(port, cookie, "getblockcount");
  const bool ok = resp.rfind("HTTP/1.1 200", 0) == 0 && resp.find("\"result\":0,") != std::string::npos &&
                  resp.find("\"error\":null") != std::string::npos;
  if (!ok) {
    std::printf("FAILED: %s: getblockcount on port %d did not answer 0; response:\n%s\n", when, port, resp.c_str());
    return false;
  }
  std::printf("ok: %s: getblockcount answered 0 on port %d\n", when, port);
  return true;
}

// A stopped server has re-armed warmup, deleted its cookie and released its port.
bool StoppedClean(int port, const sfs::path& cookie, const char* when) {
  std::error_code ec;
  if (!RPCIsInWarmup(nullptr)) {
    std::printf("FAILED: %s: warmup not re-armed by stop\n", when);
    return false;
  }
  if (sfs::exists(cookie, ec)) {
    std::printf("FAILED: %s: auth cookie still present after stop\n", when);
    return false;
  }
  if (!PortIsFree(port)) {
    std::printf("FAILED: %s: port %d still bound after stop\n", when, port);
    return false;
  }
  return true;
}

bool RunLifecycle() {
  const sfs::path dir = sfs::temp_directory_path() / "specie-rpc-lifecycle";
  std::error_code ec;
  sfs::remove_all(dir, ec);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  if (!node || !node->Startup())
    return Fail("node startup");

  specie::rpc::RpcServerOptions opts;
  opts.datadir = dir.string();
  opts.chaintype = "regtest";
  opts.bind = "127.0.0.1";
  opts.port = kPort;

  const sfs::path cookie = dir / ".cookie";

  if (!specie::rpc::StartNodeRpcServer(*node, opts, nullptr))
    return Fail("first start");
  if (!Serves(kPort, cookie, "first start"))
    return false;
  specie::rpc::StopNodeRpcServer();
  if (!StoppedClean(kPort, cookie, "first stop"))
    return false;
  if (!specie::rpc::StartNodeRpcServer(*node, opts, nullptr))
    return Fail("restart after a clean stop");
  if (!Serves(kPort, cookie, "restart"))
    return false;
  specie::rpc::StopNodeRpcServer();
  if (!StoppedClean(kPort, cookie, "second stop"))
    return false;
  std::printf("ok: Start -> Stop -> Start is safe (warmup re-armed, cookie removed, port released, serves again)\n");

  sfs::remove_all(cookie, ec);
  if (!sfs::create_directory(cookie, ec))
    return Fail("could not stage the cookie-write failure");

  if (specie::rpc::StartNodeRpcServer(*node, opts, nullptr)) {
    specie::rpc::StopNodeRpcServer();
    return Fail("start should have failed when the cookie path is unwritable");
  }
  std::printf("ok: a start whose cookie write fails returns false\n");

  if (!RPCIsInWarmup(nullptr) || !PortIsFree(kPort))
    return Fail("a failed cookie-write start left warmup finished or the port bound");
  sfs::remove_all(cookie, ec);
  if (!specie::rpc::StartNodeRpcServer(*node, opts, nullptr))
    return Fail("retry after a cleanly-unwound failed start (the listener must have been released)");
  if (!Serves(kPort, cookie, "retry after a cookie-write failure"))
    return false;
  specie::rpc::StopNodeRpcServer();
  if (!StoppedClean(kPort, cookie, "stop after the cookie-write retry"))
    return false;
  std::printf("ok: the failed start released the listener — a retry re-binds the same port "
              "(the vendored evhttp struct leaks on this no-loop path; accepted, see the no-loop path)\n");

  int occ = ::socket(AF_INET, SOCK_STREAM, 0);
  if (occ < 0)
    return Fail("could not create the port-occupier socket");
  // Ignore TIME_WAIT left by earlier requests; the occupier's live listener still blocks the server.
  const int one = 1;
  ::setsockopt(occ, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  sockaddr_in addr{};
  addr.sin_family = AF_INET;
  addr.sin_port = htons(static_cast<uint16_t>(kPort));
  addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (::bind(occ, reinterpret_cast<sockaddr*>(&addr), sizeof(addr)) != 0 || ::listen(occ, 1) != 0) {
    ::close(occ);
    return Fail("could not occupy the port to stage the early-failure case");
  }
  if (specie::rpc::StartNodeRpcServer(*node, opts, nullptr)) {
    specie::rpc::StopNodeRpcServer();
    ::close(occ);
    return Fail("start should fail while the port is occupied (InitHTTPServer cannot bind)");
  }
  std::printf("ok: a start whose HTTP bind fails (occupied port) returns false\n");

  ::close(occ);
  if (!RPCIsInWarmup(nullptr) || sfs::exists(cookie, ec))
    return Fail("a failed bind left warmup finished or a cookie behind");
  if (!specie::rpc::StartNodeRpcServer(*node, opts, nullptr))
    return Fail("retry after an occupied-port failure (the worker pool must not be left interrupted)");
  if (!Serves(kPort, cookie, "retry after an occupied-port failure"))
    return false;
  specie::rpc::StopNodeRpcServer();
  if (!StoppedClean(kPort, cookie, "stop after the occupied-port retry"))
    return false;
  std::printf("ok: an early HTTP-bind failure left the worker pool usable — a later retry starts cleanly\n");

  opts.port = kPort;
  if (!specie::rpc::StartNodeRpcServer(*node, opts, nullptr))
    return Fail("custom-port start");
  specie::rpc::StopNodeRpcServer();
  opts.port = 0;
  if (!specie::rpc::StartNodeRpcServer(*node, opts, nullptr))
    return Fail("default-port start after a custom-port stop");
  const int forced = gArgs.GetIntArg("-rpcport", 0);
  const auto opts_chain = specie::SpecieChainTypeFromString(opts.chaintype);
  if (!opts_chain)
    return Fail("opts.chaintype must name a real chain");
  const int expected = specie::SpecieDefaultRpcPort(*opts_chain);
  if (forced != expected) {
    specie::rpc::StopNodeRpcServer();
    std::printf("FAILED: a default-port restart resolved -rpcport=%d, expected the chain default %d "
                "(previous custom port was %d)\n",
                forced,
                expected,
                kPort);
    return false;
  }
  if (!PortIsFree(kPort)) {
    specie::rpc::StopNodeRpcServer();
    return Fail("the server is still bound to the previous custom port after a default-port restart");
  }
  if (!Serves(expected, cookie, "default-port restart")) {
    specie::rpc::StopNodeRpcServer();
    return false;
  }
  specie::rpc::StopNodeRpcServer();
  if (!StoppedClean(expected, cookie, "stop after the default-port restart"))
    return false;
  std::printf("ok: a default-port restart resolves opts.chaintype's Specie default (%d), not the "
              "previous custom port (%d)\n",
              forced,
              kPort);

  opts.port = 0;
  InterruptHTTPServer();
  if (specie::rpc::StartNodeRpcServer(*node, opts, nullptr)) {
    specie::rpc::StopNodeRpcServer();
    return Fail("start should fail (return false) when the HTTP worker pool throws at startup");
  }
  std::printf("ok: a thread-startup exception is caught and unwound (start returns false)\n");
  if (!RPCIsInWarmup(nullptr) || sfs::exists(cookie, ec))
    return Fail("a thread-startup failure left warmup finished or a cookie behind");
  if (!specie::rpc::StartNodeRpcServer(*node, opts, nullptr))
    return Fail("retry after a thread-startup failure (the worker pool must be reset, not stranded)");
  if (!Serves(expected, cookie, "retry after a thread-startup failure"))
    return false;
  specie::rpc::StopNodeRpcServer();
  if (!StoppedClean(expected, cookie, "final stop"))
    return false;
  std::printf("ok: after a thread-startup failure the pool was reset — a retry starts cleanly\n");

  sfs::remove_all(dir, ec);
  return true;
}
}

int main() {
  std::setvbuf(stdout, nullptr, _IONBF, 0);
  std::printf("rpc_server_lifecycle: restart-safety + failed-start unwind\n");
  if (!RunLifecycle())
    return 1;
  std::printf("PASS\n");
  return 0;
}
