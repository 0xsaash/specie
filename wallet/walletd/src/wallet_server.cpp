// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implements the wallet daemon's HTTP JSON-RPC server start and stop.
// Configures the vendored framework arguments (datadir, loopback bind, owner-only cookie file,
// port, thread count), initializes the HTTP server, registers the wallet RPC methods, and
// hands the WalletContext to each request. Stopping interrupts in-flight node I/O first so
// shutdown cannot block behind an unresponsive node.

#include "wallet_server.hpp"

#include "wallet_rpc.hpp"
#include "real_chain_client.hpp"
#include "wallet_log.hpp"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/secure_wipe.h"

#include <chainparamsbase.h>
#include <util/specie_networks.h>
#include <common/args.h>
#include <crypto/hex_base.h>
#include <crypto/hmac_sha256.h>
#include <random.h>
#include <httprpc.h>
#include <httpserver.h>
#include <rpc/server.h>
#include <util/chaintype.h>
#include <util/signalinterrupt.h>

#include <any>
#include <charconv>
#include <unistd.h>
#include <array>
#include <filesystem>
#include <memory>
#include <mutex>
#include <string>
#include <string_view>
#include <vector>

namespace specie::walletd {

namespace {
std::unique_ptr<util::SignalInterrupt> g_interrupt;
std::string g_cookie_path;
std::vector<std::filesystem::path> g_role_cookies;
bool g_started = false;

constexpr std::string_view observer_user = "wallet-observer";
constexpr std::string_view observer_methods = "getinfo,getbalance,gethistory,getpaymentstatus,listpending";

// The HTTP RPC framework accepts a salted verifier in rpcauth and checks the user's allowed methods before dispatch.
HTTPRPCUser issue_role_cookie(const std::filesystem::path& path, std::string_view user, std::string_view methods) {
  std::array<unsigned char, 32> secret;
  wallet::ScopeWipe wipe_secret(secret);
  GetStrongRandBytes(secret);
  auto password = HexStr(secret);
  wallet::ScopeWipe wipe_password(password);

  std::array<unsigned char, 16> salt_bytes;
  GetStrongRandBytes(salt_bytes);
  const auto salt = HexStr(salt_bytes);
  std::array<unsigned char, CHMAC_SHA256::OUTPUT_SIZE> verifier;
  CHMAC_SHA256(reinterpret_cast<const unsigned char*>(salt.data()), salt.size())
      .Write(reinterpret_cast<const unsigned char*>(password.data()), password.size())
      .Finalize(verifier.data());
  const std::string prefix = std::string(user) + ":";
  std::vector<uint8_t> cookie;
  wallet::ScopeWipe wipe_cookie(cookie);
  cookie.reserve(prefix.size() + password.size());
  cookie.insert(cookie.end(), prefix.begin(), prefix.end());
  cookie.insert(cookie.end(), password.begin(), password.end());
  wallet::atomic_write(path.string(), cookie);

  return {prefix + salt + "$" + HexStr(verifier), prefix + std::string(methods)};
}

void remove_role_cookies() {
  for (const auto& path : g_role_cookies)
    ::unlink(path.c_str());
  g_role_cookies.clear();
}

}

std::optional<wallet::DelegatedLimits> parse_delegated_limits(std::string_view value) {
  wallet::DelegatedLimits limits;
  for (auto field : {&limits.per_payment, &limits.per_window, &limits.window_seconds}) {
    const auto end = value.find(',');
    const auto part = value.substr(0, end);
    if (part.empty() || (end == value.npos) != (field == &limits.window_seconds))
      return std::nullopt;
    const auto [p, ec] = std::from_chars(part.data(), part.data() + part.size(), *field);
    if (ec != std::errc{} || p != part.data() + part.size())
      return std::nullopt;
    if (end != value.npos)
      value.remove_prefix(end + 1);
  }
  return limits.valid() ? std::optional{limits} : std::nullopt;
}

bool StartWalletRpcServer(WalletContext& ctx, const WalletServerOptions& opts) {
  if (g_started)
    return true;
  if (opts.delegated_limits && !opts.delegated_limits->valid())
    return false;

  const auto chain = specie::SpecieChainTypeFromString(opts.chaintype);
  if (!chain)
    return false;
  SelectBaseParams(*chain);

  gArgs.ForceSetArg("-datadir", opts.datadir);
  gArgs.ForceSetArg("-rpcbind", opts.bind);
  gArgs.ForceSetArg("-rpcallowip", "127.0.0.1");
  gArgs.ForceSetArg("-rpccookiefile", (std::filesystem::path(opts.datadir) / ".cookie").string());
  g_cookie_path = (std::filesystem::path(opts.datadir) / ".cookie").string();
  gArgs.ForceSetArg("-rpccookieperms", "owner");
  if (opts.port)
    gArgs.ForceSetArg("-rpcport", std::to_string(opts.port));
  if (opts.rpc_threads > 0)
    gArgs.ForceSetArg("-rpcthreads", std::to_string(opts.rpc_threads));

  g_interrupt = std::make_unique<util::SignalInterrupt>();
  if (!InitHTTPServer())
    return false;

  std::vector<HTTPRPCUser> roles;
  auto issue = [&](bool enabled, const char* role, std::string_view user, std::string_view methods) {
    const auto path = std::filesystem::path(opts.datadir) / (std::string(".") + role + ".cookie");
    if (!enabled) {
      ::unlink(path.c_str());
      return;
    }
    g_role_cookies.push_back(path);
    try {
      roles.push_back(issue_role_cookie(path, user, methods));
    } catch (const std::exception& e) {
      throw std::runtime_error(std::string("could not issue the ") + role + " cookie: " + e.what());
    }
  };
  try {
    issue(opts.observer_cookie, "observer", observer_user, observer_methods);
    issue(opts.delegated_limits.has_value(), "delegate", delegated_user, "send,getpaymentstatus");
  } catch (const std::exception& e) {
    wlog(LogLevel::Info, "rpc", e.what());
    remove_role_cookies();
    InterruptHTTPServer();
    StopHTTPServer();
    return false;
  }

  static std::once_flag methods;
  std::call_once(methods, [] { RegisterWalletRpc(tableRPC); });
  SetRPCWarmupStarting();

  std::any context = static_cast<WalletContext*>(&ctx);
  if (!StartHTTPRPC(context, roles)) {
    remove_role_cookies();
    InterruptHTTPServer();
    StopHTTPServer();
    return false;
  }

  ctx.delegated_limits = opts.delegated_limits;
  start_node_io_session();
  StartHTTPServer();
  SetRPCWarmupFinished();
  g_started = true;
  return true;
}

void StopWalletRpcServer() {
  if (!g_started)
    return;
  request_node_io_shutdown();
  InterruptHTTPRPC();
  InterruptHTTPServer();
  StopHTTPRPC();
  StopHTTPServer();
  remove_role_cookies();
  if (!g_cookie_path.empty()) {
    std::error_code ec;
    std::filesystem::remove(g_cookie_path, ec);
  }
  g_interrupt.reset();
  g_started = false;
}

}
