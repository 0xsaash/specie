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
std::filesystem::path g_observer_path;
bool g_started = false;

constexpr std::string_view observer_user = "wallet-observer";
constexpr std::string_view observer_methods =
    "getinfo,getbalance,gethistory,getpaymentstatus,listpending,previewrecoverysweep";

// The HTTP RPC framework accepts a salted verifier in rpcauth and checks the user's allowed methods before dispatch.
HTTPRPCUser configure_observer(const std::filesystem::path& path) {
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
  const std::string prefix = std::string(observer_user) + ":";
  std::vector<uint8_t> cookie;
  wallet::ScopeWipe wipe_cookie(cookie);
  cookie.reserve(prefix.size() + password.size());
  cookie.insert(cookie.end(), prefix.begin(), prefix.end());
  cookie.insert(cookie.end(), password.begin(), password.end());
  wallet::atomic_write(path.string(), cookie);

  return {prefix + salt + "$" + HexStr(verifier), prefix + std::string(observer_methods)};
}

void remove_observer_cookie() {
  if (!g_observer_path.empty()) {
    std::error_code ec;
    std::filesystem::remove(g_observer_path, ec);
    g_observer_path.clear();
  }
}

}

bool StartWalletRpcServer(WalletContext& ctx, const WalletServerOptions& opts) {
  if (g_started)
    return true;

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

  std::optional<HTTPRPCUser> observer;
  if (opts.observer_cookie) {
    const auto path = std::filesystem::path(opts.datadir) / ".observer.cookie";
    try {
      observer = configure_observer(path);
      g_observer_path = path;
    } catch (const std::exception& e) {
      wlog(LogLevel::Info, "rpc", std::string("could not issue the observer cookie: ") + e.what());
      InterruptHTTPServer();
      StopHTTPServer();
      return false;
    }
  }

  static std::once_flag methods;
  std::call_once(methods, [] { RegisterWalletRpc(tableRPC); });
  SetRPCWarmupStarting();

  std::any context = static_cast<WalletContext*>(&ctx);
  if (!StartHTTPRPC(context, observer)) {
    remove_observer_cookie();
    InterruptHTTPServer();
    StopHTTPServer();
    return false;
  }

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
  remove_observer_cookie();
  if (!g_cookie_path.empty()) {
    std::error_code ec;
    std::filesystem::remove(g_cookie_path, ec);
  }
  g_interrupt.reset();
  g_started = false;
}

}
