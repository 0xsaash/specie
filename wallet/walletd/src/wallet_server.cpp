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

#include <chainparamsbase.h>
#include <util/specie_networks.h>
#include <common/args.h>
#include <httprpc.h>
#include <httpserver.h>
#include <rpc/server.h>
#include <util/chaintype.h>
#include <util/signalinterrupt.h>

#include <any>
#include <filesystem>
#include <memory>
#include <string>

namespace specie::walletd {

namespace {
std::unique_ptr<util::SignalInterrupt> g_interrupt;
std::string g_cookie_path;
bool g_started = false;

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

  RegisterWalletRpc(tableRPC);

  std::any context = static_cast<WalletContext*>(&ctx);
  if (!StartHTTPRPC(context))
    return false;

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
  if (!g_cookie_path.empty()) {
    std::error_code ec;
    std::filesystem::remove(g_cookie_path, ec);
  }
  g_interrupt.reset();
  g_started = false;
}

}
