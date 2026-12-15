// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Starts and stops the node's HTTP JSON-RPC server.
// Selects the chain's base parameters, forces a loopback-only cookie-authenticated listener,
// builds the shared shim NodeContext, registers the node and (with a P2P stack) net RPC tables,
// and optionally enables the read-only /light/ surface. One teardown routine serves both a failed
// partial start and a clean stop, so the process-global RPC state is safe to start again.

#include <rpc/rpc_server_init.hpp>

#include <node/node_context.hpp>
#include <node/context.h>
#include <node/peer_stack.hpp>
#include <rpc/node_rpc.hpp>
#include <rpc/request.h>
#include <rpc/light_serve.hpp>

#include <chainparamsbase.h>
#include <util/specie_rpc_port.h>
#include <util/specie_networks.h>
#include <common/args.h>
#include <httprpc.h>
#include <httpserver.h>
#include <logging.h>
#include <rpc/server.h>
#include <util/chaintype.h>
#include <util/signalinterrupt.h>

#include <any>
#include <exception>
#include <filesystem>
#include <memory>
#include <string>

namespace specie::rpc {

namespace {
std::unique_ptr<util::SignalInterrupt> g_interrupt;
std::unique_ptr<::node::NodeContext> g_node_ctx;
bool g_started = false;

bool g_http_inited = false;
bool g_http_started = false;
bool g_light_registered = false;
bool g_node_rpc_registered = false;
bool g_net_rpc_registered = false;

void TeardownRpcServer() {
  if (g_light_registered) {
    UnregisterHTTPHandler("/light/", false);
    g_light_registered = false;
  }
  InterruptHTTPRPC();
  // Interrupt only after a successful init: the shared pool stays interrupted until StopHTTPServer,
  // which would make a later StartHTTPServer throw.
  if (g_http_inited)
    InterruptHTTPServer();
  StopHTTPRPC();
  if (g_http_inited)
    StopHTTPServer();
  DeleteAuthCookie();
  SetRPCShutdownRequest({});
  g_node_ctx.reset();
  g_interrupt.reset();
  SetRPCWarmupStarting();
  g_http_started = false;
  g_http_inited = false;
  g_started = false;
}

}

bool StartNodeRpcServer(specie::node::NodeContext& node, const RpcServerOptions& opts, specie::node::PeerStack* peers) {
  if (g_started)
    return true;

  const auto chain = specie::SpecieChainTypeFromString(opts.chaintype);
  if (!chain)
    return false;
  SelectBaseParams(*chain);

  gArgs.ForceSetArg("-datadir", opts.datadir);
  // Forced settings win over command line and config, so the listener is loopback-only and
  // cannot be reconfigured by an operator.
  gArgs.ForceSetArg("-rpcbind", opts.bind);
  gArgs.ForceSetArg("-rpcallowip", "127.0.0.1");
  gArgs.ForceSetArg("-rpccookiefile", (std::filesystem::path(opts.datadir) / ".cookie").string());
  // Resolved and forced on every start so a previous custom port never persists in the global args.
  const uint16_t effective_port = opts.port ? static_cast<uint16_t>(opts.port) : specie::SpecieDefaultRpcPort(*chain);
  gArgs.ForceSetArg("-rpcport", std::to_string(effective_port));

  g_interrupt = std::make_unique<util::SignalInterrupt>();
  if (!InitHTTPServer()) {
    TeardownRpcServer();
    return false;
  }
  g_http_inited = true;

  g_node_ctx = std::make_unique<::node::NodeContext>();
  g_node_ctx->unode = &node;
  g_node_ctx->args = &gArgs;
  SetRPCShutdownRequest([&node] { node.RequestShutdown(); });
  if (!g_node_rpc_registered) {
    RegisterNodeRpc(tableRPC);
    g_node_rpc_registered = true;
  }
  if (peers) {
    g_node_ctx->connman = &peers->Connman();
    g_node_ctx->peerman = &peers->Peerman();
    g_node_ctx->banman = &peers->Banman();
    g_node_ctx->addrman = &peers->Addrman();
    g_node_ctx->netgroupman = &peers->Netgroup();
    g_node_ctx->mempool = &peers->Mempool();
    g_node_ctx->warnings = &peers->Warnings();
    if (!g_net_rpc_registered) {
      RegisterNetRpc(tableRPC);
      g_net_rpc_registered = true;
    }
  }

  std::any context = static_cast<::node::NodeContext*>(g_node_ctx.get());
  if (!StartHTTPRPC(context)) {
    TeardownRpcServer();
    return false;
  }
  if (gArgs.GetBoolArg("-lightserve", false)) {
    RegisterLightServe(context);
    g_light_registered = true;
    LogInfo("light-serve: read-only CORS /light/ surface enabled (browser light-client fetch)");
  }

  try {
    StartHTTPServer();
  } catch (const std::exception& e) {
    LogInfo("HTTP RPC server worker/event-thread startup failed: %s", e.what());
    TeardownRpcServer();
    return false;
  }
  g_http_started = true;
  SetRPCWarmupFinished();
  g_started = true;
  return true;
}

void StopNodeRpcServer() {
  if (!g_started)
    return;
  TeardownRpcServer();
}

}
