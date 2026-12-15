// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// RPCTestingSetup: shared RPC test fixture built on TestingSetup.
// It registers the node RPC commands and the vendored net RPC commands once per process, the same
// two sets the daemon registers at startup. CallRPC parses a space-separated command line, runs it
// through the global RPC table and rethrows RPC errors as std::runtime_error. TransformParams
// checks how a method's argument names map positional or named parameters.
#ifndef SPECIE_TEST_UTIL_RPC_SETUP_H
#define SPECIE_TEST_UTIL_RPC_SETUP_H

#include <rpc/client.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/node_rpc.hpp>
#include <test/util/setup_common.h>
#include <univalue.h>
#include <util/string.h>

#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

class RPCTestingSetup : public TestingSetup {
public:
  RPCTestingSetup() {
    [[maybe_unused]] static const bool registered = [] {
      specie::rpc::RegisterNodeRpc(tableRPC);
      specie::rpc::RegisterNetRpc(tableRPC);
      return true;
    }();
  }

  // Returns the parameters an RPC handler would receive after argument-name mapping.
  UniValue TransformParams(const UniValue& params, std::vector<std::pair<std::string, bool>> arg_names) const {
    UniValue transformed_params;
    CRPCTable table;
    CRPCCommand command{"category",
                        "method",
                        [&](const JSONRPCRequest& request, UniValue&, bool) -> bool {
                          transformed_params = request.params;
                          return true;
                        },
                        arg_names,
                        0};
    table.appendCommand("method", &command);
    JSONRPCRequest request;
    request.strMethod = "method";
    request.params = params;
    if (RPCIsInWarmup(nullptr))
      SetRPCWarmupFinished();
    table.execute(request);
    return transformed_params;
  }

  // Runs a space-separated RPC command line against the registered table; errors throw runtime_error.
  UniValue CallRPC(std::string args) {
    std::vector<std::string> vArgs{util::SplitString(args, ' ')};
    std::string strMethod = vArgs[0];
    vArgs.erase(vArgs.begin());
    JSONRPCRequest request;
    request.context = &m_node;
    request.strMethod = strMethod;
    request.params = RPCConvertValues(strMethod, vArgs);
    if (RPCIsInWarmup(nullptr))
      SetRPCWarmupFinished();
    try {
      return tableRPC.execute(request);
    } catch (const UniValue& objError) {
      throw std::runtime_error(objError.find_value("message").get_str());
    }
  }
};

#endif
