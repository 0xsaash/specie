// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks specie-wallet-cli's argument-type table against the live wallet RPCArg
// declarations. Every non-string wallet parameter must appear in the table, and
// every table row must name a real non-string parameter, so a new RPC cannot
// silently be passed as a string.

#include "wallet_cli_convert.hpp"
#include "wallet_rpc.hpp"

#include <rpc/request.h>
#include <rpc/server.h>
#include <univalue.h>

#include <cstdio>
#include <set>
#include <string>
#include <tuple>

using Key = std::tuple<std::string, int, std::string>;

static int g_fail = 0;
static void Check(bool c, const std::string& w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w.c_str());
  if (!c)
    ++g_fail;
}

static bool IsControl(const std::string& m) {
  return m == "help" || m == "stop" || m == "uptime" || m == "getrpcinfo" || m == "getopenrpcinfo" ||
         m == "rpc.discover";
}

int main() {
  CRPCTable table;
  specie::walletd::RegisterWalletRpc(table);
  JSONRPCRequest req;
  req.mode = JSONRPCRequest::GET_ARGS;
  const UniValue dump = table.dumpArgMap(req);

  std::set<Key> from_rpc;
  for (const auto& row : dump.getValues()) {
    const std::string method = row[0].get_str();
    if (IsControl(method))
      continue;
    const int idx = row[1].getInt<int>();
    const std::string name = row[2].get_str();
    const bool is_string = row[3].get_bool();
    if (!is_string)
      from_rpc.emplace(method, idx, name);
  }

  std::set<Key> from_table;
  for (const auto& s : specie::walletd::kWalletCliArgs)
    from_table.emplace(s.method, s.index, s.name);

  Check(!from_rpc.empty(), "wallet RPCArg dump lists non-string parameters");
  Check(from_rpc == from_table, "CLI type table matches RPCArg non-string parameters");
  if (from_rpc != from_table) {
    for (const auto& k : from_rpc) {
      if (!from_table.count(k))
        std::printf("    missing from CLI table: %s[%d] %s\n",
                    std::get<0>(k).c_str(),
                    std::get<1>(k),
                    std::get<2>(k).c_str());
    }
    for (const auto& k : from_table) {
      if (!from_rpc.count(k))
        std::printf("    extra in CLI table: %s[%d] %s\n",
                    std::get<0>(k).c_str(),
                    std::get<1>(k),
                    std::get<2>(k).c_str());
    }
  }

  const UniValue n = specie::walletd::WalletCliConvertValues("createwallet", {"24"}, 1);
  Check(n[0].isNum() && n[0].getInt<int>() == 24, "createwallet words parses as a number");
  const UniValue b = specie::walletd::WalletCliConvertValues("importmnemonic", {"true", "false", "true"}, 2);
  Check(b[0].isBool() && b[0].isTrue() && b[1].isBool() && b[1].isFalse() && b[2].isTrue(),
        "importmnemonic flags, including handoff preparation, parse as booleans");
  const std::string handoff = R"({"transfer_id":"example"})";
  const auto pos = specie::walletd::WalletCliConvertValues("activatehandoff", {handoff}, 1);
  const auto named = specie::walletd::WalletCliConvertNamed("activatehandoff", {"handoff=" + handoff});
  Check(pos[0].isObject() && pos[0].write() == handoff && named["handoff"].write() == handoff,
        "positional and named activation arguments preserve the handoff object");
  bool threw = false;
  try {
    specie::walletd::WalletCliConvertValues("createwallet", {"twelve"}, 1);
  } catch (const std::exception&) {
    threw = true;
  }
  Check(threw, "a non-numeric words value is refused");

  std::printf("%s\n", g_fail ? "FAIL" : "ok");
  return g_fail ? 1 : 0;
}
