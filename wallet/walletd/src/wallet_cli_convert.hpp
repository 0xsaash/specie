// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// CLI argument types for specie-wallet-cli.
// Each non-string wallet RPC parameter is listed once; a test checks the rows against
// the RPCArg declarations so a new or changed method cannot silently stay a string.

#ifndef SPECIE_WALLETD_WALLET_CLI_CONVERT_HPP
#define SPECIE_WALLETD_WALLET_CLI_CONVERT_HPP

#include <univalue.h>

#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace specie::walletd {

enum class CliArgKind { String, Number, Bool, Json };

struct CliArgSpec {
  const char* method;
  int index;
  const char* name;
  CliArgKind kind;
};

// Non-string parameters of the wallet RPC methods. STR and STR_HEX stay strings.
inline constexpr CliArgSpec kWalletCliArgs[] = {
    {"enroldevice", 1, "leaves", CliArgKind::Number},
    {"rescan", 0, "restore", CliArgKind::Bool},
    {"estimatefee", 0, "inputCount", CliArgKind::Number},
    {"estimatefee", 1, "outputCount", CliArgKind::Number},
    {"estimatefee", 2, "feeRate", CliArgKind::Number},
    {"buildtx", 1, "amount", CliArgKind::Number},
    {"buildtx", 2, "coins", CliArgKind::Json},
    {"buildtx", 3, "fee", CliArgKind::Number},
    {"createinvoice", 0, "amount", CliArgKind::Number},
    {"send", 1, "amount", CliArgKind::Number},
    {"send", 2, "coins", CliArgKind::Json},
    {"send", 3, "fee", CliArgKind::Number},
    {"send", 4, "allow_recovery_risk", CliArgKind::Bool},
    {"bridgelock", 0, "a_lock", CliArgKind::Number},
    {"bridgelock", 2, "mint_selector", CliArgKind::Number},
    {"bridgelock", 6, "allow_recovery_risk", CliArgKind::Bool},
    {"bridgelock", 7, "preview", CliArgKind::Bool},
    {"sweepowner", 1, "allow_recovery_risk", CliArgKind::Bool},
    {"bumpfee", 1, "new_fee", CliArgKind::Number},
    {"startkeygen", 0, "address_index", CliArgKind::Number},
    {"keygenstatus", 0, "job", CliArgKind::Number},
    {"minetowallet", 0, "nblocks", CliArgKind::Number},
    {"generatetoaddress", 1, "nblocks", CliArgKind::Number},
    {"createwallet", 1, "words", CliArgKind::Number},
    {"importmnemonic", 2, "overwrite", CliArgKind::Bool},
    {"importmnemonic", 3, "sole_device", CliArgKind::Bool},
    {"importmnemonic", 4, "prepare_handoff", CliArgKind::Bool},
    {"activatehandoff", 1, "handoff", CliArgKind::Json},
};

inline const CliArgSpec* FindCliArg(std::string_view method, int index) {
  for (const auto& s : kWalletCliArgs) {
    if (s.index == index && method == s.method)
      return &s;
  }
  return nullptr;
}

inline const CliArgSpec* FindCliArg(std::string_view method, std::string_view name) {
  for (const auto& s : kWalletCliArgs) {
    if (method == s.method && name == s.name)
      return &s;
  }
  return nullptr;
}

inline UniValue ParseCliArg(const CliArgSpec* spec, std::string_view raw) {
  if (!spec || spec->kind == CliArgKind::String)
    return UniValue(std::string(raw));
  UniValue parsed;
  if (!parsed.read(std::string(raw)))
    throw std::runtime_error("Error parsing JSON: " + std::string(raw));
  if (spec->kind == CliArgKind::Number && !parsed.isNum())
    throw std::runtime_error("parameter " + std::string(spec->name) + " must be a number");
  if (spec->kind == CliArgKind::Bool && !parsed.isBool())
    throw std::runtime_error("parameter " + std::string(spec->name) + " must be a boolean");
  return parsed;
}

inline UniValue WalletCliConvertValues(const std::string& method,
                                       const std::vector<std::string>& params,
                                       int start_index = 0) {
  UniValue out(UniValue::VARR);
  for (const auto& p : params)
    out.push_back(ParseCliArg(FindCliArg(method, start_index + static_cast<int>(out.size())), p));
  return out;
}

inline UniValue WalletCliConvertNamed(const std::string& method,
                                      const std::vector<std::string>& params,
                                      int start_index = 0) {
  UniValue named(UniValue::VOBJ);
  UniValue positional(UniValue::VARR);
  for (const auto& p : params) {
    const auto eq = p.find('=');
    if (eq == std::string::npos) {
      positional.push_back(ParseCliArg(FindCliArg(method, start_index + static_cast<int>(positional.size())), p));
      continue;
    }
    const std::string name = p.substr(0, eq);
    const std::string_view value = std::string_view(p).substr(eq + 1);
    named.pushKV(name, ParseCliArg(FindCliArg(method, name), value));
  }
  if (!positional.empty())
    named.pushKVEnd("args", std::move(positional));
  return named;
}

}  // namespace specie::walletd

#endif
