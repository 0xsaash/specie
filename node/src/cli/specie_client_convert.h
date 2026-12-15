// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// CLI argument-conversion supplement for Specie-specific RPCs.
// The vendored client types CLI arguments only for methods in its static conversion table, which has
// no entries for Specie-only RPCs, so numeric and array arguments would be sent as JSON strings.
// This header wraps the vendored converters and re-parses the listed argument positions and names as
// JSON. A value that is not valid JSON stays a string so the handler reports its own type error.

#ifndef SPECIE_CLI_SPECIE_CLIENT_CONVERT_H
#define SPECIE_CLI_SPECIE_CLIENT_CONVERT_H

#include <rpc/client.h>
#include <univalue.h>

#include <string>
#include <string_view>
#include <vector>

namespace specie::cli {

// A Specie RPC argument missing from the vendored table: method, position, and parameter name.
struct SpecieConvertParam {
  std::string_view method;
  int idx;
  std::string_view name;
};
// Specie RPC arguments that must be parsed as JSON rather than sent as strings.
inline constexpr SpecieConvertParam kSpecieConvert[] = {
    {"generatetoowner", 1, "nblocks"},
    {"generateblock", 1, "txids"},
    {"getanchor", 0, "confirmations"},
    {"getblockheadersbytes", 0, "start_height"},
    {"getblockheadersbytes", 1, "count"},
    {"submitanchor", 2, "merkle_branch"},
    {"submitanchor", 3, "merkle_position"},
    {"submitanchor", 4, "min_confirmations"},
    {"submitbtcheaders", 0, "headers"},
    {"getmempoolentry", 1, "verbose"},
    {"gethistoryproof", 0, "height"},
    {"verifyrelease", 1, "gross"},
    {"submitreleaseblock", 2, "gross"},
    {"submitreleaseblock", 8, "index"},
    {"submitreleaseblock", 9, "extra"},
    {"stagerelease", 2, "gross"},
    {"stagerelease", 8, "index"},
};

// True if the method has any argument listed in kSpecieConvert.
inline bool SpecieMethodHasGap(std::string_view method) {
  for (const auto& p : kSpecieConvert)
    if (p.method == method)
      return true;
  return false;
}
// True if the method's positional argument idx is listed in kSpecieConvert.
inline bool SpecieGapAtPos(std::string_view method, int idx) {
  for (const auto& p : kSpecieConvert)
    if (p.method == method && p.idx == idx)
      return true;
  return false;
}
// True if the method's named argument is listed in kSpecieConvert.
inline bool SpecieGapAtName(std::string_view method, std::string_view name) {
  for (const auto& p : kSpecieConvert)
    if (p.method == method && p.name == name)
      return true;
  return false;
}

// Parses raw as JSON, or returns it unchanged as a string if it is not valid JSON.
inline UniValue SpecieParseParam(std::string_view raw) {
  UniValue v;
  if (v.read(std::string(raw)))
    return v;
  return UniValue(std::string(raw));
}

// Converts positional arguments: vendored conversion, then JSON-parses listed positions.
inline UniValue SpecieRPCConvertValues(const std::string& method, const std::vector<std::string>& params) {
  UniValue base = RPCConvertValues(method, params);
  if (!SpecieMethodHasGap(method))
    return base;
  UniValue out(UniValue::VARR);
  for (size_t i = 0; i < base.size(); ++i) {
    if (SpecieGapAtPos(method, static_cast<int>(i)))
      out.push_back(SpecieParseParam(params[i]));
    else
      out.push_back(base[i]);
  }
  return out;
}

// Converts NAME=VALUE arguments, also fixing listed positions passed in the args array.
inline UniValue SpecieRPCConvertNamedValues(const std::string& method, const std::vector<std::string>& params) {
  UniValue base = RPCConvertNamedValues(method, params);
  if (!SpecieMethodHasGap(method) || !base.isObject())
    return base;
  for (const std::string& s : params) {
    const size_t pos = s.find('=');
    if (pos == std::string::npos)
      continue;
    const std::string name = s.substr(0, pos);
    if (SpecieGapAtName(method, name))
      base.pushKV(name, SpecieParseParam(std::string_view(s).substr(pos + 1)));
  }
  const UniValue& args = base.find_value("args");
  if (args.isArray()) {
    UniValue fixed(UniValue::VARR);
    for (size_t i = 0; i < args.size(); ++i) {
      if (SpecieGapAtPos(method, static_cast<int>(i)) && args[i].isStr())
        fixed.push_back(SpecieParseParam(args[i].get_str()));
      else
        fixed.push_back(args[i]);
    }
    base.pushKV("args", fixed);
  }
  return base;
}

}

#endif
