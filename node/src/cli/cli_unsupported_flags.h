// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Guidance for upstream Bitcoin Core flags that specie-cli keeps but specied cannot serve.
// Keeping them lets someone porting a Bitcoin command line get a message naming the Specie equivalent
// instead of "unknown option". Each flag's help text already says NOT SUPPORTED.
// This header holds the `-generate` message so a test can reach it without driving `main`.
// `-rpcwallet` is not handled here: it is rejected earlier in AppInitRPC, before any connection,
// which is the right place for a flag that breaks every command.
#ifndef SPECIE_CLI_UNSUPPORTED_FLAGS_H
#define SPECIE_CLI_UNSUPPORTED_FLAGS_H

#include <common/args.h>

#include <optional>
#include <string>

namespace specie::cli {

// Message for -generate: specied has no wallet; use generatetoowner.
inline const char* kGenerateGuidance =
    "-generate is not supported by specied: it has no wallet and does not serve getnewaddress / "
    "generatetoaddress. Use: specie-cli generatetoowner <96-hex owner> [nblocks]";

// Returns the guidance for the unsupported flag that is set, or nullopt if none.
inline std::optional<std::string> UnsupportedFlagGuidance(const ArgsManager& args) {
  if (args.GetBoolArg("-generate", false))
    return std::string(kGenerateGuidance);
  return std::nullopt;
}

}

#endif
