// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#pragma once
#include <string>

class UniValue;
namespace specie::walletd {
struct WalletContext;
class RpcTrace;
UniValue prepare_recovery_wallet(WalletContext& w,
                                 RpcTrace& trace,
                                 const std::string& phrase,
                                 const std::string& passphrase,
                                 const std::string& address);
}
