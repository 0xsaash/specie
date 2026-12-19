// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Register the wallet RPC methods on the daemon RPC table.
#include "wallet_rpc.hpp"
#include "wallet_rpc_methods.hpp"

#include <rpc/server.h>

namespace specie::walletd {
void RegisterWalletRpc(CRPCTable& t) {
  static const CRPCCommand commands[]{
      {"wallet", &getinfo},
      {"wallet", &getaddress},
      {"wallet", &getnewaddress},
      {"wallet", &rotateaddress},
      {"wallet", &enroldevice},
      {"wallet", &getbalance},
      {"wallet", &listcoins},
      {"wallet", &createinvoice},
      {"wallet", &send},
      {"wallet", &bridgelock},
      {"wallet", &estimatefee},
      {"wallet", &buildtx},
      {"wallet", &listmaturing},
      {"wallet", &gethistory},
      {"wallet", &getreceipt},
      {"wallet", &markbackupdone},
      {"wallet", &noteactivity},
      {"wallet", &consolidationstatus},
      {"wallet", &consolidate},
      {"wallet", &sweepowner},
      {"wallet", &decodeinvoice},
      {"wallet", &bumpfee},
      {"wallet", &generatemnemonic},
      {"wallet", &startkeygen},
      {"wallet", &keygenstatus},
      {"wallet", &minetowallet},
      {"wallet", &exportwatchonly},
      {"wallet", &generatetoaddress},
      {"wallet", &walletunlock},
      {"wallet", &walletlock},
      {"wallet", &walletreconcile},
      {"wallet", &createwallet},
      {"wallet", &importmnemonic},
      {"wallet", &exportmnemonic},
      {"wallet", &rescan},
      {"wallet", &rebroadcast},
      {"wallet", &listpending},
      {"wallet", &vaultstatus},
      {"wallet", &vaultexport},
      {"wallet", &vaultimport},
      {"wallet", &vaultlocation},
      {"wallet", &vaultsetlocation},
      {"wallet", &getpaymentstatus},
      {"wallet", &previewrecoverysweep},
      {"wallet", &reviewrecoverysweep},
      {"wallet", &signrecoverysweep},
      {"wallet", &previewhandoff},
      {"wallet", &stagehandoff},
      {"wallet", &retirehandoff},
      {"wallet", &activatehandoff},
  };
  for (const auto& c : commands)
    t.appendCommand(c.name, &c);
}
}
