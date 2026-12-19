// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Factories for wallet methods registered on the RPC table.
#ifndef SPECIE_WALLETD_WALLET_RPC_METHODS_HPP
#define SPECIE_WALLETD_WALLET_RPC_METHODS_HPP

class RPCMethod;

namespace specie::walletd {
RPCMethod consolidationstatus();
RPCMethod consolidate();
RPCMethod sweepowner();
RPCMethod previewrecoverysweep();
RPCMethod reviewrecoverysweep();
RPCMethod signrecoverysweep();
RPCMethod previewhandoff();
RPCMethod stagehandoff();
RPCMethod retirehandoff();
RPCMethod activatehandoff();

RPCMethod gethistory();
RPCMethod getpaymentstatus();
RPCMethod getreceipt();
RPCMethod listpending();
RPCMethod rebroadcast();

RPCMethod bridgelock();

RPCMethod getaddress();
RPCMethod getnewaddress();
RPCMethod rotateaddress();
RPCMethod createinvoice();
RPCMethod decodeinvoice();

RPCMethod estimatefee();
RPCMethod buildtx();
RPCMethod send();
RPCMethod bumpfee();

RPCMethod getinfo();
RPCMethod getbalance();
RPCMethod listcoins();
RPCMethod listmaturing();

RPCMethod minetowallet();
RPCMethod generatetoaddress();

RPCMethod generatemnemonic();
RPCMethod startkeygen();
RPCMethod keygenstatus();
RPCMethod createwallet();
RPCMethod importmnemonic();
RPCMethod exportmnemonic();
RPCMethod markbackupdone();

RPCMethod walletunlock();
RPCMethod walletlock();
RPCMethod walletreconcile();
RPCMethod noteactivity();
RPCMethod rescan();
RPCMethod exportwatchonly();

RPCMethod enroldevice();
RPCMethod vaultstatus();
RPCMethod vaultexport();
RPCMethod vaultimport();
RPCMethod vaultlocation();
RPCMethod vaultsetlocation();
}

#endif
