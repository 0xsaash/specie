// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Regtest mining RPCs for wallet and external addresses.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_scan.hpp"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/util.h>
#include <univalue.h>
#include "wallet_log.hpp"
#include <crypto/hex_base.h>

namespace specie::walletd {
using namespace specie::wallet;

static void require_regtest(const WalletContext& w) {
  if (w.net != specie::wallet::Network::Regtest)
    throw JSONRPCError(RPC_METHOD_NOT_FOUND, "this RPC is REGTEST-only (demo mining); refused on this network");
}

RPCMethod minetowallet() {
  return RPCMethod{
      "minetowallet",
      "REGTEST. Mine nblocks coinbase blocks to this wallet's ACTIVE change address (demo\n"
      "funding). The blocks share that one address (it advances only at retirement, not per\n"
      "block) — under the 3-coord model that is SAFE: every coinbase is spent from a fresh\n"
      "one-time LEAF of the address's tree, so the coins stay independently spendable.\n",
      {{"nblocks", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "blocks to mine (default 1)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::NUM, "height", "tip height after mining"},
                    {RPCResult::Type::STR_HEX, "owner", "the last owner Word funded"},
                    {RPCResult::Type::ARR,
                     "owners",
                     "owner funded per block (the active change owner; same across blocks until retirement)",
                     {{RPCResult::Type::STR_HEX, "", ""}}},
                    {RPCResult::Type::ARR, "blocks", "mined block hashes", {{RPCResult::Type::STR_HEX, "", ""}}},
                }},
      RPCExamples{HelpExampleCli("minetowallet", "1")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_regtest(w);
        require_keys(w);
        if (!w.km->has_root(w.km->active_index()))
          throw JSONRPCError(RPC_INVALID_REQUEST, "no active address; run keygen");
        const int nblocks = req.params[0].isNull() ? 1 : req.params[0].getInt<int>();
        if (nblocks < 1)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "nblocks must be >= 1");
        if (nblocks > MAX_MINE_PER_CALL)
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "nblocks too large (max " + std::to_string(MAX_MINE_PER_CALL) +
                                 " per call; call again for more)");
        UniValue blocks(UniValue::VARR), owners(UniValue::VARR);
        uint64_t tip = 0;
        std::string last_owner_hex;
        for (int i = 0; i < nblocks; i++) {
          const OwnerRoot owner = w.km->commit_change_address();
          w.tracker->watch_owner(owner);
          last_owner_hex = HexStr(owner);
          specie::wallet::MineResult mr;
          try {
            mr = w.chain->mine_to_owner(last_owner_hex, 1);
          } catch (const std::exception& e) {
            wlog(LogLevel::Info, "mine", "FAILED at block " + std::to_string(i) + ": " + e.what());
            throw JSONRPCError(RPC_MISC_ERROR, std::string("mine failed (regtest only): ") + e.what());
          }
          tip = mr.height;
          for (const auto& h : mr.block_hashes)
            blocks.push_back(h);
          owners.push_back(last_owner_hex);
        }
        persist_watchonly(w);
        wlog(LogLevel::Info,
             "mine",
             "nblocks=" + std::to_string(nblocks) + " to the active change address -> new tip " + std::to_string(tip));
        UniValue r(UniValue::VOBJ);
        r.pushKV("height", int64_t(tip));
        r.pushKV("owner", last_owner_hex);
        r.pushKV("owners", owners);
        r.pushKV("blocks", blocks);
        return r;
      }};
}

RPCMethod generatetoaddress() {
  return RPCMethod{
      "generatetoaddress",
      "REGTEST. Mine nblocks paying a bech32m address (Bitcoin-compatible). walletd decodes the\n"
      "address to its owner Word (the node takes Words, not addresses); the first block drains the\n"
      "mempool, so pending sends/bridges settle too.\n",
      {{"address", RPCArg::Type::STR, RPCArg::Optional::NO, "recipient bech32m address"},
       {"nblocks", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "blocks to mine (default 1)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::NUM, "height", "tip after mining"},
                 {RPCResult::Type::STR_HEX, "owner", "the owner Word funded"},
                 {RPCResult::Type::ARR, "blocks", "mined block hashes", {{RPCResult::Type::STR_HEX, "", ""}}}}},
      RPCExamples{HelpExampleCli("generatetoaddress", "\"rspc1…\" 1")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_regtest(w);
        auto owner = decode_address(w.net, req.params[0].get_str());
        if (!owner)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "INVALID_ADDRESS: not a valid bech32m address for this network");
        const std::string owner_hex = HexStr(*owner);
        const int nblocks = req.params[1].isNull() ? 1 : req.params[1].getInt<int>();
        if (nblocks < 1 || nblocks > MAX_MINE_PER_CALL)
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "nblocks out of range (1.." + std::to_string(MAX_MINE_PER_CALL) +
                                 " per call; call again for more)");
        specie::wallet::MineResult mr;
        try {
          mr = w.chain->mine_to_owner(owner_hex, nblocks);
        } catch (const std::exception& e) {
          throw JSONRPCError(RPC_MISC_ERROR, std::string("generatetoaddress failed (regtest only): ") + e.what());
        }
        wlog(LogLevel::Info,
             "generate",
             "nblocks=" + std::to_string(nblocks) + " to " + req.params[0].get_str().substr(0, 18) + "… -> tip " +
                 std::to_string(mr.height));
        UniValue blocks(UniValue::VARR);
        for (const auto& h : mr.block_hashes)
          blocks.push_back(h);
        UniValue r(UniValue::VOBJ);
        r.pushKV("height", int64_t(mr.height));
        r.pushKV("owner", owner_hex);
        r.pushKV("blocks", blocks);
        return r;
      }};
}
}
