// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Receive address allocation, rotation, and invoice RPCs.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_scan.hpp"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/util.h>
#include <univalue.h>
#include "wallet_invoice.hpp"
#include "wallet_log.hpp"
#include "specie/wallet/specie_wallet.h"
#include "specie/wallet/abi.h"
#include <crypto/hex_base.h>
#include <algorithm>
#include <charconv>

namespace specie::walletd {
using namespace specie::wallet;

// Seed-only recovery stops at the first receive index without an on-chain output (wr:gap).
static OwnerRoot receive_address(WalletContext& w, bool request_rotation = false) {
  if (w.signer && w.signer->recovery_destination())
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_ONLY: use the independent receiving wallet for new payments");
  auto require_receipt = [&] {
    if (!w.chain || !w.tracker || !w.chain->node_network_synced())
      throw JSONRPCError(RPC_WALLET_ERROR, "NODE_NOT_SYNCED: connect to a synced node before rotating the address.");
    require_wallet_network(w);
    const auto owner = w.km->active_root();
    w.tracker->sync(*w.chain, SYNC_CHUNK_BLOCKS, std::chrono::steady_clock::now() + SYNC_WALL_BUDGET);
    const auto count = w.tracker->last_node_count();
    if (w.tracker->has_chain_receipt(owner, *w.chain))
      return;
    if (count && w.tracker->last_scanned() < int64_t(count - 1))
      throw JSONRPCError(RPC_WALLET_ERROR, "WALLET_SYNCING: retry address rotation after the wallet scan catches up.");
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "ADDRESS_NOT_RECEIVED: wait for a payment to the current address to appear on chain "
                       "before requesting a new address.");
  };
  const auto previous = w.km->active_index();
  const auto owner = w.km->active_receive_address(require_receipt, request_rotation);
  if (w.km->active_index() != previous)
    persist_watchonly(w);
  if (w.tracker)
    w.tracker->watch_owner(owner);
  return owner;
}

Salt decode_invoice_salt(const std::string& hex) {
  Salt salt{};
  if (hex.size() != 2 * salt.size() || !IsHex(hex))
    throw JSONRPCError(RPC_INVALID_PARAMETER, "INVOICE_SALT_INVALID: salt must be 96 hex chars (48 bytes)");
  const auto raw = ParseHex(hex);
  std::copy(raw.begin(), raw.end(), salt.begin());
  if (!canonical_word(salt))
    throw JSONRPCError(RPC_INVALID_PARAMETER, "INVOICE_SALT_INVALID: salt must be a canonical Word");
  return salt;
}

std::string units_to_coins(uint64_t units) {
  uint64_t whole = units / uint64_t(UNITS_PER_COIN);
  uint64_t frac = units % uint64_t(UNITS_PER_COIN);
  std::string s = std::to_string(whole);
  if (!frac)
    return s;
  std::string f = std::to_string(frac);
  f = std::string(6 - f.size(), '0') + f;
  while (!f.empty() && f.back() == '0')
    f.pop_back();
  return s + "." + f;
}

uint64_t coins_to_units(const std::string& s) {
  auto all_digits = [](const std::string& t) {
    return !t.empty() && t.find_first_not_of("0123456789") == std::string::npos;
  };
  const auto dot = s.find('.');
  const std::string whole = s.substr(0, dot);
  const std::string frac_raw = (dot == std::string::npos) ? std::string() : s.substr(dot + 1);
  if (!all_digits(whole) || (dot != std::string::npos && !all_digits(frac_raw)))
    throw JSONRPCError(RPC_INVALID_PARAMETER, "AMOUNT_MALFORMED: expected a non-negative decimal (e.g. \"12.5\")");
  uint64_t whole_v = 0;
  for (char c : whole) {
    if (whole_v > (UINT64_MAX - uint64_t(c - '0')) / 10)
      throw JSONRPCError(RPC_INVALID_PARAMETER, "AMOUNT_TOO_LARGE: whole part overflows u64");
    whole_v = whole_v * 10 + uint64_t(c - '0');
  }
  if (whole_v > UINT64_MAX / uint64_t(UNITS_PER_COIN))
    throw JSONRPCError(RPC_INVALID_PARAMETER, "AMOUNT_TOO_LARGE: overflows u64 units");
  uint64_t units = whole_v * uint64_t(UNITS_PER_COIN);
  if (dot != std::string::npos) {
    if (frac_raw.size() > 6)
      throw JSONRPCError(RPC_INVALID_PARAMETER,
                         "AMOUNT_TOO_PRECISE: at most 6 fractional digits (micro-unit precision)");
    std::string frac = frac_raw;
    frac.resize(6, '0');
    const uint64_t frac_v = uint64_t(std::strtoull(frac.c_str(), nullptr, 10));
    if (units > UINT64_MAX - frac_v)
      throw JSONRPCError(RPC_INVALID_PARAMETER, "AMOUNT_TOO_LARGE: overflows u64 units");
    units += frac_v;
  }
  return units;
}

RPCMethod getaddress() {
  return RPCMethod{
      "getaddress",
      "Display the active receiving address and its local signing-key reserve status.\n"
      "This lookup works offline and leaves the active address index unchanged.\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::STR, "address", "bech32m address"},
              {RPCResult::Type::NUM, "address_index", "the active root's index"},
              {RPCResult::Type::STR, "owner_root_hex", "the active owner root in hex"},
              {RPCResult::Type::BOOL, "at_reserve", "true when the local tree has reached its signing-key reserve"},
          }},
      RPCExamples{HelpExampleCli("getaddress", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_unlocked(w);
        if (!w.km->has_root(w.km->active_index()))
          throw JSONRPCError(RPC_INVALID_REQUEST, "no active address; run keygen");
        const OwnerRoot owner = w.km->active_root();
        UniValue r(UniValue::VOBJ);
        r.pushKV("address", encode_address(w.net, owner));
        r.pushKV("address_index", int64_t(w.km->active_index()));
        r.pushKV("owner_root_hex", HexStr(owner));
        r.pushKV("at_reserve", w.km->active_receive_at_reserve());
        return r;
      }};
}

RPCMethod getnewaddress() {
  return RPCMethod{
      "getnewaddress",
      "Return this wallet's active receiving address. Under XMSS the address is a TREE (2^16 one-time\n"
      "leaves), so it is STATIC and safe to reuse: every spend consumes a fresh leaf, and the same\n"
      "address may receive any number of payments. When an address has spent down into its terminal\n"
      "reserve it is RETIRED after an on-chain receipt and a fresh tree takes over (wr:exhaust, wr:gap).\n",
      {},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR, "address", "the wallet's bech32m receiving address (stable until retired)"},
                    {RPCResult::Type::NUM, "address_index", "the active address index (advances on retirement)"},
                }},
      RPCExamples{HelpExampleCli("getnewaddress", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        const OwnerRoot owner = receive_address(w);
        UniValue r(UniValue::VOBJ);
        r.pushKV("address", encode_address(w.net, owner));
        r.pushKV("address_index", int64_t(w.km->active_index()));
        r.pushKV("owner_root_hex", HexStr(owner));
        r.pushKV("reusable", true);
        return r;
      }};
}

RPCMethod rotateaddress() {
  return RPCMethod{"rotateaddress",
                   "Return a new receiving address once the current address has received a payment on chain.\n"
                   "A spent payment counts. Until then, keep using the current address so recovery from the\n"
                   "mnemonic can discover each successive receiving address.\n",
                   {},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::STR, "address", "the new bech32m receiving address"},
                                 {RPCResult::Type::NUM, "address_index", "the new active address index"},
                                 {RPCResult::Type::STR, "owner_root_hex", "the new owner root (96 hex, width-24)"},
                             }},
                   RPCExamples{HelpExampleCli("rotateaddress", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     require_keys(w);
                     const OwnerRoot owner = receive_address(w, true);
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("address", encode_address(w.net, owner));
                     r.pushKV("address_index", int64_t(w.km->active_index()));
                     r.pushKV("owner_root_hex", HexStr(owner));
                     return r;
                   }};
}

RPCMethod createinvoice() {
  return RPCMethod{
      "createinvoice",
      "Build an invoice (precomputed-commitment) for the active address. The salt is always\n"
      "server-generated (fresh 48-byte random) so each invoice's commitment is UNIQUE: a\n"
      "caller-chosen salt could repeat (amount, owner, salt) -> an identical commitment, and\n"
      "two payments to the same commitment collide on-chain (one is lost). The returned salt\n"
      "goes in the URI for the payer to reproduce the opening.\n",
      {{"amount", RPCArg::Type::NUM, RPCArg::Optional::NO, "amount in units"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR, "address", ""},
                    {RPCResult::Type::STR_HEX, "salt", ""},
                    {RPCResult::Type::STR_HEX, "commitment", ""},
                    {RPCResult::Type::STR, "uri", ""},
                }},
      RPCExamples{HelpExampleCli("createinvoice", "1000000")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        if (!w.km->has_root(w.km->active_index()))
          throw JSONRPCError(RPC_INVALID_REQUEST, "no active address; run keygen");
        const int64_t amount = req.params[0].getInt<int64_t>();
        if (amount < FLOOR_UNITS)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "amount below FLOOR");
        const OwnerRoot owner = receive_address(w);
        const Salt salt = w.salts->next();
        Hash c{};
        if (specie_commit(uint64_t(amount), owner.data(), salt.data(), c.data()) != SPECIE_SIG_VALID)
          throw JSONRPCError(RPC_MISC_ERROR, "commit failed");
        const std::string addr = encode_address(w.net, owner);
        UniValue r(UniValue::VOBJ);
        r.pushKV("address", addr);
        r.pushKV("salt", HexStr(salt));
        r.pushKV("commitment", HexStr(c));
        r.pushKV("uri", "specie:" + addr + "?amount=" + units_to_coins(uint64_t(amount)) + "&salt=" + HexStr(salt));
        wlog(LogLevel::Info,
             "invoice",
             "amount=" + std::to_string(amount) + "u commitment=" + HexStr(c).substr(0, 16) + "…");
        return r;
      }};
}

RPCMethod decodeinvoice() {
  return RPCMethod{"decodeinvoice",
                   "Parse a specie: payment URI into address + amount + salt.\n",
                   {{"uri", RPCArg::Type::STR, RPCArg::Optional::NO, "specie:<addr>?amount=<coins>&salt=<hex>"}},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::STR, "address", ""},
                                 {RPCResult::Type::NUM, "amount_units", ""},
                                 {RPCResult::Type::STR_HEX, "salt", ""},
                             }},
                   RPCExamples{HelpExampleCli("decodeinvoice", "\"specie:rspc1...?amount=1&salt=...\"")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     std::string uri = req.params[0].get_str();
                     const std::string pfx = "specie:";
                     if (uri.rfind(pfx, 0) != 0)
                       throw JSONRPCError(RPC_INVALID_PARAMETER, "not a specie: URI");
                     std::string rest = uri.substr(pfx.size());
                     std::string addr = rest, query;
                     const auto q = rest.find('?');
                     if (q != std::string::npos) {
                       addr = rest.substr(0, q);
                       query = rest.substr(q + 1);
                     }
                     if (!decode_address(w.net, addr))
                       throw JSONRPCError(RPC_INVALID_PARAMETER, "invalid address in URI");
                     std::string amount_str, salt_hex;
                     for (size_t pos = 0; pos < query.size();) {
                       const auto amp = query.find('&', pos);
                       const std::string kv =
                           query.substr(pos, amp == std::string::npos ? std::string::npos : amp - pos);
                       const auto eq = kv.find('=');
                       if (eq != std::string::npos) {
                         const std::string k = kv.substr(0, eq), v = kv.substr(eq + 1);
                         if (k == "amount")
                           amount_str = v;
                         else if (k == "salt") {
                           decode_invoice_salt(v);
                           salt_hex = v;
                         }
                       }
                       if (amp == std::string::npos)
                         break;
                       pos = amp + 1;
                     }
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("address", addr);
                     r.pushKV("amount_units", int64_t(amount_str.empty() ? 0 : coins_to_units(amount_str)));
                     r.pushKV("salt", salt_hex);
                     return r;
                   }};
}
int64_t allocation_gap(const std::vector<Coin>& coins, const KeyManager& km, uint32_t active_index) {
  int64_t highest_paid = -1;
  for (const auto& c : coins)
    if (auto p = km.locate_owner(c.owner); p && p->first == 0 && int64_t(p->second) > highest_paid)
      highest_paid = int64_t(p->second);
  return int64_t(active_index) - highest_paid;
}

}
