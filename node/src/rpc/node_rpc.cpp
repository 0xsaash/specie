// Copyright (c) 2009-present The Bitcoin Core developers
// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of the Specie node JSON-RPC methods registered by RegisterNodeRpc.
// Covers chain queries (blocks, headers, aggregates, membership and history proofs, finality and
// anchor status), mempool and raw-transaction methods, mining and block submission, bridge
// release staging, release-batch submit/verify/mempool, eligibility queries, and logging control.
// Each method reads the live node from the request context; mempool-touching handlers take the
// chain lock at the boundary.

#include <rpc/node_rpc.hpp>

#include <node/node_context.hpp>
#include <node/frontier_follower.hpp>
#include <node/history_service.hpp>
#include <ledger/i_coin_state.hpp>
#include <ledger/word_codec.h>
#include <ledger/ledger_abi.h>
#include <node/context.h>
#include <node/warnings.h>
#include <mempool/mempool.hpp>
#include <tx/transaction.hpp>
#include <consensus/xmss_w24.hpp>
#include <anchor/anchor_verify.h>
#include <anchor/bitcoin_spv.h>
#include <consensus/bridge_release_gate.hpp>
#include <consensus/consensus_constants.h>
#include <logging.h>
#include <util/logging.hpp>
#include <httpserver.h>
#include <dbwrapper.h>

#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/util.h>
#include <netbase.h>
#include <policy/feerate.h>
#include <univalue.h>
#include <util/strencodings.h>
#include <util/string.h>
#include <sync.h>
#include <kernel/cs_main.h>
#include <arith_uint256.h>
#include <util/time.h>

#include <algorithm>
#include <any>
#include <array>
#include <chrono>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <thread>
#include <vector>

void RegisterNetRPCCommands(CRPCTable& t);

namespace specie::rpc {

namespace {

std::string TargetHexFromBits(uint32_t bits) {
  arith_uint256 t;
  t.SetCompact(bits);
  return t.GetHex();
}

specie::node::NodeContext* FindNodeContext(const std::any& context) {
  if (context.has_value()) {
    if (auto** p = std::any_cast<::node::NodeContext*>(&const_cast<std::any&>(context))) {
      if (*p)
        return (*p)->unode;
    }
    if (auto** q = std::any_cast<specie::node::NodeContext*>(&const_cast<std::any&>(context))) {
      return *q;
    }
  }
  return nullptr;
}

const ::node::Warnings* FindWarnings(const std::any& context) {
  if (context.has_value()) {
    if (auto** p = std::any_cast<::node::NodeContext*>(&const_cast<std::any&>(context))) {
      if (*p)
        return (*p)->warnings;
    }
  }
  return nullptr;
}

specie::node::NodeContext& EnsureNodeContext(const std::any& context) {
  if (auto* node = FindNodeContext(context))
    return *node;
  throw JSONRPCError(RPC_INTERNAL_ERROR, "Node context not available");
}

std::string ToHex(const uint8_t* p, size_t n) {
  static const char* k = "0123456789abcdef";
  std::string s;
  s.reserve(n * 2);
  for (size_t i = 0; i < n; ++i) {
    s.push_back(k[p[i] >> 4]);
    s.push_back(k[p[i] & 0xf]);
  }
  return s;
}
std::string HexWord(const specie::tx::Word& w) {
  return ToHex(w.data(), 48);
}

specie::tx::Word WordFromHexParam(const UniValue& v, const char* name) {
  const std::vector<unsigned char> b = ParseHexV(v, name);
  if (b.size() != 48)
    throw JSONRPCError(RPC_INVALID_PARAMETER, std::string(name) + " must be 48 bytes (96 hex, width-24)");
  specie::tx::Word w{};
  std::copy(b.begin(), b.end(), w.begin());
  return w;
}

void RequireCanonicalWord(const specie::tx::Word& w, const char* name) {
  if (!specie::tx::IsCanonicalWord(w))
    throw JSONRPCError(RPC_INVALID_PARAMETER,
                       std::string(name) +
                           " is not a canonical Word (each 4-byte little-endian limb must be below the field modulus)");
}

specie::tx::Word CanonicalWordFromHexParam(const UniValue& v, const char* name) {
  const specie::tx::Word w = WordFromHexParam(v, name);
  RequireCanonicalWord(w, name);
  return w;
}

const char* AcceptReason(specie::mempool::AcceptResult r) {
  using A = specie::mempool::AcceptResult;
  // EXHAUSTIVE: no default case, so -Wswitch reports any new enum value.
  switch (r) {
  case A::ACCEPTED:
    return "accepted";
  case A::REJECT_STRUCTURE:
    return "tx-structure";
  case A::REJECT_CONSERVATION:
    return "bad-txns-conservation";
  case A::REJECT_FEE:
    return "min-fee-not-met";
  case A::REJECT_FLOOR:
    return "output-below-floor";
  case A::REJECT_CHANGE_FLOOR:
    return "change-below-floor";
  case A::REJECT_MEMBERSHIP:
    return "missing-or-spent-input";
  case A::REJECT_SIGNATURE:
    return "bad-signature";
  case A::REJECT_CONFLICT:
    return "txn-mempool-conflict";
  case A::REJECT_DUPLICATE:
    return "txn-already-in-mempool";
  case A::REJECT_FULL:
    return "mempool-full";
  case A::REJECT_EXPIRED:
    return "tx-expired";
  case A::COINSTATE_UNAVAILABLE:
    return "coin-state-unavailable";
  }
  return "rejected";
}

// True if forward chain progress cannot admit these bytes. A wallet that rebuilds MUST sign under
// a fresh XMSS leaf (never re-sign the bound leaf), and after tx-expired MUST wait until
// expiry_height + 128 before reusing the coin because a reorg can un-expire the transaction.
bool AcceptRejectIsTerminal(specie::mempool::AcceptResult r) {
  using A = specie::mempool::AcceptResult;
  // Terminal rejects require rebuilding under a FRESH one-time leaf (never re-sign the bound
  // leaf). For REJECT_EXPIRED, wait until expiry + 128 blocks before considering the old tx dead,
  // because a shallow reorg can un-expire it.
  // EXHAUSTIVE: no default case, so -Wswitch reports any new enum value.
  switch (r) {
  case A::REJECT_STRUCTURE:
  case A::REJECT_CONSERVATION:
  case A::REJECT_FEE:
  case A::REJECT_FLOOR:
  case A::REJECT_CHANGE_FLOOR:
  case A::REJECT_SIGNATURE:
  case A::REJECT_EXPIRED:
    return true;
  case A::REJECT_MEMBERSHIP:
  case A::REJECT_CONFLICT:
  case A::REJECT_DUPLICATE:
  case A::REJECT_FULL:
  case A::COINSTATE_UNAVAILABLE:
  case A::ACCEPTED:
    return false;
  }
  return false;
}

[[noreturn]] void ThrowMempoolReject(specie::mempool::AcceptResult r) {
  UniValue data(UniValue::VOBJ);
  data.pushKV("reject", AcceptReason(r));
  data.pushKV("terminal", AcceptRejectIsTerminal(r));
  UniValue err(UniValue::VOBJ);
  err.pushKV("code", static_cast<int>(RPC_TRANSACTION_REJECTED));
  err.pushKV("message", AcceptReason(r));
  err.pushKV("data", std::move(data));
  throw err;
}

[[noreturn]] void ThrowReleaseBatchReject(const specie::mempool::ReleaseAdmissionResult& r) {
  UniValue data(UniValue::VOBJ);
  data.pushKV("stage", r.stage);
  data.pushKV("abi_rc", static_cast<int64_t>(r.abi_rc));
  data.pushKV("tip_hash", r.tip_hash.ToString());
  data.pushKV("verdict", r.verdict);
  data.pushKV("batch_id", ToHex(r.batch_id.data(), 32));
  const bool retryable = r.local_fault || r.stage == "queue_full" || r.stage == "busy" || r.tip_reject;
  data.pushKV("retryable", retryable);

  UniValue err(UniValue::VOBJ);
  const int code = (r.stage == "decode") ? static_cast<int>(RPC_DESERIALIZATION_ERROR)
                   : (r.stage == "queue_full" || r.stage == "busy" || r.local_fault)
                       ? static_cast<int>(RPC_VERIFY_ERROR)
                       : static_cast<int>(RPC_VERIFY_REJECTED);
  err.pushKV("code", code);
  err.pushKV("message", r.stage + ": " + r.verdict);
  err.pushKV("data", std::move(data));
  throw err;
}

UniValue TxToJson(const specie::tx::SpecieTransaction& t, const specie::tx::Word& txid) {
  UniValue o(UniValue::VOBJ);
  o.pushKV("txid", HexWord(txid));
  o.pushKV("hash", HexWord(txid));
  o.pushKV("version", (int)t.version);
  const uint64_t size = specie::tx::Serialize(t).size();
  o.pushKV("size", size);
  o.pushKV("vsize", size);
  o.pushKV("weight", size * 4);
  o.pushKV("locktime", 0);
  UniValue vin(UniValue::VARR);
  for (const auto& in : t.inputs) {
    UniValue i(UniValue::VOBJ);
    i.pushKV("amount", (uint64_t)in.amount);
    i.pushKV("owner", HexWord(in.owner));
    i.pushKV("salt", HexWord(in.salt));
    specie_xmss::WireSignature ws;
    if (specie_xmss::deserialize(in.sig, ws))
      i.pushKV("leaf_index", (uint64_t)ws.leaf_index);
    vin.push_back(i);
  }
  o.pushKV("vin", vin);
  UniValue vout(UniValue::VARR);
  for (const auto& out : t.outputs) {
    UniValue j(UniValue::VOBJ);
    j.pushKV("amount", (uint64_t)out.amount);
    j.pushKV("owner", HexWord(out.owner));
    j.pushKV("salt", HexWord(out.salt));
    vout.push_back(j);
  }
  o.pushKV("vout", vout);
  return o;
}

double NetworkHashPS(specie::node::NodeContext& node, int lookup = 120, int height = -1) {
  const auto c = node.GetBlockchainInfo();
  const double steady = c.difficulty * 4294967296.0 / static_cast<double>(specie::consensus::BLOCK_INTERVAL_SECONDS);
  int end_h = (height >= 0 && height <= c.blocks) ? height : c.blocks;
  if (end_h <= 0)
    return 0.0;
  if (lookup <= 0 || lookup > end_h)
    lookup = end_h;
  LOCK(::cs_main);
  const auto end_hash = node.BlockHashAtHeightHex(end_h);
  const auto start_hash = node.BlockHashAtHeightHex(end_h - lookup);
  if (!end_hash || !start_hash)
    return steady;
  const auto eh = node.GetBlockHeaderInfo(*end_hash);
  const auto sh = node.GetBlockHeaderInfo(*start_hash);
  if (!eh.found || !sh.found)
    return steady;
  const int64_t timeDiff = eh.time - sh.time;
  const auto ew = uint256::FromHex(eh.chainwork);
  const auto sw = uint256::FromHex(sh.chainwork);
  if (timeDiff <= 0 || !ew || !sw)
    return steady;
  const arith_uint256 ework = UintToArith256(*ew), swork = UintToArith256(*sw);
  if (swork > ework)
    return steady;
  const arith_uint256 workDiff = ework - swork;
  return workDiff.getdouble() / static_cast<double>(timeDiff);
}

constexpr uint64_t DEFAULT_MAX_TX_FEE_RATE_PER_KVB = 100000;

uint64_t ParseMaxFeeRatePerKvB(const UniValue& p) {
  if (p.isNull())
    return DEFAULT_MAX_TX_FEE_RATE_PER_KVB;
  const int64_t v = p.getInt<int64_t>();
  if (v < 0)
    throw JSONRPCError(RPC_INVALID_PARAMETER, "maxfeerate must be >= 0 (units per kvB; 0 = no cap)");
  return static_cast<uint64_t>(v);
}

// The part of fee_max that maxfeerate caps: fee_max minus the security fee due at the next height. The
// security fee is mandatory and scales with input value, not bytes, so counting it would refuse valid
// large spends; the remainder is the size-driven congestion headroom a wallet could overpay.
uint64_t FeeMaxAboveSecFee(const specie::tx::SpecieTransaction& t, uint64_t next_height) {
  uint64_t sin = 0;
  for (const auto& in : t.inputs)
    sin += in.amount;
  const uint64_t sec = specie_sec_fee(next_height, sin);
  return t.fee_max > sec ? t.fee_max - sec : 0;
}

bool FeeExceedsMaxRate(uint64_t fee, uint64_t vsize, uint64_t maxfeerate_per_kvb) {
  if (maxfeerate_per_kvb == 0)
    return false;
  const unsigned __int128 max_fee = static_cast<unsigned __int128>(maxfeerate_per_kvb) * vsize / 1000u;
  return static_cast<unsigned __int128>(fee) > max_fee;
}

UniValue MempoolEntryVerbose(uint64_t fee, uint64_t vsize, bool replaceable) {
  UniValue o(UniValue::VOBJ);
  o.pushKV("vsize", vsize);
  o.pushKV("weight", vsize * 4);
  o.pushKV("fee", fee);
  UniValue fees(UniValue::VOBJ);
  fees.pushKV("base", fee);
  o.pushKV("fees", fees);
  o.pushKV("bip125-replaceable", replaceable);
  return o;
}

int64_t Percentile(std::vector<int64_t> v, double p) {
  if (v.empty())
    return 0;
  std::sort(v.begin(), v.end());
  return v[static_cast<size_t>(p * (v.size() - 1))];
}

RPCMethod getblockcount() {
  return RPCMethod{
      "getblockcount",
      "Returns the height of the most-work fully-validated chain.\nThe genesis block has height 0.\n",
      {},
      RPCResult{RPCResult::Type::NUM, "", "The current block count"},
      RPCExamples{HelpExampleCli("getblockcount", "") + HelpExampleRpc("getblockcount", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue { return EnsureNodeContext(req.context).Height(); }};
}

RPCMethod getbestblockhash() {
  return RPCMethod{"getbestblockhash",
                   "Returns the hash of the best (tip) block in the most-work fully-validated chain.\n",
                   {},
                   RPCResult{RPCResult::Type::STR_HEX, "", "the block hash, hex-encoded"},
                   RPCExamples{HelpExampleCli("getbestblockhash", "") + HelpExampleRpc("getbestblockhash", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     const std::string h = EnsureNodeContext(req.context).BestBlockHashHex();
                     if (h.empty())
                       throw JSONRPCError(RPC_INTERNAL_ERROR, "No chain tip");
                     return h;
                   }};
}

RPCMethod getaggregate() {
  return RPCMethod{
      "getaggregate",
      "Whether this node holds the Rule-aggproof aggregate for a block (keyed by the block/ancestor hash),\n"
      "and its size in bytes. Used to observe aggregate production and P2P relay.\n",
      {{"blockhash",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::NO,
        "The block (ancestor) hash the aggregate is keyed by"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::BOOL, "stored", "whether the aggregate is held by this node"},
                    {RPCResult::Type::NUM, "size", "the aggregate size in bytes (0 if not stored)"},
                }},
      RPCExamples{HelpExampleCli("getaggregate", "\"<blockhash>\"") +
                  HelpExampleRpc("getaggregate", "\"<blockhash>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        const auto sz = EnsureNodeContext(req.context).AggregateSizeForBlockHex(req.params[0].get_str());
        UniValue o(UniValue::VOBJ);
        o.pushKV("stored", sz.has_value());
        o.pushKV("size", sz ? static_cast<int64_t>(*sz) : 0);
        return o;
      }};
}

RPCMethod getaggregatebytes() {
  return RPCMethod{
      "getaggregatebytes",
      "The raw SAGG bytes (hex) of the Rule-aggproof aggregate this node holds for a block, keyed by the\n"
      "block/ancestor hash, or the highest held aggregate on the active chain when blockhash is omitted.\n"
      "The SAGG format is frozen (\"SAGG\" magic + version + proof-with-public-inputs bytes), so all\n"
      "public inputs are self-contained inside the envelope — export it to a light client, bridge, or\n"
      "explorer to verify or forward the point-in-time attestation for that height (agg(H) binds height\n"
      "H's state + genesis roots; agg(tip) cannot reveal them). Errors if not held here.\n",
      {{"blockhash",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "The block (ancestor) hash the aggregate is keyed by; omit for the highest held aggregate on the active "
        "chain"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR_HEX, "hash", "the block hash this aggregate covers"},
                    {RPCResult::Type::NUM, "height", "the block height this aggregate covers"},
                    {RPCResult::Type::STR_HEX, "aggregate", "the SAGG-encoded aggregate bytes (hex)"},
                    {RPCResult::Type::NUM, "size", "the aggregate size in bytes"},
                }},
      RPCExamples{HelpExampleCli("getaggregatebytes", "") + HelpExampleCli("getaggregatebytes", "\"<blockhash>\"") +
                  HelpExampleRpc("getaggregatebytes", "") + HelpExampleRpc("getaggregatebytes", "\"<blockhash>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        std::optional<specie::node::NodeContext::HeldAggregate> held;
        if (req.params[0].isNull()) {
          held = node.ActiveAggregateBytes();
          if (!held)
            throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY,
                               "No aggregate held on the active chain (not yet produced or relayed on this node)");
        } else {
          held = node.HeldAggregateForBlockHex(req.params[0].get_str());
          if (!held)
            throw JSONRPCError(
                RPC_INVALID_ADDRESS_OR_KEY,
                "No aggregate held for that block (unknown block, or not produced/relayed/retained on this node)");
        }
        UniValue o(UniValue::VOBJ);
        o.pushKV("hash", held->hash_hex);
        o.pushKV("height", held->height);
        o.pushKV("aggregate", HexStr(held->bytes));
        o.pushKV("size", static_cast<int64_t>(held->bytes.size()));
        return o;
      }};
}

RPCMethod getblockheadersbytes() {
  return RPCMethod{
      "getblockheadersbytes",
      "Concatenated hex of the 292-byte consensus headers for `count` blocks from `start_height` (capped at\n"
      "2000). One round trip for light-client header sync instead of n. Stops at the tip if the range runs\n"
      "past it — the returned `count` is how many were served.\n",
      {{"start_height", RPCArg::Type::NUM, RPCArg::Optional::NO, "the first block height"},
       {"count", RPCArg::Type::NUM, RPCArg::Optional::NO, "how many headers (capped at 2000)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR_HEX, "headers", "concatenated 292-byte headers (584 hex chars each)"},
                    {RPCResult::Type::NUM, "count", "the number of headers served"},
                    {RPCResult::Type::NUM, "start_height", "the first height served"},
                }},
      RPCExamples{HelpExampleCli("getblockheadersbytes", "1000 500") +
                  HelpExampleRpc("getblockheadersbytes", "1000, 500")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        const int start = req.params[0].getInt<int>();
        const int count = req.params[1].getInt<int>();
        const auto hex = EnsureNodeContext(req.context).HeadersBytesRange(start, count);
        if (!hex)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "start_height out of range (or count <= 0)");
        UniValue o(UniValue::VOBJ);
        o.pushKV("headers", *hex);
        o.pushKV("count", static_cast<int64_t>(hex->size() / (specie::consensus::HEADER_BYTES * 2)));
        o.pushKV("start_height", static_cast<int64_t>(start));
        return o;
      }};
}

RPCMethod getblockhash() {
  return RPCMethod{"getblockhash",
                   "Returns hash of block in best-block-chain at height provided.\n",
                   {{"height", RPCArg::Type::NUM, RPCArg::Optional::NO, "The height index"}},
                   RPCResult{RPCResult::Type::STR_HEX, "", "The block hash"},
                   RPCExamples{HelpExampleCli("getblockhash", "1000") + HelpExampleRpc("getblockhash", "1000")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     auto& node = EnsureNodeContext(req.context);
                     const int height = req.params[0].getInt<int>();
                     const std::optional<std::string> h = node.BlockHashAtHeightHex(height);
                     if (!h)
                       throw JSONRPCError(RPC_INVALID_PARAMETER, "Block height out of range");
                     return *h;
                   }};
}

RPCMethod waitfornewblock() {
  return RPCMethod{
      "waitfornewblock",
      "Waits for the chain tip to advance past the current tip, or until timeout.\n",
      {{"timeout", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "Time in milliseconds to wait (0 = no timeout)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR_HEX, "hash", "The blockhash of the current tip"},
                    {RPCResult::Type::NUM, "height", "The height of the current tip"},
                }},
      RPCExamples{HelpExampleCli("waitfornewblock", "1000") + HelpExampleRpc("waitfornewblock", "1000")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        static constexpr int kDefaultWaitMs = 30'000;
        static constexpr int kMaxWaitMs = 300'000;
        int timeout = req.params[0].isNull() ? kDefaultWaitMs : req.params[0].getInt<int>();
        if (timeout <= 0)
          timeout = kDefaultWaitMs;
        if (timeout > kMaxWaitMs)
          timeout = kMaxWaitMs;
        const int start = node.Height();
        int waited = 0;
        while (node.Height() <= start) {
          if (waited >= timeout)
            break;
          if (node.ShutdownWasRequested())
            break;
          std::this_thread::sleep_for(std::chrono::milliseconds(50));
          waited += 50;
        }
        UniValue r(UniValue::VOBJ);
        r.pushKV("hash", node.BestBlockHashHex());
        r.pushKV("height", node.Height());
        return r;
      }};
}

RPCMethod getcoin() {
  return RPCMethod{
      "getcoin",
      "Returns whether a coin commitment is live in the confirmed state tree at the current root.\n",
      {{"commitment",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::NO,
        "The 48-byte coin commitment (96 hex chars, per-limb little-endian, width-24)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::BOOL, "live", "true if the commitment is an unspent coin in the confirmed state"},
                }},
      RPCExamples{HelpExampleCli("getcoin", "\"<96-hex>\"") + HelpExampleRpc("getcoin", "\"<96-hex>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const std::vector<unsigned char> c = ParseHexV(req.params[0], "commitment");
        if (c.size() != 48)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "commitment must be 48 bytes (96 hex characters, width-24)");
        const int live = node.CoinIsLive(c.data());
        if (live < 0)
          throw JSONRPCError(RPC_INTERNAL_ERROR, "coin-state lookup failed");
        UniValue r(UniValue::VOBJ);
        r.pushKV("live", live == 1);
        return r;
      }};
}

RPCMethod sendrawtransaction() {
  return RPCMethod{
      "sendrawtransaction",
      "Submit a raw Specie transaction (hex) to the mempool. Returns its txid = dig(tx).\n"
      "\n"
      "On a mempool reject this throws error code -26 (RPC_TRANSACTION_REJECTED) with the message set to\n"
      "exactly one STABLE token (match it exactly, never by substring): tx-structure,\n"
      "bad-txns-conservation, min-fee-not-met, output-below-floor, change-below-floor, missing-or-spent-input,\n"
      "bad-signature, txn-mempool-conflict, txn-already-in-mempool, mempool-full, tx-expired. The set is\n"
      "append-only. A decode\n"
      "failure (-22), an over-fee (-26 max-fee-exceeded), or a not-ready node (-28) are separate codes.\n"
      "\n"
      "The same reject also carries a machine-readable error.data:\n"
      "  reject   the token above, so a caller never has to parse the human message\n"
      "  terminal true if NO forward chain progress can ever admit these bytes (structure, conservation,\n"
      "           fee, floor, signature, expiry) -> abandon and rebuild under a FRESH leaf (never re-sign\n"
      "           the bound leaf); after tx-expired wait until expiry_height + 128 before reusing the coin\n"
      "           (a reorg can un-expire it). false if the verdict depends on state that can change\n"
      "           (membership, conflict, duplicate, pool-full) -> keep and retry.\n",
      {{"hexstring", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "The hex-encoded transaction"},
       {"maxfeerate",
        RPCArg::Type::NUM,
        RPCArg::Optional::OMITTED,
        "Reject if fee_max less the security fee exceeds this rate (units per kvB; default 100000 = 0.1 coin/kvB).\n"
        "The security fee is excluded because it is mandatory and scales with value. 0 = no cap.",
        RPCArgOptions{.skip_type_check = true}}},
      RPCResult{RPCResult::Type::STR_HEX, "", "The transaction id (dig(tx))"},
      RPCExamples{HelpExampleCli("sendrawtransaction", "\"<hex>\"") +
                  HelpExampleRpc("sendrawtransaction", "\"<hex>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        LOCK(::cs_main);
        auto& node = EnsureNodeContext(req.context);
        const std::vector<unsigned char> b = ParseHexV(req.params[0], "hexstring");
        specie::tx::SpecieTransaction t;
        if (!specie::tx::Deserialize(std::vector<uint8_t>(b.begin(), b.end()), t))
          throw JSONRPCError(RPC_DESERIALIZATION_ERROR, "Transaction decode failed (non-canonical)");
        const uint64_t maxfeerate = ParseMaxFeeRatePerKvB(req.params[1]);
        const uint64_t next_h = static_cast<uint64_t>(node.Height() < 0 ? 0 : node.Height()) + 1;
        if (FeeExceedsMaxRate(FeeMaxAboveSecFee(t, next_h), specie::tx::Serialize(t).size(), maxfeerate))
          throw JSONRPCError(RPC_VERIFY_REJECTED, "max-fee-exceeded (set maxfeerate=0 to override)");
        const auto r = node.Mempool().Accept(t);
        if (r == specie::mempool::AcceptResult::COINSTATE_UNAVAILABLE)
          throw JSONRPCError(RPC_IN_WARMUP, "Node is not ready: coin state unavailable");
        if (r != specie::mempool::AcceptResult::ACCEPTED)
          ThrowMempoolReject(r);
        specie::tx::Word id{};
        if (!specie::tx::Txid(t,
                              node.SigningNetworkId(),
                              static_cast<uint64_t>(node.Height() < 0 ? 0 : node.Height()) + 1,
                              id))
          throw JSONRPCError(RPC_INTERNAL_ERROR, "txid");
        node.RelayTx(id);
        return HexWord(id);
      }};
}

RPCMethod getrawmempool() {
  return RPCMethod{"getrawmempool",
                   "Returns all transaction ids in the mempool (verbose=false) or a txid->entry object map\n"
                   "(verbose=true), like Bitcoin.\n",
                   {{"verbose",
                     RPCArg::Type::BOOL,
                     RPCArg::Default{false},
                     "true for a txid->entry object map",
                     RPCArgOptions{.skip_type_check = true}}},
                   RPCResult{RPCResult::Type::ANY, "", "txid array, or a txid->entry object map"},
                   RPCExamples{HelpExampleCli("getrawmempool", "true") + HelpExampleRpc("getrawmempool", "true")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     LOCK(::cs_main);
                     auto& node = EnsureNodeContext(req.context);
                     const UniValue& vp = req.params[0];
                     const bool verbose = vp.isNull() ? false : (vp.isNum() ? vp.getInt<int>() != 0 : vp.get_bool());
                     if (!verbose) {
                       UniValue arr(UniValue::VARR);
                       for (const auto& id : node.Mempool().Txids())
                         arr.push_back(HexWord(id));
                       return arr;
                     }
                     UniValue o(UniValue::VOBJ);
                     for (const auto& e : node.Mempool().CollectMetaRanked(~size_t{0}))
                       o.pushKV(HexWord(e.txid), MempoolEntryVerbose(e.fee, e.bytes, false));
                     return o;
                   }};
}

RPCMethod getmempoolentry() {
  return RPCMethod{
      "getmempoolentry",
      "Returns mempool data for a transaction: fee, vsize/weight, fees{base}, replaceability.\n",
      {{"txid", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "The transaction id"}},
      RPCResult{RPCResult::Type::ANY, "", "the mempool entry object"},
      RPCExamples{HelpExampleCli("getmempoolentry", "\"<txid>\"") + HelpExampleRpc("getmempoolentry", "\"<txid>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        LOCK(::cs_main);
        auto& node = EnsureNodeContext(req.context);
        const auto id = WordFromHexParam(req.params[0], "txid");
        uint64_t fee = 0;
        bool repl = false;
        if (!node.Mempool().EntryInfo(id, fee, repl))
          throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "Transaction not in mempool");
        specie::tx::SpecieTransaction t;
        const uint64_t vsize = node.Mempool().Get(id, t) ? specie::tx::Serialize(t).size() : 0;
        UniValue o = MempoolEntryVerbose(fee, vsize, repl);
        o.pushKV("replaceable", repl);
        return o;
      }};
}

RPCMethod getrawtransaction() {
  return RPCMethod{"getrawtransaction",
                   "Return a transaction. verbose=false: hex; verbose=true: decoded (openings). Searches the mempool\n"
                   "first, then the confirmed-tx index — an in-memory window over recent blocks, backed by a durable\n"
                   "txid->block record so transactions confirmed in earlier sessions are still found. A confirmed hit\n"
                   "also carries blockhash, height, confirmations and blocktime. A transaction on a branch that was\n"
                   "reorged away is reported as absent, not confirmed.\n",
                   {{"txid", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "The transaction id"},
                    {"verbose",
                     RPCArg::Type::BOOL,
                     RPCArg::Optional::OMITTED,
                     "true/1 for a decoded object (bool or number accepted)",
                     RPCArgOptions{.skip_type_check = true}}},
                   RPCResult{RPCResult::Type::ANY, "", "hex string, or the decoded transaction object"},
                   RPCExamples{HelpExampleCli("getrawtransaction", "\"<txid>\" true") +
                               HelpExampleRpc("getrawtransaction", "\"<txid>\", true")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     LOCK(::cs_main);
                     auto& node = EnsureNodeContext(req.context);
                     const auto id = WordFromHexParam(req.params[0], "txid");
                     const UniValue& vp = req.params[1];
                     const bool verbose = vp.isNull() ? false : (vp.isNum() ? vp.getInt<int>() != 0 : vp.get_bool());
                     specie::tx::SpecieTransaction t;
                     if (node.Mempool().Get(id, t)) {
                       const auto bytes = specie::tx::Serialize(t);
                       if (!verbose)
                         return ToHex(bytes.data(), bytes.size());
                       UniValue o = TxToJson(t, id);
                       o.pushKV("hex", ToHex(bytes.data(), bytes.size()));
                       o.pushKV("confirmations", 0);
                       return o;
                     }
                     specie::node::NodeContext::ConfirmedTx ct;
                     const auto result = node.GetConfirmedTx(id, ct);
                     if (result == specie::node::NodeContext::LookupResult::StorageError)
                       throw JSONRPCError(RPC_DATABASE_ERROR, "Cannot read the indexed transaction's block body");
                     if (result == specie::node::NodeContext::LookupResult::Found) {
                       const auto bytes = specie::tx::Serialize(ct.tx);
                       if (!verbose)
                         return ToHex(bytes.data(), bytes.size());
                       UniValue o = TxToJson(ct.tx, id);
                       o.pushKV("hex", ToHex(bytes.data(), bytes.size()));
                       o.pushKV("blockhash", ct.block_hash_hex);
                       o.pushKV("height", ct.height);
                       const auto bh = node.GetBlockHeaderInfo(ct.block_hash_hex);
                       if (bh.found) {
                         o.pushKV("confirmations", bh.confirmations);
                         o.pushKV("blocktime", bh.time);
                         o.pushKV("time", bh.time);
                       }
                       return o;
                     }
                     throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "No such transaction (mempool or confirmed)");
                   }};
}

void RequireBlockBody(specie::node::NodeContext& node,
                      const std::string& hash,
                      specie::tx::BlockBody& body,
                      int& height) {
  const auto result = node.GetBlockBodyForServing(hash, body, height);
  if (result == specie::node::NodeContext::LookupResult::StorageError)
    throw JSONRPCError(RPC_DATABASE_ERROR, "Cannot read or verify the stored block body");
  if (result == specie::node::NodeContext::LookupResult::NotFound)
    throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "Block not found");
}

RPCMethod getblock() {
  return RPCMethod{
      "getblock",
      "Returns block data for the given block hash. verbosity 0: the raw serialized block as hex\n"
      "(header ‖ CompactSize(body) ‖ body — the P2P wire form). verbosity 1/2 are a JSON SUPERSET of\n"
      "getblockheader: all header/metadata fields inlined, plus the block contents (coinbase[],\n"
      "post-ramp bridge releases[], and tx[] as 1: txids or 2: decoded txs/openings). (In-session\n"
      "index; see getblockhash for hashes.)\n",
      {{"blockhash", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "The block hash"},
       {"verbosity", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "0 (raw hex), 1 (txids, default) or 2 (decoded)"}},
      RPCResult{RPCResult::Type::ANY, "", "the block object (header fields ‖ size ‖ coinbase[] ‖ releases[] ‖ tx[])"},
      RPCExamples{HelpExampleCli("getblock", "\"<hash>\" 2") + HelpExampleRpc("getblock", "\"<hash>\", 2")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const std::string hh = req.params[0].get_str();
        specie::tx::BlockBody body;
        int height = 0;
        RequireBlockBody(node, hh, body, height);
        const int verbosity = req.params[1].isNull() ? 1 : req.params[1].getInt<int>();
        if (verbosity == 0) {
          const auto hi = node.GetBlockHeaderInfo(hh);
          if (!hi.found)
            throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "Block header not found");
          std::vector<uint8_t> raw = ParseHex(hi.header_hex);
          const std::vector<uint8_t> bb =
              body.coinbase.empty() ? std::vector<uint8_t>{} : specie::tx::SerializeBlockBody(body);
          const uint64_t n = bb.size();
          if (n < 0xFD)
            raw.push_back(static_cast<uint8_t>(n));
          else if (n <= 0xFFFF) {
            raw.push_back(0xFD);
            raw.push_back(n & 0xFF);
            raw.push_back((n >> 8) & 0xFF);
          } else if (n <= 0xFFFFFFFFULL) {
            raw.push_back(0xFE);
            for (int i = 0; i < 4; ++i)
              raw.push_back((n >> (8 * i)) & 0xFF);
          } else {
            raw.push_back(0xFF);
            for (int i = 0; i < 8; ++i)
              raw.push_back((n >> (8 * i)) & 0xFF);
          }
          raw.insert(raw.end(), bb.begin(), bb.end());
          return UniValue(HexStr(raw));
        }
        UniValue o(UniValue::VOBJ);
        o.pushKV("hash", hh);
        const auto h = node.GetBlockHeaderInfo(hh);
        if (h.found) {
          o.pushKV("confirmations", h.confirmations);
          o.pushKV("height", h.height);
          o.pushKV("version", h.version);
          o.pushKV("versionHex", strprintf("%08x", static_cast<uint32_t>(h.version)));
          o.pushKV("payloadroot", h.payloadroot);
          o.pushKV("stateroot", h.stateroot);
          o.pushKV("ringroot", h.ringroot);
          o.pushKV("executionroot", h.executionroot);
          o.pushKV("hashpow", h.hashpow);
          o.pushKV("rulesversion", h.rulesversion);
          o.pushKV("extranonce", static_cast<std::uint64_t>(h.extranonce));
          o.pushKV("time", h.time);
          o.pushKV("mediantime", h.mediantime);
          o.pushKV("nonce", h.nonce);
          o.pushKV("bits", strprintf("%08x", static_cast<uint32_t>(h.bits)));
          o.pushKV("difficulty", h.difficulty);
          o.pushKV("chainwork", h.chainwork);
          o.pushKV("nTx", h.ntx);
          if (!h.previousblockhash.empty())
            o.pushKV("previousblockhash", h.previousblockhash);
          if (!h.nextblockhash.empty())
            o.pushKV("nextblockhash", h.nextblockhash);
        } else {
          o.pushKV("height", height);
        }
        const uint64_t body_size = body.coinbase.empty() ? 0 : specie::tx::SerializeBlockBody(body).size();
        // The serialized block, as verbosity 0 returns it: header, compact-size body length, body.
        const uint64_t len_prefix = body_size < 0xFD ? 1 : body_size <= 0xFFFF ? 3 : body_size <= 0xFFFFFFFFULL ? 5 : 9;
        const uint64_t size = static_cast<uint64_t>(specie::consensus::HEADER_BYTES) + len_prefix + body_size;
        o.pushKV("size", size);
        o.pushKV("strippedsize", size);
        o.pushKV("weight", size * 4);
        UniValue cbarr(UniValue::VARR);
        for (uint32_t j = 0; j < body.coinbase.size(); ++j) {
          const auto& co = body.coinbase[j];
          UniValue c(UniValue::VOBJ);
          c.pushKV("index", (uint64_t)j);
          c.pushKV("amount", (uint64_t)co.amount);
          c.pushKV("owner", HexWord(co.owner));
          c.pushKV("salt", HexWord(specie::tx::CoinbaseSalt((uint64_t)height, j)));
          cbarr.push_back(c);
        }
        o.pushKV("coinbase", cbarr);
        UniValue relarr(UniValue::VARR);
        if (height > static_cast<int64_t>(specie::consensus::AGG_LAG)) {
          for (uint32_t j = 0; j < body.releases.size(); ++j) {
            const auto& r = body.releases[j];
            specie::consensus::ReleaseEffect eff;
            if (specie::consensus::CheckRelease(r, static_cast<uint64_t>(height), eff) !=
                specie::consensus::ReleaseGateError::Ok)
              continue;
            const auto salt = specie::consensus::ReleaseSalt(r.nf);
            UniValue ro(UniValue::VOBJ);
            ro.pushKV("index", (uint64_t)j);
            ro.pushKV("chain_id", HexWord(r.chain_id));
            ro.pushKV("gross", (uint64_t)eff.gross);
            ro.pushKV("fee", (uint64_t)eff.fee);
            ro.pushKV("amount", (uint64_t)eff.net);
            ro.pushKV("owner", HexWord(r.dest));
            ro.pushKV("nf", HexWord(r.nf));
            ro.pushKV("salt", HexWord(salt));
            ro.pushKV("commitment", HexWord(eff.coin));
            relarr.push_back(ro);
          }
        }
        o.pushKV("releases", relarr);
        UniValue txarr(UniValue::VARR);
        for (const auto& tx : body.txs) {
          specie::tx::Word id{};
          if (!specie::tx::Txid(tx, node.SigningNetworkId(), static_cast<uint64_t>(height < 0 ? 0 : height), id))
            continue;
          if (verbosity >= 2)
            txarr.push_back(TxToJson(tx, id));
          else
            txarr.push_back(HexWord(id));
        }
        o.pushKV("tx", txarr);
        return o;
      }};
}

RPCMethod getblocktemplate() {
  return RPCMethod{
      "getblocktemplate",
      "Returns a block template built from the current tip + mempool (external mining, 12-limb words).\n"
      "The coinbase (body leaf 0) pays `owner` 'coinbasevalue' = emission(height) + Σsec_fee +\n"
      "Σrelease_fee and is already baked into 'body' + 'stateroot' (the node owns R' because the\n"
      "coinbase salt is consensus-derived). NOTE it is not emission + all fees: the REALIZED\n"
      "(congestion) fee is BURNED and reaches no output, while security and release fees go to the\n"
      "coinbase.\n"
      "\n"
      "The miner MUST commit ALL FIVE roots into the header — 'stateroot', 'payloadroot',\n"
      "'ringroot', 'executionroot' and 'bridgeroot' — plus 'basefee'. Committing only\n"
      "some of them builds a header this chain rejects. Then roll nNonce/extraNonce for PoW and\n"
      "call submitblock(header ‖ body). Every one of those fields is roll-invariant, as is the\n"
      "coinbase, so the whole template survives the grind unchanged.\n",
      {{"owner",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::NO,
        "the 48-byte coinbase owner Word (96 hex chars, width-24) — who the block subsidy + fees pay"},
       {"split_owner",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "optional 48-byte secondary coinbase owner Word (96 hex chars) for a two-output reward split"},
       {"split_bps",
        RPCArg::Type::NUM,
        RPCArg::Optional::OMITTED,
        "optional secondary reward share in basis points (1..9999; required with split_owner)"}},
      RPCResult{RPCResult::Type::ANY, "", "the block template object"},
      RPCExamples{HelpExampleCli("getblocktemplate", "\"<96-hex owner>\"") +
                  HelpExampleCli("getblocktemplate", "\"<96-hex owner>\" \"<96-hex split_owner>\" 200") +
                  HelpExampleRpc("getblocktemplate", "\"<96-hex owner>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const specie::tx::Word owner = WordFromHexParam(req.params[0], "owner");
        if (!specie::tx::IsCanonicalWord(owner))
          throw JSONRPCError(
              RPC_INVALID_PARAMETER,
              "owner is not a canonical Word (each 4-byte little-endian limb must be below the field modulus)");
        specie::node::CoinbaseSplit split{};
        const bool has_split_owner = !req.params[1].isNull();
        const bool has_split_bps = !req.params[2].isNull();
        if (has_split_owner != has_split_bps)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "split_owner and split_bps must be provided together");
        if (has_split_owner) {
          split.owner = WordFromHexParam(req.params[1], "split_owner");
          if (!specie::tx::IsCanonicalWord(split.owner))
            throw JSONRPCError(
                RPC_INVALID_PARAMETER,
                "split_owner is not a canonical Word (each 4-byte little-endian limb must be below the field modulus)");
          const int64_t bps = req.params[2].getInt<int64_t>();
          if (bps < 1 || bps > 9999)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "split_bps must be between 1 and 9999");
          split.bps = static_cast<uint32_t>(bps);
        }
        const auto t = node.GetBlockTemplate(owner, split);
        if (!t)
          throw JSONRPCError(RPC_INTERNAL_ERROR, "no chain tip");
        UniValue o(UniValue::VOBJ);
        o.pushKV("previousblockhash", t->prev_hash_hex);
        o.pushKV("height", t->height);
        o.pushKV("bits", strprintf("%08x", static_cast<uint32_t>(t->bits)));
        o.pushKV("target", TargetHexFromBits(static_cast<uint32_t>(t->bits)));
        o.pushKV("curtime", (int64_t)t->curtime);
        {
          const auto ph = node.GetBlockHeaderInfo(t->prev_hash_hex);
          if (ph.found)
            o.pushKV("mintime", ph.mediantime + 1);
        }
        o.pushKV("stateroot", t->stateroot_hex);
        o.pushKV("payloadroot", t->payloadroot_hex);
        o.pushKV("ringroot", t->ringroot_hex);
        o.pushKV("executionroot", t->executionroot_hex);
        o.pushKV("bridgeroot", t->bridgeroot_hex);
        o.pushKV("coinbasevalue", (int64_t)t->coinbase_value);
        o.pushKV("split_applied", t->split_applied);
        o.pushKV("basefee", (int64_t)t->base_fee);
        UniValue txs(UniValue::VARR);
        for (const auto& h : t->tx_hex)
          txs.push_back(h);
        o.pushKV("transactions", txs);
        o.pushKV("body", t->body_hex);
        UniValue nr(UniValue::VOBJ);
        nr.pushKV("min", (int64_t)t->nonce_min);
        nr.pushKV("max", (int64_t)t->nonce_max);
        o.pushKV("noncerange", nr);
        o.pushKV("extranoncerange", "0000000000000000-ffffffffffffffff");
        o.pushKV("coinbase_roll_invariant", true);
        return o;
      }};
}

RPCMethod submitblock() {
  return RPCMethod{
      "submitblock",
      "Submit a mined block (hex: 292-byte header ‖ block body). Bitcoin-style result: null on\n"
      "accept, or a string reason ('inconclusive' for an unknown parent, 'rejected' for a\n"
      "consensus failure). Only malformed hex throws an RPC error.\n",
      {{"blockhex", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the 292-byte header followed by the block body"}},
      RPCResult{RPCResult::Type::ANY, "", "null on success, else a rejection-reason string"},
      RPCExamples{HelpExampleCli("submitblock", "\"<hex>\"") + HelpExampleRpc("submitblock", "\"<hex>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const std::vector<unsigned char> b = ParseHexV(req.params[0], "blockhex");
        std::vector<uint8_t> raw(b.begin(), b.end());
        // RPC compatibility for getblock verbosity-0 output (header || minimal CompactSize(|body|) || body):
        // strip ONLY a minimal CompactSize prefix whose declared length matches the remaining bytes.
        // Non-minimal prefixes (e.g. 0xFD for < 0xFD, 0xFE for <= 0xFFFF, or 0xFF) are never stripped.
        constexpr size_t kHdr = CBlockHeader::HEADER_SIZE;
        if (raw.size() > kHdr) {
          const uint8_t fb = raw[kHdr];
          uint64_t declared = 0;
          size_t prefix = 0;
          bool minimal = false;
          if (fb >= 2 && fb < 0xFD) {
            declared = fb;
            prefix = 1;
            minimal = true;
          } else if (fb == 0xFD && raw.size() >= kHdr + 3) {
            declared = static_cast<uint64_t>(raw[kHdr + 1]) | (static_cast<uint64_t>(raw[kHdr + 2]) << 8);
            prefix = 3;
            minimal = (declared >= 0xFD);
          } else if (fb == 0xFE && raw.size() >= kHdr + 5) {
            for (int i = 0; i < 4; ++i)
              declared |= static_cast<uint64_t>(raw[kHdr + 1 + i]) << (8 * i);
            prefix = 5;
            minimal = (declared > 0xFFFF);
          }
          if (minimal && prefix != 0 && declared == raw.size() - kHdr - prefix) {
            raw.erase(raw.begin() + static_cast<std::ptrdiff_t>(kHdr),
                      raw.begin() + static_cast<std::ptrdiff_t>(kHdr + prefix));
          }
        }
        return specie::rpc::SubmitBlockReply(node.SubmitBlock(raw));
      }};
}

RPCMethod generatetoowner() {
  return RPCMethod{
      "generatetoowner",
      "REGTEST ONLY. Mine `nblocks` blocks whose coinbase (body leaf 0) pays the given owner Word,\n"
      "at INSERT-AT-H (the minted coin is live in R immediately, spendable next block). Real Blake3\n"
      "PoW like every mint path — regtest's target is simply trivial. Coinbase value =\n"
      "emission(height); derived salt s_j = h2([height,0^11],[j,0^11]).\n"
      "Owner is a raw 48-byte owner Word (per-limb LE hex), NOT a bech32m address — address\n"
      "decoding stays in walletd. Refused off regtest.\n",
      {{"owner",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::NO,
        "the 48-byte coinbase owner Word (96 hex chars, width-24)"},
       {"nblocks", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "how many blocks to mine (default 1)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::ARR,
                     "blocks",
                     "the mined block hashes, in order",
                     {{RPCResult::Type::STR_HEX, "", "block hash"}}},
                    {RPCResult::Type::NUM, "height", "the tip height after mining"},
                }},
      RPCExamples{HelpExampleCli("generatetoowner", "\"<96-hex owner>\" 1") +
                  HelpExampleRpc("generatetoowner", "\"<96-hex owner>\", 1")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        if (!node.IsRegtest())
          throw JSONRPCError(RPC_METHOD_NOT_FOUND, "generatetoowner is regtest-only");
        const specie::tx::Word owner = WordFromHexParam(req.params[0], "owner");
        if (!specie::tx::IsCanonicalWord(owner))
          throw JSONRPCError(
              RPC_INVALID_PARAMETER,
              "owner is not a canonical Word (each 4-byte little-endian limb must be below the field modulus)");
        int nblocks = req.params[1].isNull() ? 1 : req.params[1].getInt<int>();
        if (nblocks < 1)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "nblocks must be >= 1");
        UniValue blocks(UniValue::VARR);
        for (int i = 0; i < nblocks; ++i) {
          if (node.ShutdownWasRequested())
            break;
          const uint64_t height = static_cast<uint64_t>(node.Height()) + 1;
          if (node.GetAggproofStatus().enforce && node.Proving()) {
            const int need = static_cast<int>(height) - static_cast<int>(specie::consensus::AGG_LAG);
            if (need > 0)
              node.WaitForProducerHeight(need);
          }
          if (node.ShutdownWasRequested())
            break;
          const uint64_t value = specie::tx::Emission(height);
          if (!node.ConnectCoinbaseBlock({{value, owner}})) {
            // A stop request aborts the PoW grind; return the blocks mined so far, not an error.
            if (node.ShutdownWasRequested())
              break;
            throw JSONRPCError(RPC_INTERNAL_ERROR, "ConnectCoinbaseBlock failed");
          }
          blocks.push_back(node.BestBlockHashHex());
        }
        UniValue o(UniValue::VOBJ);
        o.pushKV("blocks", blocks);
        o.pushKV("height", node.Height());
        return o;
      }};
}

RPCMethod generateblock() {
  return RPCMethod{
      "generateblock",
      "REGTEST ONLY. Mine ONE block that carries BOTH a coinbase paying `owner` AND mempool\n"
      "transactions (real Blake3 PoW; regtest's target is trivial). Coinbase value =\n"
      "emission(height) + Σsec_fee — the SECURITY fee only. The REALIZED (congestion) fee is\n"
      "BURNED and reaches no output. With no\n"
      "`txids`, includes the full feerate-ranked mempool template; otherwise ONLY the named\n"
      "mempool txs (each must currently be in the mempool). Drains the included txs on success.\n"
      "Owner is a raw 48-byte owner Word (per-limb LE hex), NOT a bech32m address. Refused off\n"
      "regtest. (The harness analog of Bitcoin's generateblock; getblocktemplate/submitblock is\n"
      "the real PoW path.)\n",
      {{"owner",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::NO,
        "the 48-byte coinbase owner Word (96 hex chars, width-24)"},
       {"txids",
        RPCArg::Type::ARR,
        RPCArg::Optional::OMITTED,
        "mempool txids to include (default: the full feerate template)",
        {{"txid",
          RPCArg::Type::STR_HEX,
          RPCArg::Optional::OMITTED,
          "a mempool transaction id (96 hex chars, width-24)"}}}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR_HEX, "hash", "the mined block hash"},
                    {RPCResult::Type::NUM, "height", "the tip height after mining"},
                }},
      RPCExamples{HelpExampleCli("generateblock", "\"<96-hex owner>\" '[\"<txid>\"]'") +
                  HelpExampleRpc("generateblock", "\"<96-hex owner>\", [\"<txid>\"]")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        if (!node.IsRegtest())
          throw JSONRPCError(RPC_METHOD_NOT_FOUND, "generateblock is regtest-only");
        const specie::tx::Word owner = WordFromHexParam(req.params[0], "owner");
        if (!specie::tx::IsCanonicalWord(owner))
          throw JSONRPCError(
              RPC_INVALID_PARAMETER,
              "owner is not a canonical Word (each 4-byte little-endian limb must be below the field modulus)");
        std::vector<specie::tx::Word> txids;
        if (!req.params[1].isNull()) {
          const UniValue& arr = req.params[1].get_array();
          for (size_t i = 0; i < arr.size(); ++i)
            txids.push_back(WordFromHexParam(arr[i], "txid"));
        }
        std::string hash;
        if (node.GenerateBlock(owner, txids, hash) != specie::node::NodeContext::MintOutcome::Connected)
          throw JSONRPCError(RPC_INTERNAL_ERROR, "GenerateBlock failed (unknown txid or block did not connect)");
        UniValue o(UniValue::VOBJ);
        o.pushKV("hash", hash);
        o.pushKV("height", node.Height());
        return o;
      }};
}

RPCMethod submitreleaseblock() {
  return RPCMethod{
      "submitreleaseblock",
      "TEST/RELAYER PATH (refused on mainnet). Mine ONE block carrying a single op-4 RELEASE (bridge-IN) and\n"
      "its batch-proof witness, then submit it through the full connect path so the REAL connect-time\n"
      "release-verify gate fires (on testnet m_require_release_verify is true). Releases never come from the\n"
      "mempool — a relayer supplies the payload — so this is the entry that drives one onto a live chain. The\n"
      "named chain MUST already be registered (op-5) with the params the witness binds, and its reserve\n"
      "funded (op-3) by >= gross, or the block is rejected at connect (a bad proof -> 'rejected').\n"
      "Returns submitblock's reason contract in `result` (null on accept) plus `hash`/`height` on accept.\n"
      "With `extra`, the block carries more releases on the same chain after the first; `batches` splits all\n"
      "of them into batch witnesses of the given sizes (default: one batch), each witness carrying the same\n"
      "proof, vk and param_words. The assembler places every released coin, so each `index` is advisory.\n",
      {{"owner", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the 48-byte coinbase owner Word (96 hex)"},
       {"chain_id", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the registered source chain_id (96 hex)"},
       {"gross",
        RPCArg::Type::NUM,
        RPCArg::Optional::NO,
        "gross release amount in units (the reserve is debited this; the coinbase takes the release fee and dest\n"
        "gets the rest)"},
       {"dest", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "recipient owner Word (96 hex)"},
       {"nf", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the burn nullifier Word (96 hex)"},
       {"proof", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the batch proof bytes (hex)"},
       {"vk", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the wrap verifying-key bytes (hex)"},
       {"param_words",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::NO,
        "the 5 RegParams Words, 5x48 = 240 bytes (480 hex)"},
       {"index",
        RPCArg::Type::NUM,
        RPCArg::Optional::OMITTED,
        "placement slot the released coin is written to (default 0)"},
       {"extra",
        RPCArg::Type::ARR,
        RPCArg::Optional::OMITTED,
        "more releases on the same chain, in block order after the first",
        {{"",
          RPCArg::Type::OBJ,
          RPCArg::Optional::OMITTED,
          "",
          {{"gross", RPCArg::Type::NUM, RPCArg::Optional::NO, "gross release amount in units"},
           {"dest", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "recipient owner Word (96 hex)"},
           {"nf", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the burn nullifier Word (96 hex)"}}}}},
       {"batches",
        RPCArg::Type::ARR,
        RPCArg::Optional::OMITTED,
        "batch sizes in order, summing to the number of releases (default: one batch of all)",
        {{"b_cnt", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "releases in this batch"}}}},
      RPCResult{RPCResult::Type::ANY,
                "",
                "an object {result, hash?, height?}: `result` is null on accept, "
                "else a submitblock rejection-reason string; `hash`/`height` are present only on accept"},
      RPCExamples{HelpExampleCli(
          "submitreleaseblock",
          "\"<owner>\" \"<chain_id>\" 40000 \"<dest>\" \"<nf>\" \"<proof>\" \"<vk>\" \"<param_words>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        if (!node.IsRegtest() && !node.IsTestnet())
          throw JSONRPCError(RPC_METHOD_NOT_FOUND, "submitreleaseblock is refused on mainnet (test/relayer path)");
        const specie::tx::Word owner = CanonicalWordFromHexParam(req.params[0], "owner");
        specie::tx::BlockRelease r;
        r.chain_id = CanonicalWordFromHexParam(req.params[1], "chain_id");
        const int64_t gross = req.params[2].getInt<int64_t>();
        if (gross < 0)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "amount must be >= 0");
        r.gross = static_cast<uint64_t>(gross);
        r.dest = CanonicalWordFromHexParam(req.params[3], "dest");
        r.nf = CanonicalWordFromHexParam(req.params[4], "nf");
        r.index = req.params[8].isNull() ? 0u : static_cast<uint32_t>(req.params[8].getInt<int64_t>());
        std::vector<specie::tx::BlockRelease> releases{r};
        if (!req.params[9].isNull()) {
          for (const UniValue& e : req.params[9].get_array().getValues()) {
            specie::tx::BlockRelease x;
            x.chain_id = r.chain_id;
            const int64_t g = e.find_value("gross").getInt<int64_t>();
            if (g < 0)
              throw JSONRPCError(RPC_INVALID_PARAMETER, "extra: gross must be >= 0");
            x.gross = static_cast<uint64_t>(g);
            x.dest = CanonicalWordFromHexParam(e.find_value("dest"), "extra.dest");
            x.nf = CanonicalWordFromHexParam(e.find_value("nf"), "extra.nf");
            releases.push_back(x);
          }
        }
        std::vector<uint32_t> b_cnts;
        if (req.params[10].isNull()) {
          b_cnts.push_back(static_cast<uint32_t>(std::min<size_t>(releases.size(), UINT32_MAX)));
        } else {
          for (const UniValue& v : req.params[10].get_array().getValues()) {
            const int64_t n = v.getInt<int64_t>();
            if (n < 0 || n > static_cast<int64_t>(UINT32_MAX))
              throw JSONRPCError(RPC_INVALID_PARAMETER, "batches: each size must be a u32");
            b_cnts.push_back(static_cast<uint32_t>(n));
          }
        }
        specie::tx::ReleaseWitness w;
        w.b_cnt = 1;
        {
          const std::vector<unsigned char> pb = ParseHexV(req.params[5], "proof");
          w.proof.assign(pb.begin(), pb.end());
        }
        {
          const std::vector<unsigned char> vb = ParseHexV(req.params[6], "vk");
          w.vk.assign(vb.begin(), vb.end());
        }
        {
          const std::vector<unsigned char> pw = ParseHexV(req.params[7], "param_words");
          if (pw.size() != specie::tx::pw::COUNT * 48)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "param_words must be 5x48 = 240 bytes (480 hex)");
          for (size_t i = 0; i < specie::tx::pw::COUNT; ++i) {
            std::copy(pw.begin() + i * 48, pw.begin() + (i + 1) * 48, w.params[i].begin());
            RequireCanonicalWord(w.params[i], "param_words");
          }
        }
        std::vector<specie::tx::ReleaseWitness> witnesses;
        for (const uint32_t n : b_cnts) {
          witnesses.push_back(w);
          witnesses.back().b_cnt = n;
        }
        auto bytes = node.AssembleTemplateBlockBytesWithReleases(owner, releases, witnesses);
        if (!bytes)
          throw JSONRPCError(
              RPC_INVALID_PARAMETER,
              "assembly refused: the releases are unassemblable (invalid bridge op, over the per-block ceiling, "
              "a batch split that is empty, over MAX_RELEASE_BATCHES or not covering every release, or at a ramp "
              "height h <= AGG_LAG)");
        const auto outcome = node.GrindAndSubmitTemplate(*bytes);
        UniValue o(UniValue::VOBJ);
        o.pushKV("result", specie::rpc::SubmitBlockReply(outcome));
        if (outcome == specie::chainstate::BlockSubmitOutcome::CONNECTED) {
          o.pushKV("hash", node.BestBlockHashHex());
          o.pushKV("height", node.Height());
        }
        return o;
      }};
}

RPCMethod stagerelease() {
  return RPCMethod{
      "stagerelease",
      "TEST/RELAYER PATH (refused on mainnet). STAGE a single op-4 RELEASE (bridge-IN) + its batch-proof\n"
      "witness for the built-in miner (-mine) to include in the NEXT block this node mines, then return\n"
      "immediately. Unlike submitreleaseblock (which grinds synchronously and can't win a PoW race on a live\n"
      "multi-miner chain), the miner grinds cs_main-released and re-templates on tip moves, so the release\n"
      "lands at the node's natural mining cadence. The named chain MUST already be registered (op-5) with the\n"
      "params the witness binds and its reserve funded (op-3) by >= gross. The stage is dry-run\n"
      "assembled here (ceiling/ramp/op-validity); the authoritative proof verify runs at connect when mined.\n"
      "Poll getbridgemembership on new blocks for the op_type=4 leaf to confirm it landed. The stage is cleared\n"
      "on a SUCCESSFUL connect; if connect REJECTS the release (bad proof) the node drops it automatically so the\n"
      "miner is not wedged — dry-run the verdict first with verifyrelease, and clearstagedreleases unstages manually.\n",
      {{"owner",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::NO,
        "the 48-byte coinbase owner Word (96 hex) used for the dry-run"},
       {"chain_id", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the registered source chain_id (96 hex)"},
       {"gross",
        RPCArg::Type::NUM,
        RPCArg::Optional::NO,
        "gross release amount in units (the reserve is debited this; the coinbase takes the release fee and dest\n"
        "gets the rest)"},
       {"dest", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "recipient owner Word (96 hex)"},
       {"nf", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the burn nullifier Word (96 hex)"},
       {"proof", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the batch proof bytes (hex)"},
       {"vk", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the wrap verifying-key bytes (hex)"},
       {"param_words",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::NO,
        "the 5 RegParams Words, 5x48 = 240 bytes (480 hex)"},
       {"index",
        RPCArg::Type::NUM,
        RPCArg::Optional::OMITTED,
        "placement slot the released coin is written to (default 0)"}},
      RPCResult{RPCResult::Type::ANY,
                "",
                "an object {staged: true} on success; throws if the release does not assemble"},
      RPCExamples{HelpExampleCli(
          "stagerelease",
          "\"<owner>\" \"<chain_id>\" 40000 \"<dest>\" \"<nf>\" \"<proof>\" \"<vk>\" \"<param_words>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        if (!node.IsRegtest() && !node.IsTestnet())
          throw JSONRPCError(RPC_METHOD_NOT_FOUND, "stagerelease is refused on mainnet (test/relayer path)");
        const specie::tx::Word owner = CanonicalWordFromHexParam(req.params[0], "owner");
        specie::tx::BlockRelease r;
        r.chain_id = CanonicalWordFromHexParam(req.params[1], "chain_id");
        const int64_t gross = req.params[2].getInt<int64_t>();
        if (gross < 0)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "amount must be >= 0");
        r.gross = static_cast<uint64_t>(gross);
        r.dest = CanonicalWordFromHexParam(req.params[3], "dest");
        r.nf = CanonicalWordFromHexParam(req.params[4], "nf");
        r.index = req.params[8].isNull() ? 0u : static_cast<uint32_t>(req.params[8].getInt<int64_t>());
        specie::tx::ReleaseWitness w;
        w.b_cnt = 1;
        {
          const std::vector<unsigned char> pb = ParseHexV(req.params[5], "proof");
          w.proof.assign(pb.begin(), pb.end());
        }
        {
          const std::vector<unsigned char> vb = ParseHexV(req.params[6], "vk");
          w.vk.assign(vb.begin(), vb.end());
        }
        {
          const std::vector<unsigned char> pw = ParseHexV(req.params[7], "param_words");
          if (pw.size() != specie::tx::pw::COUNT * 48)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "param_words must be 5x48 = 240 bytes (480 hex)");
          for (size_t i = 0; i < specie::tx::pw::COUNT; ++i) {
            std::copy(pw.begin() + i * 48, pw.begin() + (i + 1) * 48, w.params[i].begin());
            RequireCanonicalWord(w.params[i], "param_words");
          }
        }
        if (!node.StageRelease(owner, {r}, {w}))
          throw JSONRPCError(
              RPC_INVALID_PARAMETER,
              "stage refused: the release does not assemble (invalid bridge op, over the per-block ceiling, or a ramp height h <= AGG_LAG)");
        UniValue o(UniValue::VOBJ);
        o.pushKV("staged", true);
        return o;
      }};
}

RPCMethod getstagedreleasecount() {
  return RPCMethod{
      "getstagedreleasecount",
      "DIAGNOSTIC (test/relayer path). Returns how many op-4 releases are currently staged for the built-in\n"
      "miner — a direct read of the NodeContext the miner also reads, to confirm a stage persists.\n",
      {},
      RPCResult{RPCResult::Type::NUM, "", "number of staged releases"},
      RPCExamples{HelpExampleCli("getstagedreleasecount", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        if (!node.IsRegtest() && !node.IsTestnet())
          throw JSONRPCError(RPC_METHOD_NOT_FOUND, "getstagedreleasecount is refused on mainnet (test/relayer path)");
        return static_cast<int64_t>(node.StagedReleaseCount());
      }};
}

RPCMethod clearstagedreleases() {
  return RPCMethod{
      "clearstagedreleases",
      "OPERATOR RECOVERY (test/relayer path). DROP any op-4 release currently staged for the built-in miner,\n"
      "WITHOUT restarting the node. A staged release is only 'cleared on connect' — so one that fails the\n"
      "connect-time accept screen (e.g. a bad/mismatched proof) is NEVER cleared and wedges the -mine miner\n"
      "(it re-mines the same doomed block every win, or stalls, contributing no valid block). Use this to free\n"
      "the miner after diagnosing the release with verifyrelease. Returns how many releases were dropped.\n",
      {},
      RPCResult{RPCResult::Type::NUM, "", "number of staged releases dropped (0 if none were staged)"},
      RPCExamples{HelpExampleCli("clearstagedreleases", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        if (!node.IsRegtest() && !node.IsTestnet())
          throw JSONRPCError(RPC_METHOD_NOT_FOUND, "clearstagedreleases is refused on mainnet (test/relayer path)");
        return static_cast<int64_t>(node.ClearStagedReleases());
      }};
}

RPCMethod verifyrelease() {
  return RPCMethod{
      "verifyrelease",
      "DIAGNOSTIC (test/relayer path). Run the tip release ACCEPT SCREEN out-of-band: verify an op-4 release's\n"
      "batch proof against THIS node's LIVE registry (the reg-Words + anchor registered under its chain_id),\n"
      "WITHOUT mining a block. This is the same check block connect runs, so its verdict matches what connect\n"
      "would decide — letting a relayer pin exactly why a release would be refused (ParamMismatch vs\n"
      "ProofOrVkRejected vs PiUnbound vs an unregistered chain) instead of mining a doomed block and reading a\n"
      "generic 'state-root/signature' reject. The chain must already be registered (op-5); reserve funding is\n"
      "NOT checked here (that is the value gate, not the proof screen).\n",
      {{"chain_id", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the registered source chain_id (96 hex)"},
       {"gross",
        RPCArg::Type::NUM,
        RPCArg::Optional::NO,
        "gross release amount in units (the reserve is debited this; the coinbase takes the release fee and dest\n"
        "gets the rest)"},
       {"dest", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "recipient owner Word (96 hex)"},
       {"nf", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the burn nullifier Word (96 hex)"},
       {"proof", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the batch proof bytes (hex)"},
       {"vk", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the wrap verifying-key bytes (hex)"},
       {"param_words",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::NO,
        "the 5 RegParams Words, 5x48 = 240 bytes (480 hex)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::BOOL, "accept", "true iff the release would be accepted at connect (code == 0)"},
                 {RPCResult::Type::NUM,
                  "code",
                  "the verifier code: 0 accept; >0 reject (1 Malformed/3 ParamMismatch/"
                  "4 ProofOrVkRejected/5 PiUnbound/6 AmountRange/7 BelowFloor/9 AmountLimitExceeded); <0 input error; "
                  "-100 verifier/fold unavailable; -200 chain unregistered"},
                 {RPCResult::Type::STR, "reason", "a short human label for the code"}}},
      RPCExamples{HelpExampleCli("verifyrelease",
                                 "\"<chain_id>\" 40000 \"<dest>\" \"<nf>\" \"<proof>\" \"<vk>\" \"<param_words>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        if (!node.IsRegtest() && !node.IsTestnet())
          throw JSONRPCError(RPC_METHOD_NOT_FOUND, "verifyrelease is refused on mainnet (test/relayer path)");
        specie::tx::BlockRelease r;
        r.chain_id = CanonicalWordFromHexParam(req.params[0], "chain_id");
        const int64_t gross = req.params[1].getInt<int64_t>();
        if (gross < 0)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "amount must be >= 0");
        r.gross = static_cast<uint64_t>(gross);
        r.dest = CanonicalWordFromHexParam(req.params[2], "dest");
        r.nf = CanonicalWordFromHexParam(req.params[3], "nf");
        specie::tx::ReleaseWitness w;
        w.b_cnt = 1;
        {
          const std::vector<unsigned char> pb = ParseHexV(req.params[4], "proof");
          w.proof.assign(pb.begin(), pb.end());
        }
        {
          const std::vector<unsigned char> vb = ParseHexV(req.params[5], "vk");
          w.vk.assign(vb.begin(), vb.end());
        }
        {
          const std::vector<unsigned char> pw = ParseHexV(req.params[6], "param_words");
          if (pw.size() != specie::tx::pw::COUNT * 48)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "param_words must be 5x48 = 240 bytes (480 hex)");
          for (size_t i = 0; i < specie::tx::pw::COUNT; ++i) {
            std::copy(pw.begin() + i * 48, pw.begin() + (i + 1) * 48, w.params[i].begin());
            RequireCanonicalWord(w.params[i], "param_words");
          }
        }
        std::string reason;
        const int32_t code = node.VerifyReleaseBundle(r, w, reason);
        UniValue o(UniValue::VOBJ);
        o.pushKV("accept", code == 0);
        o.pushKV("code", static_cast<int64_t>(code));
        o.pushKV("reason", reason);
        return o;
      }};
}

RPCMethod getbridgeregistration() {
  return RPCMethod{
      "getbridgeregistration",
      "Return the LIVE registry root-of-trust for a registered chain at the active tip: tip_hash, tip_height,\n"
      "registered, vk_commit, burn_contract, anchor, and reserve balance (BRIDGE-IN-RELAYER.md §7).\n",
      {{"chain_id", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the source chain_id (96 hex)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::STR_HEX, "tip_hash", "the active tip block hash"},
                 {RPCResult::Type::NUM, "tip_height", "the active tip height"},
                 {RPCResult::Type::BOOL, "registered", "true iff the chain has a registry entry with an anchor"},
                 {RPCResult::Type::STR_HEX, "vk_commit", true, "the registered release vk commitment (48-byte Word)"},
                 {RPCResult::Type::STR_HEX, "burn_contract", true, "the registered burn-contract Word"},
                 {RPCResult::Type::STR_HEX, "anchor", true, "the chain's current registry anchor"},
                 {RPCResult::Type::NUM, "balance", true, "the chain's current reserve balance (base units)"}}},
      RPCExamples{HelpExampleCli("getbridgeregistration", "\"<chain_id>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const specie::tx::Word cid = WordFromHexParam(req.params[0], "chain_id");
        const auto d = node.GetBridgeRegistrationDetails(cid);
        UniValue o(UniValue::VOBJ);
        o.pushKV("tip_hash", d.tip_hash);
        o.pushKV("tip_height", d.tip_height);
        o.pushKV("registered", d.registered);
        if (d.registered) {
          o.pushKV("vk_commit", d.vk_commit);
          o.pushKV("burn_contract", d.burn_contract);
          o.pushKV("anchor", d.anchor);
          o.pushKV("balance", d.balance);
        }
        return o;
      }};
}

RPCMethod getbridgeeligibility() {
  return RPCMethod{
      "getbridgeeligibility",
      "Atomic tip-identified Bridge-IN eligibility query for a registered source chain and optional array of\n"
      "up to 256 nullifiers (O(1) lookup per nullifier). Available on all networks (BRIDGE-IN-RELAYER.md §7).\n",
      {
          {"chain_id", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the source chain_id (96 hex)"},
          {"nf_array",
           RPCArg::Type::ARR,
           RPCArg::Optional::OMITTED,
           "optional array of up to 256 nullifiers (96 hex each) to query against the active tip",
           {{"nf", RPCArg::Type::STR_HEX, RPCArg::Optional::OMITTED, "nullifier Word (96 hex)"}}},
      },
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::STR, "chain", "current network name (main, test, regtest)"},
              {RPCResult::Type::STR_HEX, "tip_hash", "the active tip block hash"},
              {RPCResult::Type::NUM, "tip_height", "the active tip height"},
              {RPCResult::Type::NUM, "finality_floor", "Bitcoin-anchored finality floor height (0 when unanchored)"},
              {RPCResult::Type::NUM, "next_height", "next candidate block height (tip_height + 1)"},
              {RPCResult::Type::BOOL, "release_height_eligible", "true iff next_height > AGG_LAG"},
              {RPCResult::Type::BOOL, "registered", "true iff chain_id is registered with reg_words and anchor"},
              {RPCResult::Type::STR_HEX, "vk_commit", "registered translator VK commitment (empty if unregistered)"},
              {RPCResult::Type::STR_HEX, "burn_contract", "registered burn-contract Word (empty if unregistered)"},
              {RPCResult::Type::STR_HEX, "anchor", "live registry anchor (empty if unregistered)"},
              {RPCResult::Type::NUM, "balance", "current reserve balance in base units"},
              {RPCResult::Type::NUM,
               "release_fee_bps",
               "effective release fee rate 2*sec_fee_bps(next_height) (8..=40)"},
              {RPCResult::Type::ARR,
               "nullifiers_spent",
               "parallel boolean array (true iff nullifier is spent at tip)",
               {
                   {RPCResult::Type::BOOL, "", "spent status"},
               }},
          }},
      RPCExamples{HelpExampleCli("getbridgeeligibility", "\"<chain_id>\" '[\"<nf1>\"]'")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const specie::tx::Word cid = WordFromHexParam(req.params[0], "chain_id");
        std::vector<specie::tx::Word> nfs;
        if (!req.params[1].isNull()) {
          const UniValue& arr = req.params[1].get_array();
          if (arr.size() > 256)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "nf_array exceeds maximum of 256 entries");
          nfs.reserve(arr.size());
          for (size_t i = 0; i < arr.size(); ++i) {
            nfs.push_back(WordFromHexParam(arr[i], "nf"));
          }
        }
        const auto e = node.GetBridgeEligibility(cid, nfs);
        UniValue o(UniValue::VOBJ);
        o.pushKV("chain", e.chain);
        o.pushKV("tip_hash", e.tip_hash);
        o.pushKV("tip_height", e.tip_height);
        o.pushKV("finality_floor", e.finality_floor);
        o.pushKV("next_height", e.next_height);
        o.pushKV("release_height_eligible", e.release_height_eligible);
        o.pushKV("registered", e.registered);
        o.pushKV("vk_commit", e.vk_commit);
        o.pushKV("burn_contract", e.burn_contract);
        o.pushKV("anchor", e.anchor);
        o.pushKV("balance", e.balance);
        o.pushKV("release_fee_bps", e.release_fee_bps);
        UniValue spent(UniValue::VARR);
        for (bool s : e.nullifiers_spent)
          spent.push_back(s);
        o.pushKV("nullifiers_spent", std::move(spent));
        return o;
      }};
}

RPCMethod sendreleasebatch() {
  return RPCMethod{
      "sendreleasebatch",
      "Submit a serialized unplaced Π_meta ReleaseBatch (encode_unplaced hex) to the Bridge-IN release mempool\n"
      "and announce it to NODE_RELEASE_RELAY peers. Idempotent when already pooled (BRIDGE-IN-RELAYER.md §7).\n",
      {{"hexstring", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "hex-encoded encode_unplaced(ReleaseBatch) bytes"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR_HEX, "batch_id", "SHA256(raw_unplaced) batch identifier (64 hex)"},
                    {RPCResult::Type::NUM, "b_cnt", "number of unplaced burn records in the batch"},
                    {RPCResult::Type::STR_HEX, "chain_id", "source chain_id (96 hex)"},
                    {RPCResult::Type::NUM, "total_gross", "sum of gross release amounts (base units)"},
                    {RPCResult::Type::NUM, "total_fee", "sum of release fees at next_height (base units)"},
                    {RPCResult::Type::BOOL,
                     "already_in_pool",
                     "true if this batch was already admitted in the release mempool"},
                }},
      RPCExamples{HelpExampleCli("sendreleasebatch", "\"<hex>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const std::vector<unsigned char> raw = ParseHexV(req.params[0], "hexstring");
        const auto res = node.SubmitReleaseBatchRpc(raw);
        if (!res.accepted)
          ThrowReleaseBatchReject(res);
        UniValue o(UniValue::VOBJ);
        o.pushKV("batch_id", ToHex(res.batch_id.data(), 32));
        o.pushKV("b_cnt", static_cast<uint64_t>(res.b_cnt));
        o.pushKV("chain_id", HexWord(res.chain_id));
        o.pushKV("total_gross", res.total_gross);
        o.pushKV("total_fee", res.total_fee);
        o.pushKV("already_in_pool", res.already_in_pool);
        return o;
      }};
}

RPCMethod verifyreleasebatch() {
  return RPCMethod{
      "verifyreleasebatch",
      "Dry-run Phase A + Phase B (stateless FRI verify via idx=0 adapter) on an unplaced ReleaseBatch without\n"
      "mutating the release mempool or relaying (BRIDGE-IN-RELAYER.md §7).\n",
      {{"hexstring", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "hex-encoded encode_unplaced(ReleaseBatch) bytes"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::BOOL, "valid", "true iff Phase A and Phase B succeeded"},
                    {RPCResult::Type::STR, "stage", "stage where verdict was produced"},
                    {RPCResult::Type::NUM, "abi_rc", "C-ABI return code (0 on pass)"},
                    {RPCResult::Type::STR, "verdict", "machine-readable verdict label"},
                    {RPCResult::Type::STR_HEX, "batch_id", "SHA256(raw_unplaced) batch identifier (64 hex)"},
                    {RPCResult::Type::STR_HEX, "chain_id", "source chain_id (96 hex)"},
                    {RPCResult::Type::STR_HEX, "tip_hash", "tip hash evaluated against"},
                    {RPCResult::Type::NUM, "height", "candidate block height (tip_height + 1)"},
                    {RPCResult::Type::NUM, "total_gross", "sum of gross release amounts"},
                    {RPCResult::Type::NUM, "total_fee", "sum of release fees at height"},
                    {RPCResult::Type::ARR,
                     "items",
                     "per-release fee/net breakdown",
                     {
                         {RPCResult::Type::OBJ,
                          "",
                          "",
                          {
                              {RPCResult::Type::NUM, "gross", "gross burn amount"},
                              {RPCResult::Type::NUM, "fee", "release fee at height"},
                              {RPCResult::Type::NUM, "net", "net minted amount (gross - fee)"},
                              {RPCResult::Type::STR_HEX, "dest", "destination owner Word (96 hex)"},
                              {RPCResult::Type::STR_HEX, "nf", "nullifier Word (96 hex)"},
                          }},
                     }},
                }},
      RPCExamples{HelpExampleCli("verifyreleasebatch", "\"<hex>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const std::vector<unsigned char> raw = ParseHexV(req.params[0], "hexstring");
        const auto res = node.VerifyReleaseBatchRpc(raw);
        UniValue o(UniValue::VOBJ);
        o.pushKV("valid", res.accepted);
        o.pushKV("stage", res.stage);
        o.pushKV("abi_rc", static_cast<int64_t>(res.abi_rc));
        o.pushKV("verdict", res.verdict);
        o.pushKV("batch_id", ToHex(res.batch_id.data(), 32));
        o.pushKV("chain_id", HexWord(res.chain_id));
        o.pushKV("tip_hash", res.tip_hash.ToString());
        o.pushKV("height", res.height);
        o.pushKV("total_gross", res.total_gross);
        o.pushKV("total_fee", res.total_fee);
        UniValue items(UniValue::VARR);
        for (const auto& it : res.items) {
          UniValue row(UniValue::VOBJ);
          row.pushKV("gross", it.gross);
          row.pushKV("fee", it.fee);
          row.pushKV("net", it.net);
          row.pushKV("dest", HexWord(it.dest));
          row.pushKV("nf", HexWord(it.nf));
          items.push_back(std::move(row));
        }
        o.pushKV("items", std::move(items));
        return o;
      }};
}

RPCMethod getreleasemempool() {
  return RPCMethod{"getreleasemempool",
                   "Inspect the node's in-memory Bridge-IN release batch pool (BRIDGE-IN-RELAYER.md §7).\n",
                   {},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::STR_HEX, "tip_hash", "the active tip block hash"},
                                 {RPCResult::Type::NUM, "size", "number of batches currently pooled"},
                                 {RPCResult::Type::NUM, "max_size", "maximum batch capacity (64)"},
                                 {RPCResult::Type::NUM, "bytes", "total raw wire bytes held in the pool"},
                                 {RPCResult::Type::ARR,
                                  "batches",
                                  "pooled batches in descending total_fee order",
                                  {
                                      {RPCResult::Type::OBJ,
                                       "",
                                       "",
                                       {
                                           {RPCResult::Type::STR_HEX, "batch_id", "batch identifier (64 hex)"},
                                           {RPCResult::Type::STR_HEX, "chain_id", "source chain_id (96 hex)"},
                                           {RPCResult::Type::NUM, "b_cnt", "number of burn records in this batch"},
                                           {RPCResult::Type::NUM, "total_gross", "total gross amount"},
                                           {RPCResult::Type::NUM, "total_fee", "total release fee at next_height"},
                                           {RPCResult::Type::NUM_TIME, "time", "unix timestamp at admission"},
                                       }},
                                  }},
                             }},
                   RPCExamples{HelpExampleCli("getreleasemempool", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     auto& node = EnsureNodeContext(req.context);
                     const auto snap = node.GetReleaseMempoolSnapshot();
                     UniValue o(UniValue::VOBJ);
                     o.pushKV("tip_hash", snap.tip_hash);
                     o.pushKV("size", static_cast<uint64_t>(snap.size));
                     o.pushKV("max_size", static_cast<uint64_t>(snap.max_size));
                     o.pushKV("bytes", static_cast<uint64_t>(snap.bytes));
                     UniValue arr(UniValue::VARR);
                     for (const auto& b : snap.batches) {
                       UniValue row(UniValue::VOBJ);
                       row.pushKV("batch_id", ToHex(b.batch_id.data(), 32));
                       row.pushKV("chain_id", HexWord(b.chain_id));
                       row.pushKV("b_cnt", static_cast<uint64_t>(b.batch.records.size()));
                       row.pushKV("total_gross", b.total_gross);
                       row.pushKV("total_fee", b.total_fee);
                       row.pushKV("time", b.admission_time);
                       arr.push_back(std::move(row));
                     }
                     o.pushKV("batches", std::move(arr));
                     return o;
                   }};
}

}

RPCMethod getblockchaininfo() {
  return RPCMethod{
      "getblockchaininfo",
      "Returns an object containing various state info regarding blockchain processing.\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::STR, "chain", "current network name (main, test, regtest)"},
              {RPCResult::Type::NUM, "blocks", "the height of the most-work fully-validated chain"},
              {RPCResult::Type::NUM, "headers", "the current number of headers we have validated"},
              {RPCResult::Type::STR_HEX, "bestblockhash", "the hash of the currently best block"},
              {RPCResult::Type::NUM, "difficulty", "the current difficulty"},
              {RPCResult::Type::STR, "bits", "tip difficulty target, compact hex"},
              {RPCResult::Type::STR_HEX, "target", "tip difficulty target, expanded 256-bit"},
              {RPCResult::Type::NUM_TIME, "time", "the block time of the best block"},
              {RPCResult::Type::NUM_TIME, "mediantime", "the median block time of the best block"},
              {RPCResult::Type::BOOL, "initialblockdownload", "whether the node is in initial block download"},
              {RPCResult::Type::STR_HEX, "chainwork", "total amount of work in the active chain"},
              {RPCResult::Type::BOOL, "pruned", "whether the blocks are subject to pruning"},
              {RPCResult::Type::NUM,
               "size_on_disk",
               "size of the block files on disk in bytes (Bitcoin-faithful: block bodies only, excludes the state db)"},
              {RPCResult::Type::OBJ,
               "disk_usage",
               "Specie full on-disk footprint breakdown (bytes)",
               {
                   {RPCResult::Type::NUM, "blocks", "block bodies (== size_on_disk)"},
                   {RPCResult::Type::NUM, "blockdb", "block index + journals + tip pointer"},
                   {RPCResult::Type::NUM, "state", "the SMT state checkpoint (the chainstate analog)"},
                   {RPCResult::Type::NUM, "total", "the whole datadir (incl. logs/peers) — real footprint"},
               }},
              {RPCResult::Type::NUM,
               "units_per_coin",
               "base units per whole coin (Specie 1e6); amounts everywhere are integers in base units"},
              {RPCResult::Type::NUM, "subsidy_halving_interval", "blocks between block-subsidy halvings"},
              {RPCResult::Type::NUM,
               "initial_subsidy",
               "genesis-era block subsidy in base units (equals getblockstats(0).subsidy)"},
              {RPCResult::Type::NUM,
               "target_block_time_seconds",
               "ideal seconds between blocks (ASERT target spacing) — for halving-date / schedule estimates"},
              {RPCResult::Type::NUM,
               "max_block_bytes",
               "consensus cap on a block's payload (body) size in bytes, enforced at submit — for block-fullness %; Specie has NO segwit/weight, so this is the single size limit"},
          }},
      RPCExamples{HelpExampleCli("getblockchaininfo", "") + HelpExampleRpc("getblockchaininfo", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const auto c = node.GetBlockchainInfo(true);
        UniValue o(UniValue::VOBJ);
        o.pushKV("chain", c.chain);
        o.pushKV("blocks", c.blocks);
        o.pushKV("headers", c.headers);
        o.pushKV("bestblockhash", c.bestblockhash);
        o.pushKV("difficulty", c.difficulty);
        {
          const auto tiphdr = node.GetBlockHeaderInfo(c.bestblockhash);
          if (tiphdr.found) {
            o.pushKV("bits", strprintf("%08x", static_cast<uint32_t>(tiphdr.bits)));
            o.pushKV("target", TargetHexFromBits(static_cast<uint32_t>(tiphdr.bits)));
          }
        }
        o.pushKV("time", c.time);
        o.pushKV("mediantime", c.mediantime);
        o.pushKV("initialblockdownload", c.initialblockdownload);
        o.pushKV("chainwork", c.chainwork);
        double vp = 1.0;
        if (c.initialblockdownload) {
          int64_t gtime = 0;
          if (auto gh = node.BlockHashAtHeightHex(0)) {
            auto gi = node.GetBlockHeaderInfo(*gh);
            if (gi.found)
              gtime = gi.time;
          }
          const int64_t now = GetTime<std::chrono::seconds>().count();
          const int64_t span = now - gtime;
          vp = (span > 0 && c.time > gtime)
                   ? std::min(1.0, static_cast<double>(c.time - gtime) / static_cast<double>(span))
                   : 0.0;
        }
        o.pushKV("verificationprogress", vp);
        o.pushKV("pruned", false);
        o.pushKV("size_on_disk", (int64_t)c.size_on_disk);
        {
          UniValue du(UniValue::VOBJ);
          du.pushKV("blocks", (int64_t)c.size_on_disk);
          du.pushKV("blockdb", (int64_t)c.disk_blockdb);
          du.pushKV("state", (int64_t)c.disk_state);
          du.pushKV("total", (int64_t)c.disk_total);
          o.pushKV("disk_usage", du);
        }
        o.pushKV("warnings", BuildWarnings(&node, FindWarnings(req.context)));
        o.pushKV("units_per_coin", (int64_t)specie::consensus::UNITS_PER_COIN);
        o.pushKV("subsidy_halving_interval", (int64_t)specie::consensus::HALVING_INTERVAL_BLOCKS);
        o.pushKV("initial_subsidy", (int64_t)specie::consensus::EMISSION_INITIAL_UNITS);
        o.pushKV("target_block_time_seconds", (int64_t)specie::consensus::BLOCK_INTERVAL_SECONDS);
        o.pushKV("max_block_bytes", (int64_t)specie::consensus::MAX_PAYLOAD_BYTES);
        return o;
      }};
}

RPCMethod getmempoolinfo() {
  return RPCMethod{
      "getmempoolinfo",
      "Returns details on the active state of the mempool.\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::BOOL, "loaded", "whether the mempool is fully loaded"},
              {RPCResult::Type::NUM, "size", "current tx count"},
              {RPCResult::Type::NUM, "bytes", "sum of serialized tx sizes"},
              {RPCResult::Type::NUM, "usage", "total memory usage"},
              {RPCResult::Type::NUM, "total_fee", "sum of all pooled tx fees (units)"},
              {RPCResult::Type::NUM, "maxmempool", "the configured pool byte cap (-maxmempool, decimal MB x 1e6)"},
              {RPCResult::Type::NUM,
               "mempoolminfee",
               "minimum fee any tx must pay to enter (Specie: absolute per-tx F_FEE floor, not a feerate)"},
              {RPCResult::Type::NUM, "minrelaytxfee", "minimum fee for relay (Specie: absolute per-tx F_FEE floor)"},
              {RPCResult::Type::NUM,
               "unbroadcastcount",
               "txs awaiting broadcast acknowledgement (always 0; not tracked)"},
          }},
      RPCExamples{HelpExampleCli("getmempoolinfo", "") + HelpExampleRpc("getmempoolinfo", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        LOCK(::cs_main);
        auto& mp = EnsureNodeContext(req.context).Mempool();
        UniValue o(UniValue::VOBJ);
        o.pushKV("loaded", true);
        o.pushKV("size", (int64_t)mp.Size());
        o.pushKV("bytes", (int64_t)mp.Bytes());
        o.pushKV("usage", (int64_t)mp.Bytes());
        o.pushKV("total_fee", (int64_t)mp.TotalFee());
        o.pushKV("maxmempool", (int64_t)mp.MaxBytes());
        o.pushKV("mempoolminfee", (int64_t)specie::consensus::F_FEE_UNITS);
        o.pushKV("minrelaytxfee", (int64_t)specie::consensus::F_FEE_UNITS);
        o.pushKV("unbroadcastcount", 0);
        return o;
      }};
}

RPCMethod getmininginfo() {
  return RPCMethod{
      "getmininginfo",
      "Returns mining-related information.\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::NUM, "blocks", "the current block height"},
              {RPCResult::Type::STR, "bits", "tip difficulty target, compact hex"},
              {RPCResult::Type::STR_HEX, "target", "tip difficulty target, expanded 256-bit"},
              {RPCResult::Type::NUM, "difficulty", "the current difficulty"},
              {RPCResult::Type::NUM, "networkhashps", "estimated network hashes/sec over the recent window"},
              {RPCResult::Type::NUM, "pooledtx", "tx count in the mempool"},
              {RPCResult::Type::STR, "chain", "current network name"},
              {RPCResult::Type::ARR, "warnings", "any network/blockchain warnings", {{RPCResult::Type::STR, "", ""}}},
          }},
      RPCExamples{HelpExampleCli("getmininginfo", "") + HelpExampleRpc("getmininginfo", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const auto c = node.GetBlockchainInfo();
        const double nhps = NetworkHashPS(node);
        LOCK(::cs_main);
        UniValue o(UniValue::VOBJ);
        o.pushKV("blocks", c.blocks);
        const auto tiphdr = node.GetBlockHeaderInfo(c.bestblockhash);
        if (tiphdr.found) {
          o.pushKV("bits", strprintf("%08x", static_cast<uint32_t>(tiphdr.bits)));
          o.pushKV("target", TargetHexFromBits(static_cast<uint32_t>(tiphdr.bits)));
        }
        o.pushKV("difficulty", c.difficulty);
        o.pushKV("networkhashps", nhps);
        o.pushKV("pooledtx", (int64_t)node.Mempool().Size());
        o.pushKV("chain", c.chain);
        o.pushKV("warnings", BuildWarnings(&node, FindWarnings(req.context)));
        return o;
      }};
}

RPCMethod getnetworkhashps() {
  return RPCMethod{
      "getnetworkhashps",
      "Returns the estimated network hashes per second, measured over the last `nblocks` blocks as\n"
      "chainwork-gained / time-elapsed (Bitcoin's GetNetworkHashPS). Falls back to the steady-state\n"
      "difficulty·2^32/spacing estimate for a degenerate window.\n",
      {{"nblocks", RPCArg::Type::NUM, RPCArg::Default{120}, "number of blocks to average over (<=0 = whole chain)"},
       {"height", RPCArg::Type::NUM, RPCArg::Default{-1}, "estimate at this height (-1 = current tip)"}},
      RPCResult{RPCResult::Type::NUM, "", "estimated hashes per second"},
      RPCExamples{HelpExampleCli("getnetworkhashps", "") + HelpExampleRpc("getnetworkhashps", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        const int nblocks = req.params[0].isNull() ? 120 : req.params[0].getInt<int>();
        const int height = req.params[1].isNull() ? -1 : req.params[1].getInt<int>();
        return NetworkHashPS(EnsureNodeContext(req.context), nblocks, height);
      }};
}

RPCMethod getblockstats() {
  return RPCMethod{"getblockstats",
                   "Per-block statistics for the block at the given hash or height. Specie-meaningful fields only:\n"
                   "Bitcoin's segwit (sw*) and UTXO-delta (utxo_*) fields are omitted (no witness / no UTXO set).\n"
                   "Fee stats are over the non-coinbase txs; feerates are integer units/byte.\n",
                   {{"hash_or_height",
                     RPCArg::Type::NUM,
                     RPCArg::Optional::NO,
                     "block height (number) or block hash (hex string)",
                     RPCArgOptions{.skip_type_check = true}},
                    {"stats",
                     RPCArg::Type::STR,
                     RPCArg::Optional::OMITTED,
                     "accepted for compatibility (all stats returned)",
                     RPCArgOptions{.skip_type_check = true}}},
                   RPCResult{RPCResult::Type::ANY, "", "the block-stats object"},
                   RPCExamples{HelpExampleCli("getblockstats", "1") + HelpExampleRpc("getblockstats", "\"<hash>\"")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     auto& node = EnsureNodeContext(req.context);
                     const UniValue& a0 = req.params[0];
                     std::string hh;
                     if (a0.isNum()) {
                       const auto h = node.BlockHashAtHeightHex(a0.getInt<int>());
                       if (!h)
                         throw JSONRPCError(RPC_INVALID_PARAMETER, "Block height out of range");
                       hh = *h;
                     } else {
                       hh = a0.get_str();
                     }
                     specie::tx::BlockBody body;
                     int height = 0;
                     RequireBlockBody(node, hh, body, height);
                     const auto hdr = node.GetBlockHeaderInfo(hh);

                     std::vector<int64_t> fees, sizes, feerates;
                     uint64_t totalfee = 0, total_out = 0, ins = 0, outs = 0, total_tx_size = 0;
                     for (const auto& tx : body.txs) {
                       const uint64_t sz = specie::tx::Serialize(tx).size();
                       const uint64_t fee = specie::tx::TxFee(tx);
                       fees.push_back((int64_t)fee);
                       sizes.push_back((int64_t)sz);
                       feerates.push_back((int64_t)(sz ? fee / sz : 0));
                       totalfee += fee;
                       ins += tx.inputs.size();
                       outs += tx.outputs.size();
                       total_tx_size += sz;
                       for (const auto& o : tx.outputs)
                         total_out += o.amount;
                     }
                     outs += body.coinbase.size();
                     const uint64_t total_size = total_tx_size;
                     const uint64_t total_weight = total_tx_size * 4;
                     const int64_t avgfeerate = total_tx_size ? (int64_t)(totalfee / total_tx_size) : 0;
                     const auto mn = [](const std::vector<int64_t>& v) {
                       return v.empty() ? (int64_t)0 : *std::min_element(v.begin(), v.end());
                     };
                     const auto mx = [](const std::vector<int64_t>& v) {
                       return v.empty() ? (int64_t)0 : *std::max_element(v.begin(), v.end());
                     };
                     const auto avg = [](const std::vector<int64_t>& v) {
                       if (v.empty())
                         return (int64_t)0;
                       int64_t s = 0;
                       for (int64_t x : v)
                         s += x;
                       return s / (int64_t)v.size();
                     };

                     UniValue o(UniValue::VOBJ);
                     o.pushKV("blockhash", hh);
                     o.pushKV("height", height);
                     o.pushKV("time", hdr.found ? hdr.time : 0);
                     o.pushKV("mediantime", hdr.found ? hdr.mediantime : 0);
                     o.pushKV("txs", (int)body.txs.size() + 1);
                     o.pushKV("ins", ins);
                     o.pushKV("outs", outs);
                     o.pushKV("total_size", total_size);
                     o.pushKV("total_weight", total_weight);
                     o.pushKV("total_out", total_out);
                     o.pushKV("subsidy", (uint64_t)specie::tx::Emission((uint64_t)height));
                     o.pushKV("totalfee", totalfee);
                     o.pushKV("avgfee", avg(fees));
                     o.pushKV("minfee", mn(fees));
                     o.pushKV("maxfee", mx(fees));
                     o.pushKV("medianfee", Percentile(fees, 0.5));
                     o.pushKV("avgtxsize", avg(sizes));
                     o.pushKV("mintxsize", mn(sizes));
                     o.pushKV("maxtxsize", mx(sizes));
                     o.pushKV("mediantxsize", Percentile(sizes, 0.5));
                     o.pushKV("avgfeerate", avgfeerate);
                     o.pushKV("minfeerate", mn(feerates));
                     o.pushKV("maxfeerate", mx(feerates));
                     UniValue fp(UniValue::VARR);
                     for (double p : {0.10, 0.25, 0.50, 0.75, 0.90})
                       fp.push_back(Percentile(feerates, p));
                     o.pushKV("feerate_percentiles", fp);
                     return o;
                   }};
}

RPCMethod getdeploymentinfo() {
  return RPCMethod{"getdeploymentinfo",
                   "Returns deployment info. Specie has no BIP9/versionbits soft-fork deployments.\n",
                   {{"blockhash", RPCArg::Type::STR_HEX, RPCArg::Optional::OMITTED, "the block hash (default: tip)"}},
                   RPCResult{RPCResult::Type::ANY, "", "block hash/height + an empty deployments object"},
                   RPCExamples{HelpExampleCli("getdeploymentinfo", "") + HelpExampleRpc("getdeploymentinfo", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     auto& node = EnsureNodeContext(req.context);
                     UniValue o(UniValue::VOBJ);
                     if (req.params[0].isNull()) {
                       const auto c = node.GetBlockchainInfo();
                       o.pushKV("hash", c.bestblockhash);
                       o.pushKV("height", c.blocks);
                     } else {
                       const auto hi = node.GetBlockHeaderInfo(req.params[0].get_str());
                       if (!hi.found)
                         throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "Block not found");
                       o.pushKV("hash", hi.hash);
                       o.pushKV("height", hi.height);
                     }
                     o.pushKV("deployments", UniValue(UniValue::VOBJ));
                     return o;
                   }};
}

RPCMethod getindexinfo() {
  return RPCMethod{"getindexinfo",
                   "Returns the status of the node's optional indexes. Specie runs none node-side (the wallet/\n"
                   "explorer index the state-tree), so this is always empty.\n",
                   {{"index_name", RPCArg::Type::STR, RPCArg::Optional::OMITTED, "filter to one index"}},
                   RPCResult{RPCResult::Type::ANY, "", "(empty — no node-side indexes)"},
                   RPCExamples{HelpExampleCli("getindexinfo", "") + HelpExampleRpc("getindexinfo", "")},
                   [](const RPCMethod&, const JSONRPCRequest&) -> UniValue { return UniValue(UniValue::VOBJ); }};
}

RPCMethod validateaddress() {
  return RPCMethod{
      "validateaddress",
      "Validate a Specie owner identity. The node deals in 48-byte owner Words (96 hex, width-24), NOT bech32m\n"
      "addresses — `rspc1…` encoding/decoding is walletd/explorer's domain. A 96-hex canonical owner\n"
      "Word is `isvalid`; anything else (incl. bech32m) is reported invalid here.\n",
      {{"address", RPCArg::Type::STR, RPCArg::Optional::NO, "the owner Word (96 hex chars)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::BOOL, "isvalid", "whether it is a canonical 48-byte owner Word"},
                    {RPCResult::Type::STR, "address", "the input, echoed back when valid"},
                }},
      RPCExamples{HelpExampleCli("validateaddress", "\"<96-hex owner>\"") +
                  HelpExampleRpc("validateaddress", "\"<96-hex owner>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        const std::string a = req.params[0].get_str();
        bool valid = false;
        if (a.size() == 96) {
          const std::vector<unsigned char> b = ParseHex(a);
          if (b.size() == 48) {
            specie::tx::Word w{};
            std::copy(b.begin(), b.end(), w.begin());
            valid = specie::tx::IsCanonicalWord(w);
          }
        }
        UniValue o(UniValue::VOBJ);
        o.pushKV("isvalid", valid);
        if (valid)
          o.pushKV("address", a);
        return o;
      }};
}

RPCMethod getblockheader() {
  return RPCMethod{
      "getblockheader",
      "If verbose is false, returns a hex-encoded, serialized 292-byte block header — the exact HEADER_BYTES\n"
      "consensus wire the Rule-aggproof aggregate is proven over (slimmed: no stored hashPow; the identifier\n"
      "is the Blake3 PoW-combiner over these 292 bytes). stateRoot is at offset 80.\n"
      "If verbose is true, returns an object with information about the block header.\n",
      {
          {"blockhash", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "The block hash"},
          {"verbose",
           RPCArg::Type::BOOL,
           RPCArg::Default{true},
           "true for a json object, false for the hex-encoded data"},
      },
      RPCResult{RPCResult::Type::ANY,
                "",
                "a json object (verbose=true) or the hex-encoded 292-byte header (verbose=false)"},
      RPCExamples{HelpExampleCli("getblockheader", "\"hash\"") + HelpExampleRpc("getblockheader", "\"hash\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const std::string hash = req.params[0].get_str();
        const bool verbose = req.params[1].isNull() ? true : req.params[1].get_bool();
        const auto h = node.GetBlockHeaderInfo(hash);
        if (!h.found)
          throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "Block not found");
        if (!verbose)
          return h.header_hex;
        UniValue o(UniValue::VOBJ);
        o.pushKV("hash", h.hash);
        o.pushKV("confirmations", h.confirmations);
        o.pushKV("height", h.height);
        o.pushKV("version", h.version);
        o.pushKV("versionHex", strprintf("%08x", static_cast<uint32_t>(h.version)));
        o.pushKV("payloadroot", h.payloadroot);
        o.pushKV("stateroot", h.stateroot);
        o.pushKV("hashpow", h.hashpow);
        o.pushKV("rulesversion", h.rulesversion);
        o.pushKV("extranonce", static_cast<std::uint64_t>(h.extranonce));
        o.pushKV("basefee", (int64_t)h.base_fee);
        o.pushKV("time", h.time);
        o.pushKV("mediantime", h.mediantime);
        o.pushKV("nonce", h.nonce);
        o.pushKV("bits", strprintf("%08x", static_cast<uint32_t>(h.bits)));
        o.pushKV("difficulty", h.difficulty);
        o.pushKV("chainwork", h.chainwork);
        o.pushKV("nTx", h.ntx);
        if (!h.previousblockhash.empty())
          o.pushKV("previousblockhash", h.previousblockhash);
        if (!h.nextblockhash.empty())
          o.pushKV("nextblockhash", h.nextblockhash);
        return o;
      }};
}

RPCMethod getdifficulty() {
  return RPCMethod{"getdifficulty",
                   "Returns the proof-of-work difficulty as a multiple of the minimum difficulty.\n",
                   {},
                   RPCResult{RPCResult::Type::NUM, "", "the proof-of-work difficulty"},
                   RPCExamples{HelpExampleCli("getdifficulty", "") + HelpExampleRpc("getdifficulty", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     return EnsureNodeContext(req.context).GetBlockchainInfo().difficulty;
                   }};
}

RPCMethod getchaintips() {
  return RPCMethod{
      "getchaintips",
      "Return information about all known tips in the block tree, including the main chain as well as\n"
      "orphaned branches.\n",
      {},
      RPCResult{
          RPCResult::Type::ARR,
          "",
          "",
          {{RPCResult::Type::OBJ,
            "",
            "",
            {
                {RPCResult::Type::NUM, "height", "height of the chain tip"},
                {RPCResult::Type::STR_HEX, "hash", "block hash of the tip"},
                {RPCResult::Type::NUM,
                 "branchlen",
                 "zero for main chain, otherwise length of branch connecting the tip to the main chain"},
                {RPCResult::Type::STR,
                 "status",
                 "\"active\" / \"invalid\" / \"headers-only\" / \"valid-fork\" / \"valid-headers\" / \"unknown\""},
            }}}},
      RPCExamples{HelpExampleCli("getchaintips", "") + HelpExampleRpc("getchaintips", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        UniValue res(UniValue::VARR);
        for (const auto& t : node.GetChainTips()) {
          UniValue o(UniValue::VOBJ);
          o.pushKV("height", t.height);
          o.pushKV("hash", t.hash);
          o.pushKV("branchlen", t.branchlen);
          o.pushKV("status", t.status);
          res.push_back(o);
        }
        return res;
      }};
}

RPCMethod getchaintxstats() {
  return RPCMethod{
      "getchaintxstats",
      "Compute statistics about the total number and rate of transactions in the chain.\n",
      {{"nblocks",
        RPCArg::Type::NUM,
        RPCArg::Optional::OMITTED,
        "Size of the window in number of blocks (default: one month)"},
       {"blockhash",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "The hash of the block that ends the window (default: chain tip)"}},
      RPCResult{RPCResult::Type::ANY, "", "the chain transaction-statistics object"},
      RPCExamples{HelpExampleCli("getchaintxstats", "") + HelpExampleRpc("getchaintxstats", "2016")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        LOCK(::cs_main);
        const std::string final_hash = req.params[1].isNull() ? node.BestBlockHashHex() : req.params[1].get_str();
        const auto fh = node.GetBlockHeaderInfo(final_hash);
        if (!fh.found)
          throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "Block not found");
        if (!req.params[1].isNull() && !fh.on_active_chain)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "Block is not in main chain");
        int blockcount;
        const int one_month = 30 * 24 * 60 * 60 / static_cast<int>(specie::consensus::BLOCK_INTERVAL_SECONDS);
        if (req.params[0].isNull()) {
          blockcount = std::max(0, std::min(one_month, fh.height - 1));
        } else {
          blockcount = req.params[0].getInt<int>();
          if (blockcount < 0 || (blockcount > 0 && blockcount >= fh.height))
            throw JSONRPCError(RPC_INVALID_PARAMETER,
                               "Invalid block count: should be between 0 and the block's height - 1");
        }
        UniValue ret(UniValue::VOBJ);
        ret.pushKV("time", fh.time);
        if (fh.chain_tx_count)
          ret.pushKV("txcount", fh.chain_tx_count);
        ret.pushKV("window_final_block_hash", final_hash);
        ret.pushKV("window_final_block_height", fh.height);
        ret.pushKV("window_block_count", blockcount);
        if (blockcount > 0) {
          const auto past_hash = node.BlockHashAtHeightHex(fh.height - blockcount);
          const auto ph = past_hash ? node.GetBlockHeaderInfo(*past_hash) : specie::node::NodeContext::HeaderInfo{};
          const int64_t window_interval = fh.mediantime - ph.mediantime;
          ret.pushKV("window_interval", window_interval);
          if (fh.chain_tx_count != 0 && ph.chain_tx_count != 0 && ph.chain_tx_count <= fh.chain_tx_count) {
            const uint64_t window_tx_count = fh.chain_tx_count - ph.chain_tx_count;
            ret.pushKV("window_tx_count", window_tx_count);
            if (window_interval > 0)
              ret.pushKV("txrate", static_cast<double>(window_tx_count) / static_cast<double>(window_interval));
          }
        }
        return ret;
      }};
}

RPCMethod testmempoolaccept() {
  return RPCMethod{
      "testmempoolaccept",
      "Returns result of mempool acceptance tests indicating if raw transaction(s) (serialized,\n"
      "hex-encoded) would be accepted by mempool. This checks consensus + policy rules. See\n"
      "sendrawtransaction.\n",
      {{"rawtxs",
        RPCArg::Type::ARR,
        RPCArg::Optional::NO,
        "An array of hex strings of raw transactions.",
        {{"rawtx", RPCArg::Type::STR_HEX, RPCArg::Optional::OMITTED, ""}}},
       {"maxfeerate",
        RPCArg::Type::NUM,
        RPCArg::Optional::OMITTED,
        "Reject if fee_max less the security fee exceeds this rate (units per kvB; default 100000). 0 = no cap.",
        RPCArgOptions{.skip_type_check = true}}},
      RPCResult{RPCResult::Type::ANY, "", "per-tx acceptance results, in input order"},
      RPCExamples{HelpExampleCli("testmempoolaccept", "'[\"<rawtx-hex>\"]'") +
                  HelpExampleRpc("testmempoolaccept", "[\"<rawtx-hex>\"]")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        LOCK(::cs_main);
        auto& node = EnsureNodeContext(req.context);
        const UniValue txs = req.params[0].get_array();
        static constexpr size_t kMaxTestAccept = 25;
        if (txs.size() > kMaxTestAccept)
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "too many transactions: testmempoolaccept takes at most " +
                                 std::to_string(kMaxTestAccept) +
                                 " (each one costs full signature verification under the "
                                 "chain lock; split the batch across calls)");
        if (txs.empty())
          throw JSONRPCError(RPC_INVALID_PARAMETER, "Array must contain at least one raw transaction.");
        using A = specie::mempool::AcceptResult;
        const uint64_t maxfeerate = ParseMaxFeeRatePerKvB(req.params[1]);
        UniValue res(UniValue::VARR);
        for (size_t i = 0; i < txs.size(); ++i) {
          const std::vector<unsigned char> bytes = ParseHexV(txs[i], "rawtx");
          specie::tx::SpecieTransaction tx;
          if (!specie::tx::Deserialize(std::vector<uint8_t>(bytes.begin(), bytes.end()), tx))
            throw JSONRPCError(RPC_DESERIALIZATION_ERROR, "TX decode failed");
          specie::tx::Word id{};
          specie::tx::Txid(tx,
                           node.SigningNetworkId(),
                           static_cast<uint64_t>(node.Height() < 0 ? 0 : node.Height()) + 1,
                           id);
          UniValue o(UniValue::VOBJ);
          o.pushKV("txid", HexWord(id));
          o.pushKV("wtxid", HexWord(id));
          const A r = node.Mempool().Accept(tx, true);
          if (r == A::COINSTATE_UNAVAILABLE)
            throw JSONRPCError(RPC_IN_WARMUP, "Node is not ready: coin state unavailable");
          const uint64_t vsize = specie::tx::Serialize(tx).size();
          // fee_max is the most the tx can pay, as getmempoolentry reports; the charge is set
          // at inclusion and any surplus of inputs over outputs returns as change.
          const uint64_t fee = tx.fee_max;
          const uint64_t next_h = static_cast<uint64_t>(node.Height() < 0 ? 0 : node.Height()) + 1;
          if (r == A::ACCEPTED && FeeExceedsMaxRate(FeeMaxAboveSecFee(tx, next_h), vsize, maxfeerate)) {
            o.pushKV("allowed", false);
            o.pushKV("reject-reason", "max-fee-exceeded");
          } else if (r == A::ACCEPTED) {
            o.pushKV("allowed", true);
            o.pushKV("vsize", vsize);
            UniValue fees(UniValue::VOBJ);
            fees.pushKV("base", fee);
            o.pushKV("fees", fees);
          } else {
            const char* reason = "bad-txns-structure";
            switch (r) {
            case A::REJECT_MEMBERSHIP:
              reason = "missing-inputs";
              break;
            case A::REJECT_FEE:
              reason = "min-fee-not-met";
              break;
            case A::REJECT_FLOOR:
              reason = "dust";
              break;
            case A::REJECT_CHANGE_FLOOR:
              reason = "change-dust";
              break;
            case A::REJECT_CONSERVATION:
              reason = "bad-txns-in-belowout";
              break;
            case A::REJECT_SIGNATURE:
              reason = "bad-txns-signature";
              break;
            case A::REJECT_DUPLICATE:
              reason = "txn-already-in-mempool";
              break;
            case A::REJECT_CONFLICT:
              reason = "txn-mempool-conflict";
              break;
            case A::REJECT_FULL:
              reason = "mempool-full";
              break;
            case A::REJECT_EXPIRED:
              reason = "tx-expired";
              break;
            case A::REJECT_STRUCTURE:
              reason = "bad-txns-structure";
              break;
            case A::COINSTATE_UNAVAILABLE:
              reason = "bad-txns-structure";
              break;
            case A::ACCEPTED:
              break;
            }
            o.pushKV("allowed", false);
            o.pushKV("reject-reason", reason);
          }
          res.push_back(o);
        }
        return res;
      }};
}

void EnableOrDisableLogCategories(UniValue cats, bool enable) {
  cats = cats.get_array();
  for (unsigned int i = 0; i < cats.size(); ++i) {
    std::string cat = cats[i].get_str();
    const bool success = enable ? LogInstance().EnableCategory(cat) : LogInstance().DisableCategory(cat);
    if (!success)
      throw JSONRPCError(RPC_INVALID_PARAMETER, "unknown logging category " + cat);
  }
}

RPCMethod logging() {
  return RPCMethod{
      "logging",
      "Gets and sets the logging configuration.\n"
      "When called without an argument, returns the list of categories with status that are currently being debug logged or not.\n"
      "When called with arguments, adds or removes categories from debug logging and return the lists above.\n"
      "The arguments are evaluated in order \"include\", \"exclude\".\n"
      "If an item is both included and excluded, it will thus end up being excluded.\n"
      "The valid logging categories are: " +
          LogInstance().LogCategoriesString() +
          "\n"
          "In addition, the following are available as category names with special meanings:\n"
          "  - \"all\",  \"1\" : represent all logging categories.\n",
      {
          {"include",
           RPCArg::Type::ARR,
           RPCArg::Optional::OMITTED,
           "The categories to add to debug logging",
           {{"include_category", RPCArg::Type::STR, RPCArg::Optional::OMITTED, "the valid logging category"}}},
          {"exclude",
           RPCArg::Type::ARR,
           RPCArg::Optional::OMITTED,
           "The categories to remove from debug logging",
           {{"exclude_category", RPCArg::Type::STR, RPCArg::Optional::OMITTED, "the valid logging category"}}},
      },
      RPCResult{RPCResult::Type::OBJ_DYN,
                "",
                "keys are the logging categories, and values indicates its status",
                {
                    {RPCResult::Type::BOOL, "category", "if being debug logged or not. false:inactive, true:active"},
                }},
      RPCExamples{HelpExampleCli("logging", "\"[\\\"all\\\"]\" \"[\\\"http\\\"]\"") +
                  HelpExampleRpc("logging", "[\"all\"], [\"http\"]")},
      [](const RPCMethod&, const JSONRPCRequest& request) -> UniValue {
        if (request.params[0].isArray())
          EnableOrDisableLogCategories(request.params[0], true);
        if (request.params[1].isArray())
          EnableOrDisableLogCategories(request.params[1], false);
        UniValue result(UniValue::VOBJ);
        for (const auto& logCatActive : LogInstance().LogCategoriesList()) {
          result.pushKV(logCatActive.category, logCatActive.active);
        }
        return result;
      }};
}

RPCMethod invalidateblock() {
  return RPCMethod{
      "invalidateblock",
      "Permanently marks one block as invalid, as if it violated a consensus rule. Disconnects it and any\n"
      "descendants from the active chain and re-activates the best remaining valid chain (a competing fork,\n"
      "if one outweighs the parent). Use reconsiderblock to undo.\n",
      {{"blockhash", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the hash of the block to mark as invalid"}},
      RPCResult{RPCResult::Type::ANY, "", "null on success"},
      RPCExamples{HelpExampleCli("invalidateblock", "\"<hash>\"") + HelpExampleRpc("invalidateblock", "\"<hash>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const auto hash = uint256::FromHex(req.params[0].get_str());
        if (!hash)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "blockhash must be a 32-byte hex string");
        if (!node.InvalidateBlock(*hash))
          throw JSONRPCError(
              RPC_INVALID_ADDRESS_OR_KEY,
              "Block not found, is the genesis block, or is at/below the Bitcoin-anchored finality floor "
              "(anchor-final history cannot be invalidated; see the node log for which)");
        return UniValue();
      }};
}

RPCMethod setmocktime() {
  return RPCMethod{
      "setmocktime",
      "REGTEST ONLY. Set the node's mock time to the given UNIX epoch seconds (0 = return to real time).\n"
      "Pins both node clocks (mempool expiry / net, and block timestamps) for time-driven tests.\n",
      {{"timestamp", RPCArg::Type::NUM, RPCArg::Optional::NO, "UNIX epoch seconds; 0 disables mocking"}},
      RPCResult{RPCResult::Type::NONE, "", ""},
      RPCExamples{HelpExampleCli("setmocktime", "1700000000") + HelpExampleRpc("setmocktime", "1700000000")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        if (!node.IsRegtest())
          throw JSONRPCError(RPC_METHOD_NOT_FOUND, "setmocktime is regtest-only");
        const int64_t t = req.params[0].getInt<int64_t>();
        if (t < 0)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "timestamp must be >= 0");
        node.SetMockTime(t);
        return UniValue();
      }};
}

RPCMethod reconsiderblock() {
  return RPCMethod{
      "reconsiderblock",
      "Removes invalidity status from a block and its descendants, reversing a prior invalidateblock.\n"
      "Re-activates the best chain afterwards (which may switch back to the reconsidered branch if it now\n"
      "has the most work).\n",
      {{"blockhash", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the hash of the block to reconsider"}},
      RPCResult{RPCResult::Type::ANY, "", "null on success"},
      RPCExamples{HelpExampleCli("reconsiderblock", "\"<hash>\"") + HelpExampleRpc("reconsiderblock", "\"<hash>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const auto hash = uint256::FromHex(req.params[0].get_str());
        if (!hash)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "blockhash must be a 32-byte hex string");
        if (!node.ReconsiderBlock(*hash))
          throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "Block not found");
        return UniValue();
      }};
}

RPCMethod submitanchor() {
  return RPCMethod{
      "submitanchor",
      "Submit a Bitcoin-anchoring anchor (observed on Bitcoin) for node-side re-verification.\n"
      "The node DERIVES the anchor block's confirmation depth from its OWN PoW/retarget-verified Bitcoin\n"
      "header chain (fed via submitbtcheaders, checkpoint-anchored at -btcanchorcheckpoint), verifies Merkle\n"
      "inclusion, and self-confirms the anchor's id (hashPow) against its own validated block at the anchor\n"
      "height, requiring the active chain to extend at least k blocks beyond it (rule:btcfinality);\n"
      "on success it raises the durable Bitcoin-final finality floor, below which no reorg is allowed\n"
      "regardless of Blake3 work. The caller (a specie-anchord sidecar) is trusted for LIVENESS ONLY: it\n"
      "cannot attest depth — an isolated / low-work header is not on the node's tracked chain, so it is\n"
      "rejected. REQUIRES -btcanchorcheckpoint; without a tracked chain there is no safe depth, so the call\n"
      "is refused rather than trusting the caller (a fabricated header + attested depth would otherwise mint\n"
      "fake, durable finality and could lock the node against a later honest reorg).\n",
      {
          {"btc_header",
           RPCArg::Type::STR_HEX,
           RPCArg::Optional::NO,
           "the 80-byte Bitcoin block header carrying the anchor (160 hex)"},
          {"anchor_tx",
           RPCArg::Type::STR_HEX,
           RPCArg::Optional::NO,
           "the raw Bitcoin transaction whose OP_RETURN is the SPCA anchor"},
          {"merkle_branch",
           RPCArg::Type::ARR,
           RPCArg::Optional::NO,
           "the Merkle inclusion branch: 32-byte sibling hashes (hex), leaf->root",
           {{"hash", RPCArg::Type::STR_HEX, RPCArg::Optional::OMITTED, "a sibling hash"}}},
          {"merkle_position",
           RPCArg::Type::NUM,
           RPCArg::Optional::NO,
           "the anchor tx's 0-based index in the Bitcoin block (branch left/right selector)"},
          {"min_confirmations",
           RPCArg::Type::NUM,
           RPCArg::Default{6},
           "required Bitcoin confirmation depth (default 6; values below 6 are rejected on non-regtest networks). The anchor block's ACTUAL depth is DERIVED from the node's own PoW/retarget-verified Bitcoin chain — never caller-attested — so this is only the minimum the derived depth must meet."},
      },
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::STR,
               "status",
               "advanced | already-final | not-deep-enough | not-yet-validated | conflict | awaiting-specie-depth (id matches but the active tip has not reached H + k — retry as the chain grows) | bad-pow | not-included | no-anchor | reorg-raced (verified but the raise lost to a reorg — retry)"},
              {RPCResult::Type::NUM, "finality_floor", "the finality floor after this submission"},
              {RPCResult::Type::NUM, "anchor_height", "the Specie height H the anchor commits to (0 if undecodable)"},
              {RPCResult::Type::STR_HEX, "btc_txid", "the anchor tx's Bitcoin txid"},
              {RPCResult::Type::BOOL, "advanced", "true iff this submission raised the finality floor"},
          }},
      RPCExamples{HelpExampleCli("submitanchor", "\"<hdr>\" \"<tx>\" \"[]\" 0 6") +
                  HelpExampleRpc("submitanchor", "\"<hdr>\", \"<tx>\", [], 0, 6")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);

        const std::vector<unsigned char> hdr_bytes = ParseHexV(req.params[0], "btc_header");
        const auto hdr = specie::spv::BtcHeaderFromBytes(std::span<const uint8_t>(hdr_bytes.data(), hdr_bytes.size()));
        if (!hdr)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "btc_header must be exactly 80 bytes");

        const std::vector<unsigned char> tx_bytes = ParseHexV(req.params[1], "anchor_tx");

        std::vector<uint256> branch;
        const UniValue& br = req.params[2];
        if (!br.isArray())
          throw JSONRPCError(RPC_INVALID_PARAMETER, "merkle_branch must be an array");
        if (br.size() > 32)
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "merkle_branch too long (max 32 levels — a Bitcoin block cannot have more)");
        for (size_t i = 0; i < br.size(); ++i) {
          const std::vector<unsigned char> hb = ParseHexV(br[i], "merkle_branch element");
          if (hb.size() != 32)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "each merkle_branch element must be 32 bytes");
          uint256 sib;
          std::memcpy(sib.begin(), hb.data(), 32);
          branch.push_back(sib);
        }

        const int64_t raw_position = req.params[3].getInt<int64_t>();
        if (raw_position < 0 || raw_position > std::numeric_limits<uint32_t>::max())
          throw JSONRPCError(RPC_INVALID_PARAMETER, "merkle_position out of range [0, 2^32-1]");
        const uint32_t position = static_cast<uint32_t>(raw_position);
        const bool regtest = node.IsRegtest();
        static constexpr int kMinConfsFloor = 6;
        const int min_confs = req.params[4].isNull() ? kMinConfsFloor : req.params[4].getInt<int>();
        if (!regtest && min_confs < kMinConfsFloor) {
          throw JSONRPCError(
              RPC_INVALID_PARAMETER,
              "min_confirmations below " + std::to_string(kMinConfsFloor) +
                  " is not accepted on a "
                  "non-regtest network: the depth gate is what makes an anchor cost real Bitcoin work, and the "
                  "finality floor it raises is durable and irreversible");
        }

        if (!node.BtcAnchorChainConfigured()) {
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "submitanchor requires the node's own Bitcoin SPV chain: set -btcanchorcheckpoint (+ "
                             "-btcanchorcheckpointheight) and feed headers via submitbtcheaders. The node DERIVES the "
                             "anchor's confirmation depth from that PoW/retarget-verified chain and will not raise the "
                             "durable finality floor on a caller-attested depth (a fabricated header + attested depth "
                             "mints fake, irreversible finality)");
        }

        // spec: def:btcanchor, def:hdrid
        auto id_at = [&node](uint64_t H) -> std::optional<specie::anchor::AnchorId> {
          return node.HeaderIdAtHeight(H);
        };

        const auto derived = node.BtcAnchorDepth(hdr->Hash());
        if (!derived)
          throw JSONRPCError(
              RPC_INVALID_PARAMETER,
              "the anchor block is not on the node's verified Bitcoin header chain — submit its header + burial "
              "headers via submitbtcheaders first (confirmation depth is derived from the node's own "
              "PoW-verified chain, never caller-attested)");
        const int64_t effective_depth = *derived;
        const uint256 pow_limit = node.BtcAnchorPowLimit();
        // spec: rule:btcfinality
        const int tip_h = node.Height();
        const uint64_t active_tip = tip_h > 0 ? static_cast<uint64_t>(tip_h) : 0;

        const auto results = specie::anchor::NodeVerifyAnchors(*hdr,
                                                               tx_bytes,
                                                               branch,
                                                               position,
                                                               effective_depth,
                                                               pow_limit,
                                                               node.FinalityFloor(),
                                                               active_tip,
                                                               min_confs,
                                                               id_at,
                                                               node.AnchorMagic());
        const uint256 txid = specie::anchor::BtcTxid(tx_bytes);

        const specie::anchor::IntakeResult* primary = &results.front();
        const specie::anchor::IntakeResult* first_conflict = nullptr;
        const specie::anchor::IntakeResult* first_unlatched_conflict = nullptr;
        const specie::anchor::IntakeResult* best_advanced = nullptr;
        bool any_advanced = false;
        bool any_awaiting_sync = false;
        bool any_storage_error = false;
        bool any_conflict_storage_error = false;
        bool any_conflict_cap_full = false;
        for (const auto& r : results) {
          if (r.status == specie::anchor::IntakeStatus::Conflict) {
            using CR = specie::node::NodeContext::ConflictRecordResult;
            const CR cr =
                node.RecordAnchorConflictIfStillConflicting(r.anchor.height, r.anchor.id, txid, hdr->Hash(), min_confs);
            if (cr == CR::Recorded || cr == CR::Duplicate) {
              if (!first_conflict)
                first_conflict = &r;
              LOG_ERROR_RL("ANCHOR CONFLICT at Specie height {}: a Bitcoin-confirmed anchor commits id {} "
                           "which does NOT match our validated block id at that height (btc_txid={}). Not "
                           "auto-reorging. Investigate: competing/attacker chain, or this node is on a "
                           "minority fork.",
                           static_cast<uint64_t>(r.anchor.height),
                           HexStr(r.anchor.id),
                           txid.GetHex());
            } else if (cr == CR::PersistFailed) {
              any_conflict_storage_error = true;
              if (!first_unlatched_conflict)
                first_unlatched_conflict = &r;
            } else if (cr == CR::CapacityFull) {
              any_conflict_cap_full = true;
              if (!first_unlatched_conflict)
                first_unlatched_conflict = &r;
            }
          } else if (r.status == specie::anchor::IntakeStatus::Advanced) {
            using FR = specie::node::NodeContext::FloorRaiseResult;
            const FR fr =
                node.RaiseFinalityFloorForBtcAnchorEx(r.anchor.height, r.anchor.id, hdr->Hash(), txid, min_confs);
            if (fr == FR::Raised) {
              any_advanced = true;
            } else if (fr == FR::AwaitingSync) {
              any_awaiting_sync = true;
            } else if (fr == FR::StorageError) {
              any_storage_error = true;
            }
            if (!best_advanced || r.anchor.height > best_advanced->anchor.height)
              best_advanced = &r;
          }
        }
        if (first_conflict) {
          primary = first_conflict;
        } else if (first_unlatched_conflict) {
          primary = first_unlatched_conflict;
        } else if (best_advanced) {
          primary = best_advanced;
        } else {
          for (const auto wanted : {specie::anchor::IntakeStatus::AwaitingSpecieDepth,
                                    specie::anchor::IntakeStatus::NotYetValidated,
                                    specie::anchor::IntakeStatus::NotDeepEnough,
                                    specie::anchor::IntakeStatus::AlreadyFinal}) {
            bool found = false;
            for (const auto& r : results) {
              if (r.status == wanted) {
                primary = &r;
                found = true;
                break;
              }
            }
            if (found)
              break;
          }
        }
        const auto& res = *primary;
        const bool advanced = any_advanced;

        using S = specie::anchor::IntakeStatus;
        const char* status = "no-anchor";
        switch (res.status) {
        case S::Advanced:
          if (any_storage_error && !advanced)
            status = "storage-error";
          else if (any_awaiting_sync && !advanced)
            status = "awaiting-sync";
          else
            status = specie::anchor::AnchorAdvancedStatus(advanced, node.FinalityFloor(), res.anchor.height);
          break;
        case S::AlreadyFinal:
          status = "already-final";
          break;
        case S::NotDeepEnough:
          status = "not-deep-enough";
          break;
        case S::NotYetValidated:
          status = "not-yet-validated";
          break;
        case S::Conflict:
          if (any_conflict_storage_error)
            status = "storage-error";
          else if (first_conflict)
            status = "conflict";
          else if (any_conflict_cap_full)
            status = "conflict-cap-reached";
          else
            status = "reorg-raced";
          break;
        case S::AwaitingSpecieDepth:
          status = "awaiting-specie-depth";
          break;
        case S::BadPoW:
          status = "bad-pow";
          break;
        case S::NotIncluded:
          status = "not-included";
          break;
        case S::NoAnchor:
          status = "no-anchor";
          break;
        }

        UniValue o(UniValue::VOBJ);
        o.pushKV("status", status);
        o.pushKV("finality_floor", node.FinalityFloor());
        o.pushKV("anchor_height", static_cast<uint64_t>(res.anchor.height));
        o.pushKV("btc_txid", txid.GetHex());
        o.pushKV("advanced", advanced);
        return o;
      }};
}

RPCMethod submitbtcheaders() {
  return RPCMethod{
      "submitbtcheaders",
      "Feed Bitcoin block headers into the node's own SPV header chain (positional gate-two-coinbase-outputs variant). The node verifies each\n"
      "header's PoW + difficulty continuity ITSELF; submitanchor then DERIVES an anchor's confirmation depth\n"
      "from this chain instead of trusting a caller-supplied btc_depth. Requires a Bitcoin anchor checkpoint\n"
      "configured on the node; headers must chain forward from the tip (a gap or bad header stops the batch).\n",
      {
          {"headers",
           RPCArg::Type::ARR,
           RPCArg::Optional::NO,
           "80-byte Bitcoin block headers (160 hex each), parent->child order",
           {{"header", RPCArg::Type::STR_HEX, RPCArg::Optional::OMITTED, "an 80-byte header"}}},
      },
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::NUM,
               "accepted",
               "headers accepted (new or duplicate) before a gap/reject; -1 if the anchor chain is not configured"},
              {RPCResult::Type::NUM,
               "tip_height",
               "the node's Bitcoin SPV tip height after the feed (-1 if not configured)"},
              {RPCResult::Type::STR_HEX,
               "tip_hash",
               "the node's Bitcoin SPV tip block hash after the feed — the feeder syncs by hash (not height alone) so a Bitcoin reorg does not stall the feed"},
          }},
      RPCExamples{HelpExampleCli("submitbtcheaders", "'[\"<hdr0>\",\"<hdr1>\"]'")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const UniValue& hs = req.params[0];
        if (!hs.isArray())
          throw JSONRPCError(RPC_INVALID_PARAMETER, "headers must be an array");
        static constexpr size_t kMaxBtcHeaderBatch = 2000;
        if (hs.size() > kMaxBtcHeaderBatch)
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "too many headers in one call (max " + std::to_string(kMaxBtcHeaderBatch) + ")");
        std::vector<specie::spv::BtcHeader> headers;
        headers.reserve(hs.size());
        for (size_t i = 0; i < hs.size(); ++i) {
          const std::vector<unsigned char> hb = ParseHexV(hs[i], "header");
          const auto h = specie::spv::BtcHeaderFromBytes(std::span<const uint8_t>(hb.data(), hb.size()));
          if (!h)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "each header must be exactly 80 bytes");
          headers.push_back(*h);
        }
        UniValue o(UniValue::VOBJ);
        try {
          o.pushKV("accepted", node.SubmitBtcHeaders(headers));
        } catch (const dbwrapper_error& e) {
          throw JSONRPCError(RPC_DATABASE_ERROR, e.what());
        }
        o.pushKV("tip_height", node.BtcAnchorTipHeight());
        o.pushKV("tip_hash", node.BtcAnchorTipHash().GetHex());
        return o;
      }};
}

RPCMethod getanchor() {
  return RPCMethod{
      "getanchor",
      "Return the Bitcoin-anchoring commitment a producer should publish: the 32-byte header identifier\n"
      "(hashPow) of the validated block at height (tip - confirmations), which any full node will\n"
      "self-confirm against its own chain. Feed {height, id} to specie-anchorpublish / PublishAnchor.\n"
      "`confirmations` is the SPECIE-side depth below the tip to anchor, so the height is unlikely to be\n"
      "reorged before the anchor lands on Bitcoin.\n",
      {{"confirmations",
        RPCArg::Type::NUM,
        RPCArg::Default{6},
        "Specie-side depth below the tip to anchor (default 6)"}},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::NUM, "height", "the Specie height H the returned id commits to"},
              {RPCResult::Type::STR_HEX,
               "id",
               "id_H — publish this as the anchor's 32-byte header identifier (64 hex chars; hashPow of the block at H)"},
              {RPCResult::Type::NUM, "tip", "the current chain tip height"},
              {RPCResult::Type::NUM, "confirmations", "the Specie-side depth used (tip - height)"},
              {RPCResult::Type::STR,
               "magic",
               "the 4-byte ASCII anchor magic for this Specie network (SPCA mainnet, SPCT testnet, SPCR regtest)"},
          }},
      RPCExamples{HelpExampleCli("getanchor", "6") + HelpExampleRpc("getanchor", "6")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const int confs = req.params[0].isNull() ? 6 : req.params[0].getInt<int>();
        if (confs < 0)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "confirmations must be >= 0");
        std::string err;
        const auto snap = node.GetAnchorSnapshot(confs, &err);
        if (!snap) {
          const auto code =
              (err.find("chain too short") != std::string::npos) ? RPC_INVALID_PARAMETER : RPC_INTERNAL_ERROR;
          throw JSONRPCError(code, err.empty() ? "could not obtain anchor snapshot" : err);
        }
        UniValue o(UniValue::VOBJ);
        o.pushKV("height", snap->height);
        o.pushKV("id", snap->id_hex);
        o.pushKV("tip", snap->tip);
        o.pushKV("confirmations", confs);
        o.pushKV("magic", std::string(reinterpret_cast<const char*>(snap->magic.data()), snap->magic.size()));
        return o;
      }};
}

RPCMethod getbridgemembership() {
  return RPCMethod{
      "getbridgemembership",
      "Everything a DESTINATION chain needs to open set-membership of a bridge-out lock leaf against this\n"
      "block's header. Verification order on the destination side:\n"
      "  1. Verify the chain-aggregate proof for finalized tip H.\n"
      "  2. Verify a gethistoryproof receipt for `hash` at `height` against that aggregate to obtain\n"
      "     the authenticated header `header_h`.\n"
      "  3. Read `bridgeRoot` FROM THE RECEIPT-AUTHENTICATED HEADER `header_h` (the `bridge_root` field\n"
      "     here is informational only and MUST equal `header_h.bridgeRoot`).\n"
      "  4. Verify `header_h.bridgeRoot == h2(bridge_state_root, bridge_op_digest)`, then fold the\n"
      "     revealed `leaves` to reproduce `bridge_op_digest` and locate your lock `pair` among them.\n"
      "Each leaf is rebuilt as h2(op_word, pair) with op_word = [op_type, tx_index, index&0xffff,\n"
      "index>>16, gross&0xffff, (gross>>16)&0xffff, 0^6] — a RELEASE (op-4) folds its placement `index`\n"
      "and `gross`, so reconstructors MUST read both and never assume 0.\n"
      "\n"
      "The node REFUSES to answer unless it can reproduce the header's committed bridgeRoot from the block's\n"
      "own body and the replayed bridge state — a membership triple that does not verify is never served.\n",
      {{"blockhash", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "The block to open membership against"}},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::STR_HEX, "hash", "the block hash this membership opening describes"},
              {RPCResult::Type::STR_HEX,
               "header",
               "the block's serialized 292-byte header (584 hex); authenticate via gethistoryproof"},
              {RPCResult::Type::BOOL, "on_active_chain", "whether this block is currently on the active chain"},
              {RPCResult::Type::NUM, "height", "the block's height"},
              {RPCResult::Type::STR_HEX,
               "bridge_root",
               "informational copy of the header's committed bridgeRoot (compare against receipt-authenticated header_h)"},
              {RPCResult::Type::STR_HEX, "bridge_state_root", "the state half (registry+nullifier fold)"},
              {RPCResult::Type::STR_HEX,
               "bridge_op_digest",
               "MD-fold over this block's op-3/4/5 leaves (zero if none)"},
              {RPCResult::Type::ARR,
               "leaves",
               "the revealed bridge-op leaves, in FOLD order",
               {
                   {RPCResult::Type::OBJ,
                    "",
                    "",
                    {
                        {RPCResult::Type::NUM, "op_type", "3 lock / 4 release / 5 register"},
                        {RPCResult::Type::NUM, "tx_index", "the leaf's tx_index"},
                        {RPCResult::Type::NUM,
                         "index",
                         "placement slot folded into op_word limbs 2/3 for op-4 "
                         "release; 0 for op-3 lock / op-5 register. Additive field (schema v2). A release leaf "
                         "CANNOT be reconstructed without it — reconstructors MUST read it, never default to 0."},
                        {RPCResult::Type::NUM,
                         "gross",
                         "gross amount folded into op_word limbs 4/5 for op-4 "
                         "release; 0 for op-3 lock / op-5 register."},
                        {RPCResult::Type::STR_HEX, "pair", "the leaf's right operand: h2(commitment, mint_commitment)"},
                        {RPCResult::Type::STR_HEX,
                         "leaf",
                         "h2(op_word, pair), op_word = [op_type, tx_index, index&0xffff, index>>16, gross&0xffff, (gross>>16)&0xffff, 0^6]"},
                        {RPCResult::Type::STR_HEX, "chain_id", true, "op-4 release source chain_id (96 hex)"},
                        {RPCResult::Type::NUM, "release_fee", true, "op-4 release fee paid to coinbase"},
                        {RPCResult::Type::NUM, "net", true, "op-4 net coin amount minted (gross - release_fee)"},
                        {RPCResult::Type::STR_HEX, "dest_owner", true, "op-4 destination owner Word (96 hex)"},
                        {RPCResult::Type::STR_HEX, "nf", true, "op-4 nullifier Word (96 hex)"},
                        {RPCResult::Type::NUM, "slot", true, "op-4 placement slot (= index)"},
                    }},
               }},
          }},
      RPCExamples{HelpExampleCli("getbridgemembership", "\"<blockhash>\"") +
                  HelpExampleRpc("getbridgemembership", "\"<blockhash>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const auto m = node.GetBridgeMembership(req.params[0].get_str());
        if (!m.found)
          throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "Block not found");
        if (!m.serveable)
          throw JSONRPCError(RPC_INTERNAL_ERROR, "cannot serve bridge membership: " + m.reason);
        UniValue o(UniValue::VOBJ);
        o.pushKV("hash", m.hash);
        o.pushKV("header", m.header);
        o.pushKV("on_active_chain", m.on_active_chain);
        o.pushKV("height", m.height);
        o.pushKV("bridge_root", m.bridge_root);
        o.pushKV("bridge_state_root", m.bridge_state_root);
        o.pushKV("bridge_op_digest", m.bridge_op_digest);
        UniValue arr(UniValue::VARR);
        for (const auto& L : m.leaves) {
          UniValue e(UniValue::VOBJ);
          e.pushKV("op_type", static_cast<int>(L.op_type));
          e.pushKV("tx_index", static_cast<int>(L.tx_index));
          e.pushKV("index", static_cast<uint64_t>(L.index));
          e.pushKV("gross", L.gross);
          e.pushKV("pair", L.pair);
          e.pushKV("leaf", L.leaf);
          if (L.op_type == 4) {
            e.pushKV("chain_id", L.chain_id);
            e.pushKV("release_fee", L.release_fee);
            e.pushKV("net", L.net);
            e.pushKV("dest_owner", L.dest_owner);
            e.pushKV("nf", L.nf);
            e.pushKV("slot", static_cast<uint64_t>(L.slot));
          }
          arr.push_back(e);
        }
        o.pushKV("leaves", arr);
        return o;
      }};
}

RPCMethod getfinalityinfo() {
  return RPCMethod{
      "getfinalityinfo",
      "Bitcoin-anchoring finality status: the current Bitcoin-final floor height below which the node will\n"
      "not reorg, regardless of Blake3 work. Also reports whether finality is CONTESTED — a Bitcoin-confirmed\n"
      "anchor disagreed with this node's validated block at some height (network id). The node does not auto-reorg and\n"
      "does not halt; a human investigates (see the anchor-conflict runbook) and cautious consumers may pause.\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::NUM, "finality_floor", "the deepest Bitcoin-final Specie height (0 = none)"},
              {RPCResult::Type::NUM, "height", "the current chain tip height"},
              {RPCResult::Type::BOOL,
               "finality_contested",
               "true iff an unacknowledged anchor conflict is latched (clear with clearanchoralert)"},
              {RPCResult::Type::BOOL,
               "anchor_conflict_unpersisted",
               "true iff at least one latched conflict failed durable persistence and is RAM-only until retried"},
              {RPCResult::Type::OBJ,
               "anchor_conflict",
               true,
               "the oldest latched conflict (present only when finality_contested)",
               {
                   {RPCResult::Type::NUM, "height", "the Specie height H the conflicting anchor commits to"},
                   {RPCResult::Type::STR_HEX, "our_id", "our validated block's id (hashPow) at H"},
                   {RPCResult::Type::STR_HEX, "anchored_id", "the id the Bitcoin-confirmed anchor committed at H"},
                   {RPCResult::Type::STR_HEX, "btc_txid", "the Bitcoin tx that carried the conflicting anchor"},
               }},
              {RPCResult::Type::ARR,
               "anchor_conflicts",
               "all latched unacknowledged anchor conflicts (clear individually by height with clearanchoralert)",
               {
                   {RPCResult::Type::OBJ,
                    "",
                    "",
                    {
                        {RPCResult::Type::NUM, "height", "the Specie height H"},
                        {RPCResult::Type::STR_HEX, "our_id", "our validated block's id at H"},
                        {RPCResult::Type::STR_HEX, "anchored_id", "the anchored id at H"},
                        {RPCResult::Type::STR_HEX, "btc_txid", "the Bitcoin txid carrying the conflict"},
                    }},
               }},
              {RPCResult::Type::BOOL, "btc_anchoring_configured", "true iff the node tracks a Bitcoin SPV chain"},
              {RPCResult::Type::NUM, "btc_spv_tip_height", "tracked Bitcoin SPV tip height (-1 if unconfigured)"},
              {RPCResult::Type::NUM,
               "btc_spv_tip_time",
               "tracked Bitcoin SPV tip header timestamp (0 if unconfigured)"},
              {RPCResult::Type::NUM,
               "btc_spv_checkpoint_height",
               "configured Bitcoin SPV checkpoint height (-1 if unconfigured)"},
              {RPCResult::Type::STR_HEX,
               "btc_spv_checkpoint_hash",
               "configured Bitcoin SPV checkpoint block hash (empty if unconfigured)"},
              {RPCResult::Type::BOOL,
               "btc_spv_caught_up",
               "true iff the tracked Bitcoin SPV tip is within 6 hours of local time"},
              {RPCResult::Type::STR,
               "floor_backing_status",
               "none | backed | awaiting-spv-catchup | unbacked | unconfigured"},
              {RPCResult::Type::BOOL,
               "floor_unbacked",
               "true iff the justifying Bitcoin anchor is no longer confirmed on the tracked Bitcoin chain"},
              {RPCResult::Type::BOOL,
               "floor_stranded",
               "true iff a heavier valid Specie branch forking below the finality floor is being refused"},
              {RPCResult::Type::OBJ,
               "floor_refused_branch",
               true,
               "heaviest valid Specie branch refused by the finality floor (present only when floor_stranded)",
               {
                   {RPCResult::Type::STR_HEX, "tip", "tip block hash of the refused heavier branch"},
                   {RPCResult::Type::NUM, "tip_height", "height of the refused heavier branch"},
                   {RPCResult::Type::NUM, "fork_height", "common ancestor height below the finality floor"},
               }},
          }},
      RPCExamples{HelpExampleCli("getfinalityinfo", "") + HelpExampleRpc("getfinalityinfo", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        UniValue o(UniValue::VOBJ);
        o.pushKV("finality_floor", node.FinalityFloor());
        o.pushKV("height", node.Height());
        const auto conflicts = node.GetAnchorConflicts();
        o.pushKV("finality_contested", !conflicts.empty());
        o.pushKV("anchor_conflict_unpersisted", node.HasUnpersistedAnchorConflict());
        auto make_conflict_obj = [](const specie::node::NodeContext::AnchorConflict& item) -> UniValue {
          UniValue c(UniValue::VOBJ);
          c.pushKV("height", item.height);
          c.pushKV("our_id", HexStr(item.our_id));
          c.pushKV("anchored_id", HexStr(item.anchored_id));
          uint256 txid;
          std::memcpy(txid.begin(), item.btc_txid.data(), 32);
          c.pushKV("btc_txid", txid.GetHex());
          return c;
        };
        if (!conflicts.empty())
          o.pushKV("anchor_conflict", make_conflict_obj(conflicts.front()));
        UniValue carr(UniValue::VARR);
        for (const auto& item : conflicts)
          carr.push_back(make_conflict_obj(item));
        o.pushKV("anchor_conflicts", carr);

        const bool cfg = node.BtcAnchorChainConfigured();
        o.pushKV("btc_anchoring_configured", cfg);
        o.pushKV("btc_spv_tip_height", node.BtcAnchorTipHeight());
        o.pushKV("btc_spv_tip_time", static_cast<int64_t>(node.BtcAnchorTipTime()));
        o.pushKV("btc_spv_checkpoint_height", node.BtcAnchorCheckpointHeight());
        o.pushKV("btc_spv_checkpoint_hash", cfg ? node.BtcAnchorCheckpointHash().GetHex() : "");
        o.pushKV("btc_spv_caught_up", node.BtcAnchorCaughtUp());
        o.pushKV("floor_backing_status", node.BtcFloorBackingStatus());
        o.pushKV("floor_unbacked", node.IsFloorUnbacked());
        const auto refused = node.GetFloorRefusedBranch();
        o.pushKV("floor_stranded", refused.has_value());
        if (refused) {
          UniValue rb(UniValue::VOBJ);
          rb.pushKV("tip", refused->tip_hex);
          rb.pushKV("tip_height", refused->tip_height);
          rb.pushKV("fork_height", refused->fork_height);
          o.pushKV("floor_refused_branch", rb);
        }
        return o;
      }};
}

RPCMethod clearanchoralert() {
  return RPCMethod{
      "clearanchoralert",
      "Acknowledge and clear a latched Bitcoin-anchor CONFLICT alert after investigating it (see the\n"
      "anchor-conflict runbook). The conflict is a security signal with no automatic recovery, so it clears\n"
      "ONLY via this explicit operator ack. This does NOT change fork choice or the finality floor — it only\n"
      "dismisses the alert. Atomically refuses whenever more than one latched conflict matches the selector\n"
      "(pass height, and btc_txid / anchored_id when multiple conflicts exist at the same height).\n",
      {
          {"height",
           RPCArg::Type::NUM,
           RPCArg::Optional::OMITTED,
           "Specie height to clear (required if multiple conflicts are latched)"},
          {"btc_txid",
           RPCArg::Type::STR_HEX,
           RPCArg::Optional::OMITTED,
           "64-hex Bitcoin txid (display order, as shown by getfinalityinfo) when multiple conflicts share a height"},
          {"anchored_id",
           RPCArg::Type::STR_HEX,
           RPCArg::Optional::OMITTED,
           "64-hex anchored Specie block id (as shown by getfinalityinfo) when one Bitcoin tx has multiple conflicts at a height"},
      },
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::BOOL, "cleared", "true iff a latched conflict was cleared"},
                    {RPCResult::Type::NUM, "remaining", "number of latched conflicts still remaining"},
                }},
      RPCExamples{HelpExampleCli("clearanchoralert", "") + HelpExampleRpc("clearanchoralert", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        std::optional<uint64_t> only_h;
        std::optional<std::array<uint8_t, 32>> only_txid;
        std::optional<std::array<uint8_t, 32>> only_anchored;
        if (!req.params[0].isNull()) {
          const int64_t raw_h = req.params[0].getInt<int64_t>();
          if (raw_h < 0)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "height must be >= 0");
          only_h = static_cast<uint64_t>(raw_h);
        }
        if (!req.params[1].isNull()) {
          const std::string tx_hex = req.params[1].get_str();
          const auto parsed = uint256::FromHex(tx_hex);
          if (!parsed)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "btc_txid must be a 64-character hex string");
          std::array<uint8_t, 32> raw{};
          std::memcpy(raw.data(), parsed->begin(), 32);
          only_txid = raw;
        }
        if (!req.params[2].isNull()) {
          const std::string id_hex = req.params[2].get_str();
          const auto bytes = ParseHex(id_hex);
          if (id_hex.size() != 64 || bytes.size() != 32)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "anchored_id must be a 64-character hex string");
          std::array<uint8_t, 32> raw{};
          std::memcpy(raw.data(), bytes.data(), 32);
          only_anchored = raw;
        }
        const auto oc = node.ClearAnchorConflict(only_h, only_txid, only_anchored);
        if (oc.storage_error) {
          throw JSONRPCError(RPC_DATABASE_ERROR,
                             "could not erase the conflict record (storage error); the alert is PRESERVED — resolve "
                             "storage and retry the acknowledgement");
        }
        if (oc.multiple_conflicts) {
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "multiple latched anchor conflicts match the selector; pass height, btc_txid, and/or "
                             "anchored_id to clear one without dismissing others");
        }
        if (!oc.cleared && oc.had_conflict && (only_h || only_txid || only_anchored)) {
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "no latched conflict matches the given selector (lowest latched conflict is at height " +
                                 std::to_string(oc.latched_height) + ")");
        }
        UniValue o(UniValue::VOBJ);
        o.pushKV("cleared", oc.cleared);
        o.pushKV("remaining", static_cast<uint64_t>(oc.remaining));
        return o;
      }};
}

RPCMethod getaggproofinfo() {
  return RPCMethod{
      "getaggproofinfo",
      "Rule-aggproof coverage status: how far the recursive-proof coverage reaches, whether this node\n"
      "produces aggregates, and whether the chain is HALTED at the coverage cap (the k-deferred halt — a\n"
      "heavier chain is known but cannot connect until an aggregate covers it). This is the chain-halting\n"
      "layer of finality. `halted` is already suppressed during initial block download (where best_header\n"
      "racing ahead of blocks is the NORMAL transient of acquisition-in-progress), so it means\n"
      "acquisition-FAILED — safe to page on directly. Also watch a `coverage_height` that stops advancing.\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::BOOL,
               "enforce",
               "whether rule:aggproof is ENFORCED at connect (-aggproof); if false the rest is advisory"},
              {RPCResult::Type::BOOL, "proving", "whether this node runs an aggregate producer (-prove)"},
              {RPCResult::Type::BOOL,
               "relay",
               "whether an aggregate store/relay is present (else coverage_height is -1)"},
              {RPCResult::Type::BOOL,
               "initialblockdownload",
               "whether the node is still in IBD (best_header ahead of blocks is normal here; halted is suppressed)"},
              {RPCResult::Type::NUM,
               "agg_lag",
               "AGG_LAG — the k-deferral depth (blocks at/below it are the exempt ramp)"},
              {RPCResult::Type::NUM, "tip_height", "the active chain tip height"},
              {RPCResult::Type::NUM, "best_header_height", "the most-work header known (may exceed the tip)"},
              {RPCResult::Type::NUM,
               "coverage_height",
               "deepest active-chain height with a held+valid aggregate (-1 = none)"},
              {RPCResult::Type::NUM,
               "blocking_coverage_height",
               "deepest height with a held+valid aggregate on the branch this node is BLOCKED on (the best-known header's branch; -1 = none). Equals coverage_height whenever that header is on the active chain"},
              {RPCResult::Type::NUM,
               "max_connectable_height",
               "highest ACTIVE-chain height connectable given coverage = max(agg_lag, coverage_height + agg_lag)"},
              {RPCResult::Type::BOOL,
               "halted",
               "enforce AND not-IBD AND best_header_height is beyond what ITS OWN branch's coverage can connect, i.e. > max(agg_lag, blocking_coverage_height + agg_lag) — the k-deferred halt (acquisition failed). Not max_connectable_height, which is the active chain's and rises with progress on a branch this node is not blocked on"},
              {RPCResult::Type::NUM,
               "blocked_seconds",
               "seconds coverage has been frozen on the branch this node is blocked on (the best-known header's branch, not necessarily the active chain reported in coverage_height) while halted (0 if not halted) — a small/zero value is healthy-slow acquisition, a growing one is stuck"},
              {RPCResult::Type::NUM,
               "failed_rounds",
               "aggregate-acquisition (GETAGGTIP) rounds that failed to supply a usable aggregate in the current blocked episode (resets on any coverage advance on the blocking branch). Evidence of unsuccessful requests from THIS node's peers — NOT proof the whole network lacks proofs; zero does not establish health (there may be no peers / no requests issued)"},
              {RPCResult::Type::NUM,
               "own_production_height",
               "the highest height THIS node folded and durably committed itself, this session (-1 = none yet). Authorship, not availability: an aggregate adopted from a peer raises coverage_height without moving this. A HIGH-WATER MARK, not a tally: one local fold at the tip sets this to coverage_height however many lower heights were adopted, so the distance to coverage_height counts nothing — folds_this_session is the count. Session-scoped because the store records what is held, never who folded it"},
              {RPCResult::Type::NUM,
               "folds_this_session",
               "aggregates THIS producer has folded since process start (excludes durably-resumed coverage) — the denominator for the prove-time stats"},
              {RPCResult::Type::NUM,
               "last_prove_ms",
               "wall time of the successful fold of the most recently committed block (ms) — ONE block's prove cost, not a pass total; -1 = none folded yet this session"},
              {RPCResult::Type::NUM,
               "avg_prove_ms",
               "mean per-fold wall time over folds_this_session (ms); -1 = none yet"},
              {RPCResult::Type::NUM,
               "frontier_aggregate_bytes",
               "SAGG size of the held aggregate at coverage_height (bytes); -1 = none/unavailable"},
          }},
      RPCExamples{HelpExampleCli("getaggproofinfo", "") + HelpExampleRpc("getaggproofinfo", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        const auto s = EnsureNodeContext(req.context).GetAggproofStatus();
        UniValue o(UniValue::VOBJ);
        o.pushKV("enforce", s.enforce);
        o.pushKV("proving", s.proving);
        o.pushKV("relay", s.relay);
        o.pushKV("initialblockdownload", s.initialblockdownload);
        o.pushKV("agg_lag", s.agg_lag);
        o.pushKV("tip_height", s.tip_height);
        o.pushKV("best_header_height", s.best_header_height);
        o.pushKV("coverage_height", s.coverage_height);
        o.pushKV("blocking_coverage_height", s.blocking_coverage_height);
        o.pushKV("max_connectable_height", s.max_connectable_height);
        o.pushKV("halted", s.halted);
        o.pushKV("blocked_seconds", s.blocked_seconds);
        o.pushKV("failed_rounds", s.failed_rounds);
        o.pushKV("own_production_height", s.own_production_height);
        o.pushKV("folds_this_session", s.folds_this_session);
        o.pushKV("last_prove_ms", s.last_prove_ms);
        o.pushKV("avg_prove_ms", s.avg_prove_ms);
        o.pushKV("frontier_aggregate_bytes", s.frontier_aggregate_bytes);
        return o;
      }};
}

RPCMethod getfrontierinfo() {
  return RPCMethod{
      "getfrontierinfo",
      "Membership follower status (-servemembership): a durable trailing coin state at tip - AGG_LAG whose\n"
      "root equals the aggregate-proven frontier root, used to serve light-client inclusion proofs.\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::BOOL, "enabled", "whether -servemembership is on"},
              {RPCResult::Type::NUM, "height", true, "the confirmed-frontier height (when enabled)"},
              {RPCResult::Type::STR_HEX,
               "root",
               true,
               "the frontier state root, 48-byte hex (present only when enabled AND healthy)"},
              {RPCResult::Type::BOOL, "healthy", true, "false => stalled / engine-faulted: not serving (when enabled)"},
              {RPCResult::Type::NUM, "blocked_at", true, "the height the follower is stuck below, or 0 (when enabled)"},
              {RPCResult::Type::NUM,
               "blocked_rounds",
               true,
               "consecutive drive rounds that made no progress (when enabled)"},
          }},
      RPCExamples{HelpExampleCli("getfrontierinfo", "") + HelpExampleRpc("getfrontierinfo", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto* f = EnsureNodeContext(req.context).Frontier();
        UniValue o(UniValue::VOBJ);
        o.pushKV("enabled", f != nullptr);
        if (f) {
          const auto st = f->GetStatus();
          o.pushKV("height", st.height);
          o.pushKV("healthy", st.healthy);
          if (st.has_root)
            o.pushKV("root", ToHex(st.root.data(), 48));
          o.pushKV("blocked_at", st.blocked_at);
          o.pushKV("blocked_rounds", st.blocked_rounds);
        }
        return o;
      }};
}

UniValue SubmitBlockReply(specie::chainstate::BlockSubmitOutcome outcome) {
  using O = specie::chainstate::BlockSubmitOutcome;
  // EXHAUSTIVE: the no-default switch called here is inlined from a header, and this file
  // builds with -Werror=switch, so a new enum value fails to compile here.
  switch (outcome) {
  case O::CONNECTED:
    return UniValue();
  case O::ALREADY_HAVE:
    return "duplicate";
  case O::STORED:
    return "inconclusive";
  case O::AGG_PENDING:
    return "inconclusive";
  case O::ORPHAN:
    return "inconclusive";
  case O::LOW_WORK:
    return "inconclusive";
  case O::TIME_FUTURE:
    return "time-too-new";
  case O::CACHED_INVALID:
    return "duplicate-invalid";
  case O::SYSTEM_ERROR:
    throw JSONRPCError(RPC_INTERNAL_ERROR, "submit failed (coin-state/IO)");
  case O::INVALID:
    return "rejected";
  }
  return "inconclusive";
}

UniValue BuildMembershipResponse(specie::node::FrontierFollower::ProofOutcome outcome,
                                 const specie::ledger::MembershipProof& p,
                                 int64_t height,
                                 const std::string& blockhash) {
  using PO = specie::node::FrontierFollower::ProofOutcome;
  if (outcome == PO::Stalled)
    throw JSONRPCError(RPC_MISC_ERROR,
                       "membership follower is STALLED (frontier divergence or un-revertable reorg) — this node "
                       "cannot serve proofs; its trailing state needs to be rebuilt. NOT an answer about the "
                       "commitment.");
  if (outcome == PO::Corrupt)
    throw JSONRPCError(RPC_DATABASE_ERROR,
                       "membership follower detected LOCAL CORRUPTION serving this commitment (the commitment->index "
                       "map disagrees with the frontier tree) — the coin's status is UNKNOWN, NOT absent; this node's "
                       "trailing state needs an fsck/rebuild.");
  UniValue o(UniValue::VOBJ);
  o.pushKV("present", p.present);
  o.pushKV("height", height);
  if (!blockhash.empty())
    o.pushKV("blockhash", blockhash);
  if (p.present) {
    o.pushKV("index", (uint64_t)p.index);
    o.pushKV("leaf", ToHex(p.leaf.data(), 48));
    UniValue sibs(UniValue::VARR);
    for (const auto& s : p.siblings)
      sibs.push_back(ToHex(s.data(), 48));
    o.pushKV("siblings", sibs);
  }
  return o;
}

std::string HistWordToHex(const specie_core::W12& w) {
  const std::array<uint8_t, 48> be = specie::ledger::WordToBytesBE(w);
  return HexStr(be);
}

RPCMethod gethistoryproof() {
  return RPCMethod{
      "gethistoryproof",
      "Position-derived history receipt for a block height against the accumulator (-servehistory).\n"
      "Returns the receipt bound to the node's CURRENT served tip: the tip id, the frontier count/root, the\n"
      "claimed block's full header, and the leaf->peak sibling path (path[0] = the level-0 sibling; an empty path\n"
      "means the block is itself a peak). The verifier folds the header's id up the path to its COVERING PEAK\n"
      "(not directly to hist_root), and binds that peak to the aggregate's authenticated history frontier.\n"
      "Errors with 'unavailable' while recovery is incomplete or the service is degraded.\n"
      "agg_available is a BEST-EFFORT report that THIS node has an aggregate FILE stored for tip_id locally\n"
      "(a metadata check: a regular file within the size cap) — NOT a guarantee the bytes are later readable or\n"
      "a verification verdict (a self-produced aggregate can be stored unverified). It is normally true for the\n"
      "default tip (that tip is chosen BECAUSE an aggregate is held), but an explicit tip_id may name a block\n"
      "this node has no aggregate for. Such a receipt is still usable by a client that supplies the matching\n"
      "aggregate itself; agg_available=false simply means this node has nothing stored for the frontier.\n"
      "WORD ENCODING: hist_root and each path[] entry are 96 hex = 12 limbs, each an 8-hex u32 rendered\n"
      "BIG-endian (MSB first) — the KAT/display form. The fold ABI's path-word wire packs each limb\n"
      "LITTLE-endian, so a client verifying through that ABI must, per limb, reverse the four bytes and KEEP\n"
      "the limb order — do NOT reverse the whole 48-byte word. The forms coincide only on byte-symmetric limbs\n"
      "(and an empty path needs no conversion); skipping the conversion will make an ordinary nonempty path fail\n"
      "verification.\n",
      {{"height", RPCArg::Type::NUM, RPCArg::Optional::NO, "the block height whose receipt to serve"},
       {"tip_id",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "the tip to serve against (hex). Default: the tip of the latest VERIFIED aggregate the node holds (which "
        "lags the header tip by ~AGG_LAG), NOT the header tip."}},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::STR_HEX, "tip_id", "the served tip's block id (the receipt is bound to this tip)"},
              {RPCResult::Type::NUM, "count", "the frontier size (served tip height + 1)"},
              {RPCResult::Type::STR_HEX,
               "hist_root",
               "the accumulator root at count (96 hex; 12 limbs, each u32 big-endian — see WORD ENCODING)"},
              {RPCResult::Type::NUM, "height", "the claimed block height"},
              {RPCResult::Type::STR_HEX, "header_h", "the claimed block's full header (on the served tip's chain)"},
              {RPCResult::Type::ARR,
               "path",
               "the leaf->peak sibling path (empty if the block is a peak)",
               {{RPCResult::Type::STR_HEX,
                 "",
                 "a sibling node, 96 hex (12 limbs, each u32 big-endian — reverse bytes per limb for the LE ABI wire; see WORD ENCODING)"}}},
              {RPCResult::Type::BOOL,
               "agg_available",
               "best-effort: an aggregate file is stored for tip_id "
               "(metadata presence within the size cap, NOT a readability or verification guarantee; normally true for the default tip, may be false for an explicit tip_id)"},
          }},
      RPCExamples{HelpExampleCli("gethistoryproof", "5") + HelpExampleRpc("gethistoryproof", "5")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        auto* h = node.History();
        if (!h)
          throw JSONRPCError(RPC_MISC_ERROR, "history accumulator not enabled (-servehistory)");
        const int64_t height = req.params[0].getInt<int64_t>();
        if (height < 0)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "height must be >= 0");

        std::string tip_hex;
        uint64_t count = 0;
        if (!req.params[1].isNull()) {
          tip_hex = req.params[1].get_str();
          const auto th = node.HeightOfBlockHex(tip_hex);
          if (!th)
            throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "tip_id is not a known block");
          count = *th + 1;
        } else {
          const auto sel = node.LatestAggregateTip();
          if (!sel)
            throw JSONRPCError(RPC_MISC_ERROR, "no verified aggregate held yet — history receipt unavailable");
          tip_hex = sel->first;
          count = sel->second;
        }
        const auto tip_u = uint256::FromHex(tip_hex);
        if (!tip_u)
          throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "tip_id is not a valid hash");
        std::array<uint8_t, 32> tip_internal{};
        std::memcpy(tip_internal.data(), tip_u->begin(), 32);

        const auto p = h->ServeProofAtTip(static_cast<uint64_t>(height), count, tip_internal);
        if (!p)
          throw JSONRPCError(
              RPC_MISC_ERROR,
              "history receipt unavailable (recovering, degraded, height out of range, or tip not on this chain)");
        const auto anc = node.AncestorHashHex(tip_hex, p->height);
        if (!anc)
          throw JSONRPCError(RPC_MISC_ERROR, "served tip no longer known (reorg) — retry");
        const auto hi = node.GetBlockHeaderInfo(*anc);
        if (!hi.found)
          throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "claimed block header not found");
        const bool agg_avail = node.AggregateSizeForBlockHex(tip_hex).has_value();
        if (agg_avail && node.GetHistoryReceiptVerifier() != nullptr) {
          const auto claim_hdr = TryParseHex<uint8_t>(hi.header_hex);
          if (!claim_hdr || claim_hdr->size() != specie::consensus::HEADER_BYTES)
            throw JSONRPCError(RPC_INTERNAL_ERROR, "claimed block header has unexpected size");
          uint8_t verified_id[32]{};
          const int32_t vrc = node.VerifyHistoryReceiptForTip(*node.GetHistoryReceiptVerifier(),
                                                              tip_hex,
                                                              p->height,
                                                              *claim_hdr,
                                                              p->path,
                                                              verified_id);
          if (vrc != 0)
            throw JSONRPCError(
                RPC_INTERNAL_ERROR,
                "served history receipt failed aggregate frontier verification (rc=" + std::to_string(vrc) + ")");
        }
        UniValue o(UniValue::VOBJ);
        o.pushKV("tip_id", tip_hex);
        o.pushKV("count", static_cast<int64_t>(p->count));
        o.pushKV("hist_root", HistWordToHex(p->hist_root));
        o.pushKV("height", static_cast<int64_t>(p->height));
        o.pushKV("header_h", hi.header_hex);
        UniValue path(UniValue::VARR);
        for (const auto& w : p->path)
          path.push_back(HistWordToHex(w));
        o.pushKV("path", path);
        o.pushKV("agg_available", agg_avail);
        return o;
      }};
}

RPCMethod getmembershipproof() {
  return RPCMethod{
      "getmembershipproof",
      "Inclusion proof for a commitment from the trailing membership follower at max(0, tip - AGG_LAG)\n"
      "(-servemembership). Returns the coin's index, leaf value, leaf->root sibling path, height, and\n"
      "blockhash. A light client MUST fetch and verify the chain aggregate for `blockhash` (or verify a\n"
      "newer aggregate plus a gethistoryproof receipt authenticating `blockhash`) and fold the proof to\n"
      "that aggregate's attested state-root public input — NEVER to an unauthenticated header stateRoot\n"
      "or a node-reported root. present=false => the commitment has no live index (the node's word, not\n"
      "a proof; this index-keyed tree cannot prove absence).\n"
      "WORD ENCODING: commitment (input), leaf, and every siblings[] entry are 96-hex Words encoded per-limb\n"
      "LITTLE-endian (12 limbs, each u32 LSB-first = the raw canonical Word bytes). This is NOT the gethistoryproof\n"
      "convention: hist_root and that method's path[] are per-limb BIG-endian. The RPC Word hex encoding is per\n"
      "method, not uniform — fold these bytes as-is here; do not byte-swap limbs for this method.\n",
      {{"commitment",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::NO,
        "the 48-byte commitment, hex (96 chars, per-limb little-endian)"}},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::BOOL, "present", "whether the commitment is live at the frontier"},
              {RPCResult::Type::NUM, "height", "the frontier height the proof is against"},
              {RPCResult::Type::STR_HEX,
               "blockhash",
               true,
               "the active-chain block hash at `height`; verify the aggregate for this block before trusting the proof"},
              {RPCResult::Type::NUM, "index", true, "the coin's allocator index (present only)"},
              {RPCResult::Type::STR_HEX,
               "leaf",
               true,
               "the leaf value = the commitment, 96 hex (per-limb little-endian; present only)"},
              {RPCResult::Type::ARR,
               "siblings",
               true,
               "the leaf->root sibling path, 96-hex per-limb-LE Words (present only)",
               {{RPCResult::Type::STR_HEX, "", "a sibling subtree root (per-limb little-endian)"}}},
          }},
      RPCExamples{HelpExampleCli("getmembershipproof", "\"<commitment-hex>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        auto& node = EnsureNodeContext(req.context);
        const specie::tx::Word c = WordFromHexParam(req.params[0], "commitment");
        specie::node::FrontierFollower::ProofOutcome outcome = specie::node::FrontierFollower::ProofOutcome::Stalled;
        specie::ledger::MembershipProof p;
        int64_t height = 0;
        std::string bh;
        if (!node.ServeMembershipProof(c.data(), outcome, p, height, bh))
          throw JSONRPCError(RPC_MISC_ERROR, "membership follower not enabled (-servemembership)");
        return BuildMembershipResponse(outcome, p, height, bh);
      }};
}

void RegisterNodeRpc(CRPCTable& t) {
  static const CRPCCommand commands[]{
      {"blockchain", &getaggproofinfo},
      {"blockchain", &getfrontierinfo},
      {"blockchain", &getmembershipproof},
      {"blockchain", &gethistoryproof},
      {"blockchain", &getblockchaininfo},
      {"blockchain", &getblockheader},
      {"blockchain", &getdifficulty},
      {"blockchain", &getblockcount},
      {"blockchain", &getbestblockhash},
      {"blockchain", &getaggregate},
      {"blockchain", &getaggregatebytes},
      {"blockchain", &getblockheadersbytes},
      {"blockchain", &getblockhash},
      {"blockchain", &getblock},
      {"blockchain", &getblockstats},
      {"blockchain", &getchaintips},
      {"blockchain", &invalidateblock},
      {"blockchain", &reconsiderblock},
      {"util", &setmocktime},
      {"blockchain", &getchaintxstats},
      {"blockchain", &waitfornewblock},
      {"blockchain", &getcoin},
      {"blockchain", &getmempoolinfo},
      {"blockchain", &getdeploymentinfo},
      {"util", &getindexinfo},
      {"util", &validateaddress},
      {"mining", &getmininginfo},
      {"mining", &getnetworkhashps},
      {"rawtransactions", &sendrawtransaction},
      {"rawtransactions", &getrawmempool},
      {"rawtransactions", &getmempoolentry},
      {"rawtransactions", &getrawtransaction},
      {"rawtransactions", &testmempoolaccept},
      {"mining", &getblocktemplate},
      {"mining", &submitblock},
      {"util", &logging},
      {"generating", &generatetoowner},
      {"generating", &generateblock},
      {"generating", &submitreleaseblock},
      {"generating", &stagerelease},
      {"generating", &getstagedreleasecount},
      {"generating", &clearstagedreleases},
      {"generating", &verifyrelease},
      {"blockchain", &getbridgeregistration},
      {"blockchain", &getbridgeeligibility},
      {"rawtransactions", &sendreleasebatch},
      {"rawtransactions", &verifyreleasebatch},
      {"rawtransactions", &getreleasemempool},
      {"blockchain", &submitanchor},
      {"blockchain", &submitbtcheaders},
      {"blockchain", &getfinalityinfo},
      {"blockchain", &clearanchoralert},
      {"blockchain", &getanchor},
      {"blockchain", &getbridgemembership},
  };
  for (const auto& c : commands)
    t.appendCommand(c.name, &c);
}

UniValue BuildWarnings(specie::node::NodeContext* unode, const ::node::Warnings* warnings, bool use_deprecated) {
  std::vector<std::string> all;
  if (warnings) {
    for (auto&& msg : warnings->GetMessages()) {
      all.push_back(std::move(msg.original));
    }
  }
  if (unode) {
    if (const auto c = unode->GetAnchorConflict()) {
      all.push_back("ANCHOR CONFLICT at Specie height " + std::to_string(c->height) +
                    ": a Bitcoin-confirmed anchor disagrees with this node's validated block - finality is "
                    "CONTESTED. The node is NOT auto-reorging; investigate (see the anchor-conflict runbook) and "
                    "clear with clearanchoralert once resolved.");
    }
    if (unode->IsFloorUnbacked()) {
      all.push_back("FINALITY FLOOR UNBACKED: the Bitcoin anchor justifying finality_floor=" +
                    std::to_string(unode->FinalityFloor()) +
                    " is no longer confirmed on the tracked Bitcoin chain. The floor is NOT lowered; investigate "
                    "(see getfinalityinfo).");
    }
    if (const auto rb = unode->GetFloorRefusedBranch()) {
      all.push_back("FLOOR STRANDED: a heavier valid Specie branch (tip " + rb->tip_hex + " at height " +
                    std::to_string(rb->tip_height) + ", forking at height " + std::to_string(rb->fork_height) +
                    ") is being refused by finality_floor=" + std::to_string(unode->FinalityFloor()) +
                    ". See getfinalityinfo and the anchor-conflict runbook.");
    }
    const auto ap = unode->GetAggproofStatus();
    if (ap.halted) {
      all.push_back("PROOF STARVATION: best header (height " + std::to_string(ap.best_header_height) +
                    ") exceeds aggregate proof coverage on its branch (blocking_coverage_height=" +
                    std::to_string(ap.blocking_coverage_height) + ", agg_lag=" + std::to_string(ap.agg_lag) +
                    ", blocked_seconds=" + std::to_string(ap.blocked_seconds) +
                    ", failed_rounds=" + std::to_string(ap.failed_rounds) +
                    "). Chain connection is halted until a valid aggregate proof arrives (see getaggproofinfo).");
    }
  }
  if (use_deprecated) {
    return all.empty() ? UniValue("") : UniValue(all.back());
  }
  UniValue w(UniValue::VARR);
  for (auto& msg : all) {
    w.push_back(std::move(msg));
  }
  return w;
}

namespace {

CRPCTable& VendoredNetTable() {
  static CRPCTable vendored_net;
  return vendored_net;
}

RPCMethod getnetworkinfo_unified() {
  return RPCMethod{
      "getnetworkinfo",
      "Returns an object containing various state info regarding P2P networking.\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::NUM, "version", "the server version"},
              {RPCResult::Type::STR, "subversion", "the server subversion string"},
              {RPCResult::Type::NUM, "protocolversion", "the protocol version"},
              {RPCResult::Type::STR_HEX, "localservices", "the services we offer to the network"},
              {RPCResult::Type::ARR,
               "localservicesnames",
               "the services we offer to the network, in human-readable form",
               {
                   {RPCResult::Type::STR, "SERVICE_NAME", "the service name"},
               }},
              {RPCResult::Type::BOOL, "localrelay", "true if transaction relay is requested from peers"},
              {RPCResult::Type::NUM, "timeoffset", "the time offset"},
              {RPCResult::Type::NUM,
               "tx_send_rate",
               "configured target for maximum number of transactions per second to send to inbound peers"},
              {RPCResult::Type::OBJ_DYN,
               "inv_buckets",
               "",
               {
                   {RPCResult::Type::OBJ,
                    "inbound/outbound",
                    "connection direction",
                    {
                        {RPCResult::Type::NUM, "backlog", "number of queued txs to announce"},
                        {RPCResult::Type::NUM, "count_tok", "tokens available to be consumed per-transaction"},
                        {RPCResult::Type::NUM, "size_tok", "tokens available to be consumed per-byte"},
                    }},
               }},
              {RPCResult::Type::NUM, "connections", "the total number of connections"},
              {RPCResult::Type::NUM, "connections_in", "the number of inbound connections"},
              {RPCResult::Type::NUM, "connections_out", "the number of outbound connections"},
              {RPCResult::Type::BOOL, "networkactive", "whether p2p networking is enabled"},
              {RPCResult::Type::ARR,
               "networks",
               "information per network",
               {
                   {RPCResult::Type::OBJ,
                    "",
                    "",
                    {
                        {RPCResult::Type::STR, "name", "network (" + ::util::Join(GetNetworkNames(), ", ") + ")"},
                        {RPCResult::Type::BOOL, "limited", "is the network limited using -onlynet?"},
                        {RPCResult::Type::BOOL, "reachable", "is the network reachable?"},
                        {RPCResult::Type::STR,
                         "proxy",
                         "(\"host:port\") the proxy that is used for this network, or empty if none"},
                        {RPCResult::Type::BOOL,
                         "proxy_randomize_credentials",
                         "Whether randomized credentials are used"},
                    }},
               }},
              {RPCResult::Type::STR_HEX,
               "asmap_version",
               /*optional=*/true,
               "the SHA256 hash of the asmap data used for IP bucketing (only displayed if the -asmap config option is "
               "set)"},
              {RPCResult::Type::STR_AMOUNT,
               "relayfee",
               "minimum relay fee rate for transactions in " + CURRENCY_UNIT + "/kvB"},
              {RPCResult::Type::STR_AMOUNT,
               "incrementalfee",
               "minimum fee rate increment for mempool limiting or replacement in " + CURRENCY_UNIT + "/kvB"},
              {RPCResult::Type::ARR,
               "localaddresses",
               "list of local addresses",
               {
                   {RPCResult::Type::OBJ,
                    "",
                    "",
                    {
                        {RPCResult::Type::STR, "address", "network address"},
                        {RPCResult::Type::NUM, "port", "network port"},
                        {RPCResult::Type::NUM, "score", "relative score"},
                    }},
               }},
              (IsDeprecatedRPCEnabled("warnings")
                   ? RPCResult{RPCResult::Type::STR, "warnings", "any network and blockchain warnings (DEPRECATED)"}
                   : RPCResult{RPCResult::Type::ARR,
                               "warnings",
                               "any network and blockchain warnings (run with `-deprecatedrpc=warnings` to return the "
                               "latest warning as a single string)",
                               {
                                   {RPCResult::Type::STR, "", "warning"},
                               }}),
          }},
      RPCExamples{HelpExampleCli("getnetworkinfo", "") + HelpExampleRpc("getnetworkinfo", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        UniValue result = VendoredNetTable().execute(req);
        if (result.isObject()) {
          result.pushKV("warnings",
                        BuildWarnings(FindNodeContext(req.context),
                                      FindWarnings(req.context),
                                      IsDeprecatedRPCEnabled("warnings")));
        }
        return result;
      }};
}

}

void RegisterNetRpc(CRPCTable& t) {
  static const bool vendored_inited = [] {
    RegisterNetRPCCommands(VendoredNetTable());
    return true;
  }();
  (void)vendored_inited;

  // Registered before RegisterNetRPCCommands so getnetworkinfo runs through this wrapper without
  // modifying the provenance-pinned vendored/net.cpp, while keeping metadata_fn populated for
  // help and getopenrpcinfo.
  static const CRPCCommand getnetworkinfo_cmd{"network", &getnetworkinfo_unified};
  t.appendCommand(getnetworkinfo_cmd.name, &getnetworkinfo_cmd);
  RegisterNetRPCCommands(t);
}

}
