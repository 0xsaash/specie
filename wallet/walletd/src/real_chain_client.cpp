// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Live ChainClient implementation: cookie-authenticated JSON-RPC over HTTP to the node.
//
// Reads the node's datadir cookie for HTTP Basic auth and posts JSON-RPC through libevent evhttp.
// Every node response is untrusted: fields are range-checked and block identity is verified, and any
// malformed answer throws so callers fail closed. Each call is bounded by a total deadline and can be
// aborted cooperatively so a hung node cannot wedge the daemon.

#include "real_chain_client.hpp"

#include <event2/buffer.h>
#include <event2/event.h>
#include <event2/http.h>

#include <univalue.h>
#include <chainstate/block.hpp>
#include <consensus/xmss_w24.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/bridge_release_gate.hpp>
#include <ledger/payload_root.hpp>
#include <streams.h>
#include <util/strencodings.h>

#include "specie/wallet/abi.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/leaf_cursor.h"
#include "specie/wallet/specie_wallet.h"
#include "wallet_log.hpp"

#include <atomic>
#include <limits>
#include <optional>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <stdexcept>
#include <set>

namespace specie::walletd {

using specie::wallet::CoinStatus;
using specie::wallet::Hash;
using specie::wallet::WBlock;
using specie::wallet::WInput;
using specie::wallet::WOutput;
using specie::wallet::WTx;

namespace {

std::string base64(const std::string& in) {
  static const char* T = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  std::string out;
  int val = 0, bits = -6;
  for (unsigned char c : in) {
    val = (val << 8) + c;
    bits += 8;
    while (bits >= 0) {
      out.push_back(T[(val >> bits) & 0x3f]);
      bits -= 6;
    }
  }
  if (bits > -6)
    out.push_back(T[((val << 8) >> (bits + 8)) & 0x3f]);
  while (out.size() % 4)
    out.push_back('=');
  return out;
}

std::string read_file(const std::string& p) {
  std::ifstream f(p, std::ios::binary);
  return std::string((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}

std::string hex(const uint8_t* p, size_t n) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (size_t i = 0; i < n; i++) {
    s += d[p[i] >> 4];
    s += d[p[i] & 15];
  }
  return s;
}

int nib(char c) {
  if (c >= '0' && c <= '9')
    return c - '0';
  if (c >= 'a' && c <= 'f')
    return c - 'a' + 10;
  if (c >= 'A' && c <= 'F')
    return c - 'A' + 10;
  return -1;
}

bool from_hex_word(const std::string& h, Hash& out) {
  if (h.size() != 96)
    return false;
  for (int i = 0; i < 48; i++) {
    int hi = nib(h[i * 2]), lo = nib(h[i * 2 + 1]);
    if (hi < 0 || lo < 0)
      return false;
    out[i] = uint8_t((hi << 4) | lo);
  }
  return true;
}

bool from_hex_blockhash(const std::string& h, Hash& out) {
  if (h.size() != 64)
    return false;
  out = Hash{};
  for (int i = 0; i < 32; i++) {
    int hi = nib(h[i * 2]), lo = nib(h[i * 2 + 1]);
    if (hi < 0 || lo < 0)
      return false;
    out[i] = uint8_t((hi << 4) | lo);
  }
  return true;
}

bool is_hex(const std::string& s) {
  if (s.empty())
    return false;
  for (char c : s)
    if (nib(c) < 0)
      return false;
  return true;
}

uint64_t parse_amount(const UniValue& v) {
  const int64_t a = v.getInt<int64_t>();
  if (a < 0 || a > specie::wallet::A_MAX)
    throw std::runtime_error("RealChainClient: node amount out of range");
  return static_cast<uint64_t>(a);
}

uint32_t parse_leaf_index(const UniValue& v) {
  const int64_t li = v.getInt<int64_t>();
  if (li < 0 || static_cast<uint64_t>(li) >= specie::wallet::LEAF_CAPACITY)
    throw std::runtime_error("RealChainClient: node leaf_index out of range");
  return static_cast<uint32_t>(li);
}

void need_word(const UniValue& v, Hash& out, const char* what) {
  if (!v.isStr() || !from_hex_word(v.get_str(), out))
    throw std::runtime_error(std::string("RealChainClient: bad ") + what);
}
void need_blockhash(const UniValue& v, Hash& out, const char* what) {
  if (!v.isStr() || !from_hex_blockhash(v.get_str(), out))
    throw std::runtime_error(std::string("RealChainClient: bad ") + what);
}

}

bool parse_tx_obj(const UniValue& t, WTx& wt) {
  if (!t.isObject() || !t.exists("txid"))
    return false;
  need_word(t["txid"], wt.txid, "txid");
  const UniValue& vin = t["vin"];
  if (!vin.isArray() || !t["vout"].isArray())
    throw std::runtime_error("getrawtransaction: invalid input or output array");
  wt.coinbase = (vin.size() == 0);
  for (size_t k = 0; k < vin.size(); ++k) {
    const UniValue& in = vin[k];
    Hash owner{}, salt{};
    need_word(in["owner"], owner, "input owner");
    need_word(in["salt"], salt, "input salt");
    const uint64_t amt = parse_amount(in["amount"]);
    Hash c{};
    if (specie_commit(amt, owner.data(), salt.data(), c.data()) != SPECIE_SIG_VALID)
      throw std::runtime_error("getrawtransaction: invalid input opening");
    WInput wi;
    wi.commitment = c;
    wi.owner = owner;
    if (in.exists("leaf_index"))
      wi.leaf_index = parse_leaf_index(in["leaf_index"]);
    wt.inputs.push_back(wi);
  }
  const UniValue& vout = t["vout"];
  for (size_t k = 0; k < vout.size(); ++k) {
    const UniValue& o = vout[k];
    WOutput out;
    out.amount = parse_amount(o["amount"]);
    need_word(o["owner"], out.owner, "output owner");
    need_word(o["salt"], out.salt, "output salt");
    wt.outputs.push_back(out);
  }
  return true;
}

namespace {

std::atomic<bool> g_node_io_abort{false};
std::atomic<bool> g_node_io_shutdown{false};
std::atomic<int> g_call_timeout_s{15};
inline bool node_io_stop_requested() {
  return g_node_io_abort.load() || g_node_io_shutdown.load();
}

struct Resp {
  int code = 0;
  std::string body;
  bool timed_out = false;
  bool aborted = false;
};
struct LoopCtl {
  event_base* base;
  Resp* r;
};
void on_resp(evhttp_request* req, void* arg) {
  auto* c = static_cast<LoopCtl*>(arg);
  Resp* r = c->r;
  if (req) {
    r->code = evhttp_request_get_response_code(req);
    evbuffer* buf = evhttp_request_get_input_buffer(req);
    const size_t n = evbuffer_get_length(buf);
    r->body.resize(n);
    if (n)
      evbuffer_remove(buf, r->body.data(), n);
  } else {
    r->code = -1;
  }
  event_base_loopbreak(c->base);
}
void on_deadline(evutil_socket_t, short, void* arg) {
  auto* c = static_cast<LoopCtl*>(arg);
  c->r->timed_out = true;
  event_base_loopbreak(c->base);
}
void on_abort_poll(evutil_socket_t, short, void* arg) {
  auto* c = static_cast<LoopCtl*>(arg);
  if (!node_io_stop_requested())
    return;
  c->r->aborted = true;
  event_base_loopbreak(c->base);
}

Resp http_post(const std::string& host, int port, const std::string& auth_b64, const std::string& body, int timeout_s) {
  Resp r;
  event_base* base = event_base_new();
  LoopCtl ctl{base, &r};
  evhttp_connection* conn = evhttp_connection_base_new(base, nullptr, host.c_str(), static_cast<uint16_t>(port));
  evhttp_connection_set_timeout(conn, timeout_s);
  evhttp_connection_set_max_body_size(conn, NODE_RESPONSE_MAX_BYTES);
  event* deadline = evtimer_new(base, on_deadline, &ctl);
  {
    timeval tv{};
    tv.tv_sec = timeout_s;
    evtimer_add(deadline, &tv);
  }
  event* abort_poll = event_new(base, -1, EV_PERSIST, on_abort_poll, &ctl);
  {
    timeval tv{};
    tv.tv_usec = 200000;
    event_add(abort_poll, &tv);
  }
  evhttp_request* req = evhttp_request_new(on_resp, &ctl);
  auto* oh = evhttp_request_get_output_headers(req);
  evhttp_add_header(oh, "Host", host.c_str());
  evhttp_add_header(oh, "Authorization", ("Basic " + auth_b64).c_str());
  evhttp_add_header(oh, "Content-Type", "application/json");
  evhttp_add_header(oh, "Connection", "close");
  evbuffer* ob = evhttp_request_get_output_buffer(req);
  evbuffer_add(ob, body.data(), body.size());
  evhttp_make_request(conn, req, EVHTTP_REQ_POST, "/");
  event_base_dispatch(base);
  event_free(deadline);
  event_free(abort_poll);
  evhttp_connection_free(conn);
  event_base_free(base);
  return r;
}

}

std::optional<uint64_t> block_count_from_height(int64_t height) {
  if (height < 0 || height == std::numeric_limits<int64_t>::max())
    return std::nullopt;
  return uint64_t(height) + 1;
}

void request_node_io_abort() {
  g_node_io_abort = true;
}
void clear_node_io_abort() {
  g_node_io_abort = false;
}
bool node_io_abort_requested() {
  return node_io_stop_requested();
}
void request_node_io_shutdown() {
  g_node_io_shutdown = true;
}
void set_node_call_timeout_s(int seconds) {
  g_call_timeout_s = seconds < 1 ? 1 : seconds;
}

RealChainClient::RealChainClient(std::string host, int port, std::string cookie_path, int min_peers)
    : host_(std::move(host)), port_(port), cookie_path_(std::move(cookie_path)), min_peers_(min_peers) {}

static UniValue rpc_call(const std::string& host,
                         int port,
                         const std::string& cookie_path,
                         const std::string& method,
                         const std::string& params_json,
                         int timeout_s = -1) {
  if (timeout_s < 0)
    timeout_s = g_call_timeout_s.load();
  const auto t0 = std::chrono::steady_clock::now();
  auto ms = [&] {
    return std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
  };
  auto fail = [&](const std::string& why) {
    wlog(LogLevel::Debug, "node", "-> " + method + " FAIL (" + std::to_string(ms()) + "ms): " + why);
    return std::runtime_error("RealChainClient: " + why);
  };
  if (node_io_stop_requested())
    throw fail("node I/O aborted (walletlock or shutdown requested) before " + method);
  const std::string cookie = read_file(cookie_path);
  if (cookie.empty())
    throw fail("cookie not found at " + cookie_path);
  const std::string body = R"({"jsonrpc":"2.0","id":1,"method":")" + method + R"(","params":)" + params_json + "}";
  const Resp r = http_post(host, port, base64(cookie), body, timeout_s);
  if (r.aborted)
    throw fail("node I/O aborted (walletlock or shutdown requested) during " + method);
  if (r.timed_out)
    throw fail("no complete response within the " + std::to_string(timeout_s) + "s TOTAL deadline for " + method +
               " (node hung or slow-dripping)");
  if (r.code == 401)
    throw fail("401 (bad cookie) for " + method);
  if (r.code != 200)
    throw fail("HTTP " + std::to_string(r.code) + " for " + method);
  UniValue resp;
  if (!resp.read(r.body))
    throw fail("malformed JSON response for " + method);
  const UniValue& err = resp["error"];
  if (!err.isNull()) {
    std::string emsg = err.isObject() && err.exists("message") ? err["message"].get_str() : err.write();
    throw fail("RPC error in " + method + ": " + emsg);
  }
  wlog(LogLevel::Debug, "node", "-> " + method + " ok (" + std::to_string(ms()) + "ms)");
  return resp["result"];
}

uint64_t RealChainClient::get_block_count() {
  const int64_t height = rpc_call(host_, port_, cookie_path_, "getblockcount", "[]").getInt<int64_t>();
  const auto count = block_count_from_height(height);
  if (!count)
    throw std::runtime_error("RealChainClient: node reported an invalid block height (" + std::to_string(height) + ")");
  return *count;
}

Hash RealChainClient::get_best_block_hash() {
  const UniValue r = rpc_call(host_, port_, cookie_path_, "getbestblockhash", "[]");
  Hash h{};
  if (!from_hex_blockhash(r.get_str(), h))
    throw std::runtime_error("RealChainClient: bad best block hash");
  return h;
}

uint64_t base_fee_from_header(const UniValue& hdr) {
  const auto fee = hdr["basefee"].getInt<uint64_t>();
  if (fee > specie::consensus::BASE_FEE_MAX)
    throw std::runtime_error("getblockheader: basefee exceeds the consensus maximum");
  return fee;
}

uint64_t RealChainClient::get_base_fee() {
  const UniValue best = rpc_call(host_, port_, cookie_path_, "getbestblockhash", "[]");
  Hash tip{};
  need_blockhash(best, tip, "best block hash");
  const UniValue header = rpc_call(host_, port_, cookie_path_, "getblockheader", "[\"" + best.get_str() + "\"]");
  Hash served{};
  need_blockhash(header["hash"], served, "header hash");
  if (served != tip)
    throw std::runtime_error("getblockheader: base fee header does not match the requested tip");
  return base_fee_from_header(header);
}

specie::wallet::NodeStatus node_status_from_info(const UniValue& info, const UniValue& conns) {
  specie::wallet::NodeStatus st;
  try {
    if (!info.isObject())
      return st;
    st.ibd = info["initialblockdownload"].get_bool();
    st.blocks = info["blocks"].getInt<int64_t>();
    st.headers = info["headers"].getInt<int64_t>();
    st.connections = conns.getInt<int64_t>();
    st.chain = info["chain"].get_str();
    st.known = true;
  } catch (...) {
    st = {};
  }
  return st;
}

bool node_network_synced_from_info(const UniValue& info, const UniValue& conns, int min_peers) {
  try {
    if (!info.isObject() || !info.exists("initialblockdownload") || !info.exists("blocks") || !info.exists("headers"))
      return false;
    const bool ibd = info["initialblockdownload"].get_bool();
    const int64_t blocks = info["blocks"].getInt<int64_t>();
    const int64_t headers = info["headers"].getInt<int64_t>();
    const int64_t nconn = conns.getInt<int64_t>();
    return specie::wallet::node_sync_ok(ibd, blocks, headers, nconn, min_peers);
  } catch (...) {
    return false;
  }
}

specie::wallet::Hash RealChainClient::get_block_hash(uint64_t height) {
  const UniValue hr = rpc_call(host_, port_, cookie_path_, "getblockhash", "[" + std::to_string(height) + "]");
  specie::wallet::Hash h{};
  if (!hr.isStr() || !from_hex_blockhash(hr.get_str(), h))
    throw std::runtime_error("RealChainClient: non-hex block hash from getblockhash");
  return h;
}

specie::wallet::NodeStatus RealChainClient::node_status() {
  try {
    const UniValue info = rpc_call(host_, port_, cookie_path_, "getblockchaininfo", "[]");
    const UniValue conns = rpc_call(host_, port_, cookie_path_, "getconnectioncount", "[]");
    return node_status_from_info(info, conns);
  } catch (...) {
    return {};
  }
}

bool RealChainClient::node_network_synced() {
  try {
    const UniValue info = rpc_call(host_, port_, cookie_path_, "getblockchaininfo", "[]");
    const UniValue conns = rpc_call(host_, port_, cookie_path_, "getconnectioncount", "[]");
    return node_network_synced_from_info(info, conns, min_peers_);
  } catch (...) {
    return false;
  }
}

uint64_t RealChainClient::node_prune_height() {
  try {
    const UniValue info = rpc_call(host_, port_, cookie_path_, "getblockchaininfo", "[]");
    if (!info.isObject())
      return UINT64_MAX;
    if (!info.exists("pruneheight"))
      return 0;
    const int64_t ph = info["pruneheight"].getInt<int64_t>();
    return ph < 0 ? 0 : uint64_t(ph);
  } catch (...) {
    return UINT64_MAX;
  }
}

void verify_block_identity(const UniValue& b, const std::string& requested_hash_hex, uint64_t requested_height) {
  if (!b.isObject())
    throw std::runtime_error("RealChainClient: getblock did not return an object");
  Hash want{}, got{};
  if (!from_hex_blockhash(requested_hash_hex, want))
    throw std::runtime_error("RealChainClient: bad requested block hash");
  need_blockhash(b["hash"], got, "getblock hash");
  if (got != want)
    throw std::runtime_error("RealChainClient: node served a block whose hash != the one requested");
  const int64_t bheight = b["height"].getInt<int64_t>();
  if (bheight < 0 || static_cast<uint64_t>(bheight) != requested_height)
    throw std::runtime_error("RealChainClient: node served height " + std::to_string(bheight) + " != requested " +
                             std::to_string(requested_height));
}

WBlock RealChainClient::get_block(uint64_t height) {
  if (height == 0) {
    WBlock g;
    g.height = 0;
    g.hash = get_block_hash(0);
    return g;
  }

  const UniValue hr = rpc_call(host_, port_, cookie_path_, "getblockhash", "[" + std::to_string(height) + "]");
  if (!hr.isStr() || !is_hex(hr.get_str()))
    throw std::runtime_error("RealChainClient: non-hex block hash from getblockhash");
  const std::string hash_hex = hr.get_str();
  const UniValue b = rpc_call(host_, port_, cookie_path_, "getblock", "[\"" + hash_hex + "\",1]");

  verify_block_identity(b, hash_hex, height);

  WBlock blk;
  blk.height = height;
  from_hex_blockhash(hash_hex, blk.hash);
  if (b.exists("time"))
    blk.time = b["time"].getInt<int64_t>();
  if (b.exists("mediantime"))
    blk.mediantime = b["mediantime"].getInt<int64_t>();

  // The verbose RPC omits placement, which is essential when openings are identical.
  const UniValue raw = rpc_call(host_, port_, cookie_path_, "getblock", "[\"" + hash_hex + "\",0]");
  const auto bytes = TryParseHex<uint8_t>(raw.get_str());
  if (!bytes || bytes->size() <= CBlockHeader::HEADER_SIZE)
    throw std::runtime_error("getblock: invalid raw block");
  SpanReader reader{*bytes};
  CBlockHeader header;
  reader >> header;
  const auto body_size = ReadCompactSize(reader, false);
  if (header.GetHash().GetHex() != hash_hex || body_size != reader.size())
    throw std::runtime_error("getblock: raw block identity or length mismatch");
  from_hex_blockhash(header.hashPrevBlock.GetHex(), blk.prev_hash);
  specie::tx::BlockBody body;
  if (reader.empty() && !header.payloadRoot.IsNull())
    throw std::runtime_error("getblock: missing committed body");
  if (!reader.empty()) {
    if (!specie::tx::DeserializeBlockBody(std::span(*bytes).last(reader.size()), body))
      throw std::runtime_error("getblock: invalid block body");
    const auto root = specie::ledger::ComputePayloadRoot(body);
    if (!std::equal(root.begin(), root.end(), header.payloadRoot.begin()))
      throw std::runtime_error("getblock: payload root mismatch");
  }
  const UniValue& ids = b["tx"];
  if (!ids.isArray() || ids.size() != body.txs.size())
    throw std::runtime_error("getblock: transaction count mismatch");
  blk.matured_slots = body.matured_slots;
  for (size_t i = 0; i < body.txs.size(); ++i) {
    WTx tx;
    need_word(ids[i], tx.txid, "txid");
    for (const auto& in : body.txs[i].inputs) {
      WInput input;
      input.owner = in.owner;
      input.slot = in.index;
      if (specie_commit(in.amount, in.owner.data(), in.salt.data(), input.commitment.data()) != SPECIE_SIG_VALID)
        throw std::runtime_error("getblock: invalid input opening");
      specie_xmss::WireSignature sig;
      if (specie_xmss::deserialize(in.sig, sig))
        input.leaf_index = sig.leaf_index;
      tx.inputs.push_back(input);
    }
    for (const auto& o : body.txs[i].outputs)
      tx.outputs.push_back({o.amount, o.owner, o.salt, o.index});
    blk.txs.push_back(std::move(tx));
  }
  if (!body.coinbase.empty()) {
    WTx cb;
    cb.coinbase = true;
    cb.txid = blk.hash;
    for (uint32_t j = 0; j < body.coinbase.size(); ++j) {
      const auto& o = body.coinbase[j];
      cb.outputs.push_back({o.amount, o.owner, specie::tx::CoinbaseSalt(height, j), std::nullopt});
    }
    blk.txs.push_back(std::move(cb));
  }

  // The committed body supplies the recipient and placement slot together.
  if (height > uint64_t(specie::consensus::AGG_LAG)) {
    for (const auto& r : body.releases) {
      specie::consensus::ReleaseEffect effect;
      if (specie::consensus::CheckRelease(r, height, effect) != specie::consensus::ReleaseGateError::Ok)
        throw std::runtime_error("getblock: invalid bridge release");
      blk.releases.push_back({effect.net,
                              r.dest,
                              specie::consensus::ReleaseSalt(r.nf),
                              r.nf,
                              r.chain_id,
                              effect.gross,
                              effect.fee,
                              r.index});
    }
  }
  return blk;
}

std::vector<WTx> read_mempool(const UniValue& ids, const std::function<UniValue(const std::string&)>& lookup) {
  if (!ids.isArray())
    throw std::runtime_error("getrawmempool: expected an array of transaction IDs");
  std::vector<WTx> out;
  std::set<Hash> seen;
  for (const auto& id : ids.getValues()) {
    Hash expected{};
    need_word(id, expected, "mempool txid");
    if (!seen.insert(expected).second)
      throw std::runtime_error("getrawmempool: duplicate txid");
    WTx tx;
    if (!parse_tx_obj(lookup(id.get_str()), tx) || tx.txid != expected || tx.inputs.empty())
      throw std::runtime_error("getrawtransaction: missing or mismatched mempool transaction");
    out.push_back(std::move(tx));
  }
  return out;
}

std::vector<WTx> RealChainClient::get_mempool() {
  const UniValue ids = rpc_call(host_, port_, cookie_path_, "getrawmempool", "[]");
  return read_mempool(ids, [&](const std::string& id) {
    return rpc_call(host_, port_, cookie_path_, "getrawtransaction", "[\"" + id + "\",true]");
  });
}

bool broadcast_disables_fee_check(const std::vector<uint8_t>& raw_tx) {
  return !raw_tx.empty() && raw_tx[0] == WALLET_TX_VERSION_BRIDGE_LOCK;
}

Hash RealChainClient::broadcast(const std::vector<uint8_t>& raw_tx) {
  const bool disable_check = broadcast_disables_fee_check(raw_tx);
  const std::string params = "[\"" + hex(raw_tx.data(), raw_tx.size()) + "\"" + (disable_check ? ", 0]" : "]");
  const UniValue r = rpc_call(host_, port_, cookie_path_, "sendrawtransaction", params);
  Hash txid{};
  if (!from_hex_word(r.get_str(), txid))
    throw std::runtime_error("RealChainClient: bad txid");
  return txid;
}

CoinStatus RealChainClient::get_coin(const specie::wallet::Hash& commitment) {
  const std::string params = R"([")" + hex(commitment.data(), commitment.size()) + R"("])";
  const UniValue r = rpc_call(host_, port_, cookie_path_, "getcoin", params);
  CoinStatus st;
  st.live = r["live"].get_bool();
  return st;
}

specie::wallet::MineResult RealChainClient::mine_to_owner(const std::string& owner_word_hex, int nblocks) {
  if (nblocks < 1)
    nblocks = 1;
  specie::wallet::MineResult res;

  {
    const std::string p = "[\"" + owner_word_hex + "\", []]";
    const UniValue r = rpc_call(host_, port_, cookie_path_, "generateblock", p, 45);
    res.height = static_cast<uint64_t>(r["height"].getInt<int64_t>());
    res.block_hashes.push_back(r["hash"].get_str());
  }

  if (nblocks > 1) {
    const int rest = nblocks - 1;
    const std::string p = "[\"" + owner_word_hex + "\"," + std::to_string(rest) + "]";
    const UniValue r = rpc_call(host_, port_, cookie_path_, "generatetoowner", p, 30 + rest);
    res.height = static_cast<uint64_t>(r["height"].getInt<int64_t>());
    const UniValue& blocks = r["blocks"];
    for (size_t i = 0; i < blocks.size(); ++i)
      res.block_hashes.push_back(blocks[i].get_str());
  }
  return res;
}

uint64_t RealChainClient::wait_for_new_block(int timeout_ms) {
  const UniValue r = rpc_call(host_, port_, cookie_path_, "waitfornewblock", "[" + std::to_string(timeout_ms) + "]");
  return static_cast<uint64_t>(r["height"].getInt<int64_t>());
}

}
