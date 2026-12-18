// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bitcoin Core JSON-RPC client used by the anchoring sidecar.
//
// Call performs an authenticated JSON-RPC 1.0 request over HTTP and returns the result, throwing on
// transport, HTTP or RPC errors. Thin wrappers fetch block counts, hashes and blocks, and
// PublishAnchor builds, funds, signs and broadcasts a transaction carrying the anchor OP_RETURN.

#include "anchor/bitcoin_rpc.h"

#include "anchor/anchor.h"

#include <util/http_client.h>
#include <util/strencodings.h>

#include <chrono>
#include <stdexcept>
#include <utility>

namespace specie::anchor {

UniValue BitcoinRpc::Call(const std::string& method, const UniValue& params) {
  UniValue req(UniValue::VOBJ);
  req.pushKV("jsonrpc", "1.0");
  req.pushKV("id", "specie-anchor");
  req.pushKV("method", method);
  req.pushKV("params", params.isNull() ? UniValue(UniValue::VARR) : params);
  const std::string body = req.write() + "\n";

  const std::pair<std::string, std::string> headers[]{
      {"Content-Type", "application/json"},
      {"Authorization", "Basic " + EncodeBase64(m_cfg.credential)},
  };

  specie::http::HTTPResponse resp;
  {
    auto client = specie::http::HTTPClient::Connect(m_cfg.host, m_cfg.port, std::chrono::seconds(m_cfg.timeout_secs));
    resp = client.Post(m_cfg.endpoint, headers, body);
  }
  if (resp.status != 200) {
    throw std::runtime_error("Bitcoin RPC HTTP " + std::to_string(resp.status) +
                             (resp.body.empty() ? "" : (": " + resp.body)));
  }

  UniValue reply;
  if (!reply.read(resp.body) || !reply.isObject()) {
    throw std::runtime_error("Bitcoin RPC: malformed JSON response");
  }
  const UniValue& err = reply["error"];
  if (!err.isNull()) {
    throw std::runtime_error("Bitcoin RPC error: " + err.write());
  }
  return reply["result"];
}

int64_t BitcoinRpc::GetBlockCount() {
  return Call("getblockcount").getInt<int64_t>();
}

std::string BitcoinRpc::GetBlockHash(int64_t height) {
  UniValue p(UniValue::VARR);
  p.push_back(height);
  return Call("getblockhash", p).get_str();
}

UniValue BitcoinRpc::GetBlock(const std::string& block_hash, int verbosity) {
  UniValue p(UniValue::VARR);
  p.push_back(block_hash);
  p.push_back(verbosity);
  return Call("getblock", p);
}

std::string BitcoinRpc::PublishAnchor(uint64_t specie_height, const AnchorId& id, const AnchorMagic& magic) {
  const std::string data_hex = HexStr(specie::anchor::EncodeAnchorPayload(specie_height, id, magic));

  UniValue outs(UniValue::VARR), o(UniValue::VOBJ);
  o.pushKV("data", data_hex);
  outs.push_back(o);
  UniValue crt(UniValue::VARR);
  crt.push_back(UniValue(UniValue::VARR));
  crt.push_back(outs);
  const std::string raw = Call("createrawtransaction", crt).get_str();

  UniValue fp(UniValue::VARR);
  fp.push_back(raw);
  const std::string funded = Call("fundrawtransaction", fp)["hex"].get_str();

  UniValue sp(UniValue::VARR);
  sp.push_back(funded);
  const UniValue signed_ = Call("signrawtransactionwithwallet", sp);
  if (!signed_["complete"].isTrue()) {
    throw std::runtime_error("anchor tx signing incomplete: " + signed_.write());
  }

  UniValue bp(UniValue::VARR);
  bp.push_back(signed_["hex"].get_str());
  return Call("sendrawtransaction", bp).get_str();
}

}
