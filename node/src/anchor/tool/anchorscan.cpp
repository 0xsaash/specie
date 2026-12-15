// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// specie-anchorscan: finds Specie anchor publications on Bitcoin, or decodes scripts offline.
//
// Scan:   specie-anchorscan <host> <port> <user:pass> <from_height> <to_height> [--all]
//   Connects to a Bitcoin RPC node, scans the height range and prints every Specie (SPCA) anchor.
//   --all also dumps foreign OP_RETURN outputs (OTS, RSKBLOCK, Runes, ...).
// Decode: specie-anchorscan decode <scriptpubkey_hex> [<hex> ...]
//   Classifies each script offline: SPCA anchor, foreign OP_RETURN (with its ASCII tag), or other.
//   Useful for testing the anchor parser against real Bitcoin scripts.
// The credential argument also accepts @<path> to read it from a file, keeping it out of argv.

#include "anchor/anchor.h"
#include "anchor/anchor_watcher.h"
#include "anchor/bitcoin_rpc.h"
#include "anchor/credential.h"

#include <script/script.h>
#include <util/strencodings.h>

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <string>
#include <vector>

using namespace specie::anchor;

namespace {
bool ReportScript(const CScript& s, const std::string& prefix, bool dump_foreign) {
  if (const auto a = DecodeAnchorFromScript(s)) {
    std::printf("%sSPCA anchor: specie_height=%llu id=%s\n",
                prefix.c_str(),
                (unsigned long long)a->height,
                HexStr(a->id).c_str());
    return true;
  }
  if (!dump_foreign)
    return false;
  CScript::const_iterator pc = s.begin();
  opcodetype op;
  if (s.GetOp(pc, op) && op == OP_RETURN) {
    std::vector<uint8_t> data;
    if (s.GetOp(pc, op, data) && op <= OP_PUSHDATA4 && !data.empty()) {
      std::string tag;
      for (size_t i = 0; i < data.size() && i < 12; ++i) {
        char c = (char)data[i];
        tag += (c >= 32 && c < 127) ? c : '.';
      }
      std::printf("%sOP_RETURN (foreign): %zu bytes tag=\"%s\" hex=%s\n",
                  prefix.c_str(),
                  data.size(),
                  tag.c_str(),
                  HexStr(data).c_str());
    }
  }
  return false;
}
}

int main(int argc, char** argv) {
  if (argc >= 3 && std::string(argv[1]) == "decode") {
    for (int i = 2; i < argc; ++i) {
      const auto bytes = ParseHex(argv[i]);
      const CScript s(bytes.begin(), bytes.end());
      ReportScript(s, "[" + std::to_string(i - 1) + "] ", true);
    }
    return 0;
  }

  if (argc < 6) {
    std::fprintf(stderr,
                 "usage: %s <host> <port> <user:pass> <from_height> <to_height> [--all]\n"
                 "   or: %s decode <scriptpubkey_hex> [<hex> ...]\n",
                 argv[0],
                 argv[0]);
    return 2;
  }
  const bool all = (argc >= 7 && std::string(argv[6]) == "--all");
  specie::anchor::BitcoinRpcConfig cfg;
  cfg.host = argv[1];
  cfg.port = static_cast<uint16_t>(std::atoi(argv[2]));
  try {
    cfg.credential = specie::anchor::ResolveCredential(argv[3]);
  } catch (const std::exception& e) {
    std::fprintf(stderr, "FATAL: %s\n", e.what());
    return 1;
  }
  const int64_t from = std::atoll(argv[4]);
  const int64_t to = std::atoll(argv[5]);

  specie::anchor::BitcoinRpc rpc(cfg);
  try {
    const int64_t tip = rpc.GetBlockCount();
    std::fprintf(stderr,
                 "connected: Bitcoin tip=%lld; scanning [%lld..%lld]%s\n",
                 (long long)tip,
                 (long long)from,
                 (long long)to,
                 all ? " (--all: also dumping foreign OP_RETURNs)" : "");
    int anchors = 0;
    for (int64_t h = from; h <= to; ++h) {
      const std::string hash = rpc.GetBlockHash(h);
      const UniValue block = rpc.GetBlock(hash, 2);
      for (const auto& oa : ExtractAnchorsFromBlock(block)) {
        std::printf("ANCHOR btc_height=%lld confs=%lld  specie_height=%llu id=%s\n",
                    (long long)oa.btc_height,
                    (long long)oa.confirmations,
                    (unsigned long long)oa.anchor.height,
                    HexStr(oa.anchor.id).c_str());
        ++anchors;
      }
      if (all && block.exists("tx") && block["tx"].isArray()) {
        const UniValue& txs = block["tx"];
        for (size_t i = 0; i < txs.size(); ++i) {
          const UniValue& vout = txs[i]["vout"];
          if (!vout.isArray())
            continue;
          for (size_t j = 0; j < vout.size(); ++j) {
            const UniValue& spk = vout[j]["scriptPubKey"];
            if (!spk.isObject() || !spk.exists("hex"))
              continue;
            const auto b = ParseHex(spk["hex"].get_str());
            const CScript s(b.begin(), b.end());
            ReportScript(s, "  btc#" + std::to_string(h) + " ", true);
          }
        }
      }
    }
    std::fprintf(stderr, "done: %d Specie anchor(s) in [%lld..%lld]\n", anchors, (long long)from, (long long)to);
    return 0;
  } catch (const std::exception& e) {
    std::fprintf(stderr, "ERROR: %s\n", e.what());
    return 1;
  }
}
