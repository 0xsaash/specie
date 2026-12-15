// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Known-answer test for the history receipt verifier, through the real ABI. It drives
// CheckHistoryReceipt with the production verifier (MakeFoldHistoryReceiptVerifier) against the
// receipt_* fields of conformance/mainnet/aggregate_kats/vectors.json plus aggregate.bin and vk.bin.
// Checks the block-1 and tip receipts (rc 0) and the negatives: height >= count (rc 7), empty
// path shape (rc 8) and wrong header (rc 9). A final case calls the export directly with a
// non-canonical path limb, bypassing the wrapper's canonical check, and expects rc 8.
// Exits 0 on pass, 1 on failure and 77 (skip) if the fixture is absent, so an unexercised fixture
// is never counted as a pass. Run from the repo root.

#include "consensus/fold/history_receipt_verifier.hpp"

#include <univalue.h>

#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using specie_core::W12;

namespace {

std::vector<uint8_t> FromHex(const std::string& h) {
  std::vector<uint8_t> b(h.size() / 2);
  for (size_t i = 0; i < b.size(); ++i)
    b[i] = static_cast<uint8_t>(std::stoul(h.substr(2 * i, 2), nullptr, 16));
  return b;
}
W12 WordFromLEHex(const std::string& s) {
  const std::vector<uint8_t> b = FromHex(s);
  W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = static_cast<uint32_t>(b[4 * i]) | (static_cast<uint32_t>(b[4 * i + 1]) << 8) |
           (static_cast<uint32_t>(b[4 * i + 2]) << 16) | (static_cast<uint32_t>(b[4 * i + 3]) << 24);
  return w;
}
std::vector<uint8_t> ReadFile(const std::string& path) {
  std::ifstream f(path, std::ios::binary);
  return std::vector<uint8_t>((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}
std::string Slurp(const std::string& path) {
  std::ifstream f(path);
  std::stringstream ss;
  ss << f.rdbuf();
  return ss.str();
}

}

int main() {
  using namespace specie::consensus::fold;
  // specie_verify_history_receipt return codes (prover/fold/specie-fold/src/abi.rs).
  constexpr int32_t kRcOk = 0;
  constexpr int32_t kRcProofRejected = 4;
  constexpr int32_t kRcUnbound = 5;
  constexpr int32_t kRcHeightGeCount = 7;
  constexpr int32_t kRcBadPathShape = 8;
  constexpr int32_t kRcNotMember = 9;
  const std::string base = "conformance/mainnet/aggregate_kats/";
  UniValue j;
  if (!j.read(Slurp(base + "vectors.json")) || !j.isObject()) {
    std::printf("fold_history_receipt_kat: FAIL — cannot read %svectors.json (run from repo root)\n", base.c_str());
    return 1;
  }
  if (!j.exists("receipt_b1_header_hex")) {
    std::printf("fold_history_receipt_kat: FAIL — the receipt_* fields are missing from vectors.json\n");
    return 1;
  }

  const auto vk = ReadFile(base + "vk.bin");
  const auto agg = ReadFile(base + "aggregate.bin");
  const auto tip_header = FromHex(j["header_hex"].get_str());
  const uint64_t height = std::stoull(j["height"].getValStr());
  const auto cum_work = FromHex(j["cum_work_be_hex"].get_str());
  const auto groot = FromHex(j["genesis_root_hex"].get_str());
  const auto gid = FromHex(j["genesis_id_hex"].get_str());

  auto verifier = MakeFoldHistoryReceiptVerifier();
  auto span = [](const std::vector<uint8_t>& v) { return std::span<const uint8_t>(v.data(), v.size()); };
  int failures = 0;
  auto expect = [&](const char* name, int32_t got, int32_t want) {
    if (got != want) {
      std::printf("  FAIL %s: rc %d, want %d\n", name, got, want);
      ++failures;
    } else
      std::printf("  ok   %s: rc %d\n", name, got);
  };

  {
    const struct {
      const char* key;
      int32_t want;
    } recorded[] = {{"receipt_rc_valid", kRcOk},
                    {"receipt_rc_height_ge_count", kRcHeightGeCount},
                    {"receipt_rc_empty_path", kRcBadPathShape},
                    {"receipt_rc_wrong_header", kRcNotMember}};
    for (const auto& r : recorded) {
      const bool same = j.exists(r.key) && std::stol(j[r.key].getValStr()) == r.want;
      std::printf("  %s fixture %s == %d\n", same ? "ok  " : "FAIL", r.key, r.want);
      if (!same)
        ++failures;
    }
  }
  const int32_t rc_valid = kRcOk;
  const auto b1_claim = FromHex(j["receipt_b1_header_hex"].get_str());
  const std::vector<W12> b1_path{WordFromLEHex(j["receipt_b1_path_hex"].get_str())};

  {
    uint8_t out[32]{};
    expect("block-1 valid",
           CheckHistoryReceipt(*verifier,
                               span(vk),
                               span(tip_header),
                               height,
                               span(cum_work),
                               span(groot),
                               span(gid),
                               span(agg),
                               1,
                               span(b1_claim),
                               b1_path,
                               out),
           rc_valid);
    if (tip_header.size() >= 36) {
      bool id_ok = true;
      for (int i = 0; i < 32; ++i)
        id_ok = id_ok && (out[i] == tip_header[4 + i]);
      if (id_ok)
        std::printf("  ok   block-1 out_id == child header prevhash (internal order)\n");
      else {
        std::printf("  FAIL block-1 out_id != child header prevhash\n");
        ++failures;
      }
    }
  }
  {
    uint8_t out[32]{};
    expect("tip valid (empty path)",
           CheckHistoryReceipt(*verifier,
                               span(vk),
                               span(tip_header),
                               height,
                               span(cum_work),
                               span(groot),
                               span(gid),
                               span(agg),
                               height,
                               span(tip_header),
                               {},
                               out),
           rc_valid);
  }
  {
    uint8_t out[32]{};
    expect("block-1 empty path (shape)",
           CheckHistoryReceipt(*verifier,
                               span(vk),
                               span(tip_header),
                               height,
                               span(cum_work),
                               span(groot),
                               span(gid),
                               span(agg),
                               1,
                               span(b1_claim),
                               {},
                               out),
           kRcBadPathShape);
  }
  {
    uint8_t out[32]{};
    expect("height >= count",
           CheckHistoryReceipt(*verifier,
                               span(vk),
                               span(tip_header),
                               height,
                               span(cum_work),
                               span(groot),
                               span(gid),
                               span(agg),
                               height + 1,
                               span(b1_claim),
                               {},
                               out),
           kRcHeightGeCount);
  }
  {
    uint8_t out[32]{};
    expect("wrong header",
           CheckHistoryReceipt(*verifier,
                               span(vk),
                               span(tip_header),
                               height,
                               span(cum_work),
                               span(groot),
                               span(gid),
                               span(agg),
                               1,
                               span(tip_header),
                               b1_path,
                               out),
           kRcNotMember);
  }
  {
    std::vector<uint8_t> pbytes(b1_path.size() * 48);
    for (size_t i = 0; i < b1_path.size(); ++i)
      for (int li = 0; li < 12; ++li) {
        const uint32_t v = b1_path[i][li];
        for (int b = 0; b < 4; ++b)
          pbytes[i * 48 + li * 4 + b] = static_cast<uint8_t>(v >> (8 * b));
      }
    const uint32_t p = specie_core::KB::P;
    for (int b = 0; b < 4; ++b)
      pbytes[b] = static_cast<uint8_t>(p >> (8 * b));
    uint8_t out[32]{};
    expect("raw ABI non-canonical path limb (path shape)",
           verifier->Verify(span(vk),
                            span(tip_header),
                            height,
                            span(cum_work),
                            span(groot),
                            span(gid),
                            span(agg),
                            1,
                            span(b1_claim),
                            std::span<const uint8_t>(pbytes.data(), pbytes.size()),
                            b1_path.size(),
                            out),
           kRcBadPathShape);
  }

  {
    std::vector<W12> forged = b1_path;
    forged[0][0] = (forged[0][0] + 1) % specie_core::KB::P;
    uint8_t out[32]{};
    expect("block-1 forged sibling",
           CheckHistoryReceipt(*verifier,
                               span(vk),
                               span(tip_header),
                               height,
                               span(cum_work),
                               span(groot),
                               span(gid),
                               span(agg),
                               1,
                               span(b1_claim),
                               forged,
                               out),
           kRcNotMember);
  }
  {
    auto a = agg;
    a[static_cast<size_t>(std::stol(j["flip_offset"].getValStr()))] ^= 1;
    uint8_t out[32]{};
    expect("block-1 with a tampered aggregate",
           CheckHistoryReceipt(*verifier,
                               span(vk),
                               span(tip_header),
                               height,
                               span(cum_work),
                               span(groot),
                               span(gid),
                               span(a),
                               1,
                               span(b1_claim),
                               b1_path,
                               out),
           kRcProofRejected);
  }
  {
    auto t = tip_header;
    t[80] ^= 1;
    uint8_t out[32]{};
    expect("block-1 under a tampered tip header",
           CheckHistoryReceipt(*verifier,
                               span(vk),
                               span(t),
                               height,
                               span(cum_work),
                               span(groot),
                               span(gid),
                               span(agg),
                               1,
                               span(b1_claim),
                               b1_path,
                               out),
           kRcUnbound);
  }

  std::printf("fold_history_receipt_kat: %s\n", failures ? "FAILED" : "OK");
  return failures ? 1 : 0;
}
