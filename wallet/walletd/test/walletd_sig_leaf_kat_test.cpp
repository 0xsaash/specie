// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Known-answer test for the XMSS-root signature at a non-first leaf.
// Pins leaf_index = 5 on the (0,0,0) tree against the coordinate_coverage.leaf vector in
// conformance/wallet_kats.json, which proves signing works past leaf 0 and that the wire's
// leaf_index field (offset 7172) carries the real leaf rather than a constant 0.
// Uses the real ABI and folds the 2^16-leaf tree once (about 5 s), so it belongs to the slow tier.

#include <univalue.h>

#include "specie/wallet/signer.h"
#include "specie/wallet/xmss_tree.h"

#include <array>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using namespace specie::wallet;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

static std::string json_str(const std::string& doc, const std::string& key) {
  auto k = doc.find("\"" + key + "\"");
  if (k == std::string::npos)
    return "";
  auto q1 = doc.find('"', doc.find(':', k) + 1);
  auto q2 = doc.find('"', q1 + 1);
  return doc.substr(q1 + 1, q2 - q1 - 1);
}
static std::vector<uint8_t> unhex(const std::string& h) {
  auto nib = [](char c) { return c <= '9' ? c - '0' : (c | 32) - 'a' + 10; };
  std::vector<uint8_t> v;
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    v.push_back(uint8_t(nib(h[i]) * 16 + nib(h[i + 1])));
  return v;
}
static std::string tohex(const std::vector<uint8_t>& b) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (uint8_t x : b) {
    s += d[x >> 4];
    s += d[x & 15];
  }
  return s;
}

int main() {
  std::ifstream f(SPECIE_WALLET_KATS);
  if (!f) {
    std::printf(
        "  [FAIL] wallet_kats.json not readable at %s — a KAT test must never pass green on a missing vector (-7)\n",
        SPECIE_WALLET_KATS);
    return 1;
  }
  std::stringstream ss;
  ss << f.rdbuf();
  const std::string doc = ss.str();

  const auto sv = unhex(json_str(doc, "address_seed_hex"));
  const auto mv = unhex(json_str(doc, "message"));
  Check(sv.size() == 48, "address_seed_hex is a 48-byte tree seed");
  Check(mv.size() == 48, "message is a 48-byte Word");

  UniValue root;
  uint32_t leaf = 0;
  std::string want_hex;
  if (root.read(doc) && root.exists("coordinate_coverage") && root["coordinate_coverage"].exists("leaf")) {
    const UniValue& lf = root["coordinate_coverage"]["leaf"];
    leaf = uint32_t(lf["leaf_index"].getInt<int64_t>());
    want_hex = lf["sig_wire_hex"].get_str();
  }
  Check(!want_hex.empty() && leaf > 0, "coordinate_coverage.leaf present with leaf_index > 0");
  if (g_fail) {
    std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
    return g_fail ? 1 : 0;
  }

  Seed seed{};
  for (int i = 0; i < 48; i++)
    seed[i] = sv[i];
  Msg msg{};
  for (int i = 0; i < 12; i++)
    for (int k = 0; k < 4; k++)
      msg[4 * i + k] = mv[4 * i + (3 - k)];

  XmssTree tree(seed);
  const std::vector<uint8_t> wire0 = tree.sign_at(0, msg, [](const std::vector<uint8_t>&) {});
  Check(tohex(wire0) == json_str(doc, "sig_wire_hex"),
        "leaf-0 sig_wire byte-matches the origin vector (anchors the signing path + Word endianness)");
  const std::vector<uint8_t> wire = tree.sign_at(leaf, msg, [](const std::vector<uint8_t>&) {});

  Check(wire.size() == 7192, "sig wire is 7192 bytes (XMSS-root)");
  Check(tohex(wire) == want_hex, "leaf-5 sig_wire byte-matches the conformance vector (leaf>0 signing pinned)");
  if (wire.size() == 7192) {
    const uint32_t wl = uint32_t(wire[7172]) | (uint32_t(wire[7173]) << 8) | (uint32_t(wire[7174]) << 16) |
                        (uint32_t(wire[7175]) << 24);
    Check(wl == leaf, "wire leaf_index field (offset 7172) carries the real leaf, not a frozen 0");
  }

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
