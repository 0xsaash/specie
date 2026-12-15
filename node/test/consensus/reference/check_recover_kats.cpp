// Cross-language wallet-recovery known-answer test (non-consensus wallet key derivation).
// Re-derives, through wots_wallet.hpp, the per-path owners pinned in the recovery section of
// conformance/wallet_kats.json for every distinct (account, change, index) path in the vectors.
// By default it derives each path's key material and checks that distinct paths give distinct keys.
// Where a recovery path is also pinned in the vector or coordinate_coverage sections, it checks the
// derived address seed and kp_tree against those pins and the recovery owner against the pinned
// owner; for (0,0,0) it also folds the leaf_pk derived from sk_seed along the pinned auth paths to
// the recovery owner.
// With SPECIE_SLOW=1 it also rebuilds each XMSS tree (about 58 s each) and checks that its root
// equals the pinned owner. Usage: check_recover_kats [wallet_kats.json].
#include <array>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

#include "wots_wallet.hpp"
using namespace specie_wots;

static std::string field(const std::string& js, const std::string& key) {
  size_t k = js.find("\"" + key + "\"");
  if (k == std::string::npos)
    return "";
  size_t c = js.find(':', k), q1 = js.find('"', c + 1), q2 = js.find('"', q1 + 1);
  if (c == std::string::npos || q1 == std::string::npos || q2 == std::string::npos)
    return "";
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static uint32_t numf(const std::string& js, const std::string& key, bool& found) {
  size_t k = js.find("\"" + key + "\"");
  found = (k != std::string::npos);
  if (!found)
    return 0;
  size_t c = js.find(':', k) + 1;
  while (c < js.size() && (js[c] == ' ' || js[c] == '\t'))
    c++;
  return (uint32_t)strtoul(js.c_str() + c, nullptr, 10);
}
static std::vector<uint8_t> unhex(const std::string& h) {
  auto v = [](char c) { return c <= '9' ? c - '0' : (c | 0x20) - 'a' + 10; };
  std::vector<uint8_t> b;
  b.reserve(h.size() / 2);
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    b.push_back((uint8_t)((v(h[i]) << 4) | v(h[i + 1])));
  return b;
}
static std::string hexs(const std::array<uint8_t, 48>& b) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (uint8_t x : b) {
    s.push_back(d[x >> 4]);
    s.push_back(d[x & 0xf]);
  }
  return s;
}
static std::string kp_hex(const specie_xmss::KpSeed& k) {
  char buf[9];
  std::string s;
  for (uint32_t v : k) {
    snprintf(buf, sizeof buf, "%08x", v);
    s += buf;
  }
  return s;
}
static W12 fold_auth(W12 node, const std::vector<W12>& auth, const specie_xmss::KpSeed& kp_tree, uint32_t leaf) {
  size_t i = leaf;
  for (size_t ht = 0; ht < auth.size(); ++ht) {
    const uint32_t p = (uint32_t)(i >> 1);
    node = (i & 1) == 0 ? specie_xmss::tree_node(node, auth[ht], kp_tree, (uint32_t)ht, p)
                        : specie_xmss::tree_node(auth[ht], node, kp_tree, (uint32_t)ht, p);
    i >>= 1;
  }
  return node;
}
static std::string word_hex(const W12& w) {
  char buf[9];
  std::string s;
  for (int i = 0; i < 12; i++) {
    snprintf(buf, sizeof buf, "%08x", w[i]);
    s += buf;
  }
  return s;
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/wallet_kats.json";
  std::ifstream f(path);
  if (!f) {
    printf("  FAIL cannot open KAT %s\n", path);
    return 1;
  }
  std::stringstream ss;
  ss << f.rdbuf();
  std::string js = ss.str();
  const std::string full = js;
  size_t recovery = js.find("\"recovery\"");
  if (recovery == std::string::npos) {
    printf("  FAIL recovery section missing\n");
    return 1;
  }
  js = js.substr(recovery);

  std::string bip39_hex = field(js, "bip39_seed_hex");
  if (bip39_hex.size() != 128) {
    printf("  FAIL bip39_seed_hex len %zu != 128\n", bip39_hex.size());
    return 1;
  }
  std::array<uint8_t, 64> bip39{};
  {
    auto b = unhex(bip39_hex);
    for (int i = 0; i < 64; i++)
      bip39[i] = b[i];
  }

  std::map<std::tuple<uint32_t, uint32_t, uint32_t>, std::string> paths;
  int conflicts = 0;
  for (size_t p = 0; (p = js.find("\"owner\"", p)) != std::string::npos;) {
    size_t os = js.rfind('{', p), oe = js.find('}', p);
    std::string obj = js.substr(os, oe - os);
    std::string owner = field(obj, "owner");
    bool ha, hc, hi;
    uint32_t a = numf(obj, "account", ha), c = numf(obj, "change", hc), i = numf(obj, "index", hi);
    p = oe;
    if (owner.size() != 96 || !ha || !hc || !hi)
      continue;
    auto key = std::make_tuple(a, c, i);
    auto it = paths.find(key);
    if (it != paths.end() && it->second != owner) {
      printf("  FAIL two pinned owners for path (%u,%u,%u)\n", std::get<0>(key), std::get<1>(key), std::get<2>(key));
      conflicts++;
    }
    paths[key] = owner;
  }
  if (paths.size() < 5) {
    printf("  FAIL expected >= 5 distinct recovery paths, got %zu\n", paths.size());
    return 1;
  }

  struct Pin {
    std::string aseed, kp_tree, owner;
    std::vector<std::string> sigs;
  };
  std::map<std::tuple<uint32_t, uint32_t, uint32_t>, Pin> pins;
  {
    const size_t v = full.find("\"vector\"");
    const size_t ve = full.find('}', v);
    if (v != std::string::npos && ve != std::string::npos) {
      const std::string o = full.substr(v, ve - v);
      bool ha, hc, hi;
      const uint32_t a = numf(o, "account", ha), c = numf(o, "change", hc), i = numf(o, "address_index", hi);
      if (ha && hc && hi)
        pins[std::make_tuple(a, c, i)] =
            Pin{field(o, "address_seed_hex"), field(o, "kp_tree"), field(o, "owner"), {field(o, "sig_wire_hex")}};
    }
    const size_t cc = full.find("\"coordinate_coverage\"");
    const size_t ce = cc == std::string::npos ? std::string::npos : full.find("\"recovery\"", cc);
    for (size_t o = cc == std::string::npos ? std::string::npos : full.find('{', cc + 1);
         o != std::string::npos && o < ce;
         o = full.find('{', o + 1)) {
      const size_t e = full.find('}', o);
      const std::string obj = full.substr(o, e - o);
      bool ha, hc, hi;
      const uint32_t a = numf(obj, "account", ha), c = numf(obj, "change", hc), i = numf(obj, "index", hi);
      if (!ha || !hc || !hi)
        continue;
      Pin& pin = pins[std::make_tuple(a, c, i)];
      if (!field(obj, "address_seed_hex").empty()) {
        pin.aseed = field(obj, "address_seed_hex");
        pin.kp_tree = field(obj, "kp_tree");
        pin.owner = field(obj, "owner");
      }
      if (!field(obj, "sig_wire_hex").empty())
        pin.sigs.push_back(field(obj, "sig_wire_hex"));
      o = e;
    }
  }

  int pass = 0, fail = conflicts;
  auto chk = [&](bool ok, const std::string& what) {
    (ok ? pass : fail)++;
    printf("  %s %s\n", ok ? "OK  " : "FAIL", what.c_str());
  };
  int pinned = 0, folded = 0;
  std::vector<std::pair<W12, specie_xmss::KpSeed>> mats;
  for (auto& [key, owner] : paths) {
    auto [a, c, i] = key;
    auto aseed = wallet::derive_address_seed(bip39, a, c, i);
    W12 sk_seed{};
    specie_xmss::KpSeed kp_tree{};
    wallet::expand_seed_xmss(aseed, sk_seed, kp_tree);
    mats.push_back({sk_seed, kp_tree});
    auto pit = pins.find(key);
    if (pit == pins.end() || pit->second.aseed.empty())
      continue;
    const Pin& pin = pit->second;
    char tag[48];
    snprintf(tag, sizeof tag, "(%u,%u,%u)", a, c, i);
    chk(hexs(aseed) == pin.aseed, std::string("recovery path ") + tag + ": address seed == pinned address_seed_hex");
    chk(kp_hex(kp_tree) == pin.kp_tree, std::string("recovery path ") + tag + ": kp_tree == pinned kp_tree");
    chk(owner == pin.owner, std::string("recovery path ") + tag + ": recovery owner == pinned owner");
    pinned++;
    for (const auto& sh : pin.sigs) {
      specie_xmss::WireSignature ws;
      const bool parsed = specie_xmss::deserialize(unhex(sh), ws);
      const W12 lpk = specie_xmss::wots_leaf_pk(sk_seed, kp_tree, ws.leaf_index);
      chk(parsed && ws.kp_tree == kp_tree && word_hex(fold_auth(lpk, ws.auth, kp_tree, ws.leaf_index)) == owner,
          std::string("recovery path ") + tag + ": leaf_pk from sk_seed at leaf " + std::to_string(ws.leaf_index) +
              " folds along the pinned auth path to the recovery owner");
      folded++;
    }
  }
  chk(pinned >= 3 && folded >= 2,
      "recovery paths cross-checked against pins: " + std::to_string(pinned) + " paths, " + std::to_string(folded) +
          " auth-path folds (need >= 3, >= 2)");
  bool all_distinct = true;
  for (size_t a = 0; a < mats.size(); a++)
    for (size_t b = a + 1; b < mats.size(); b++)
      if (mats[a].first == mats[b].first && mats[a].second == mats[b].second)
        all_distinct = false;
  if (all_distinct) {
    pass++;
    printf("  OK   %zu recovery paths derive DISTINCT key material (KDF uses account/change/index)\n", paths.size());
  } else {
    fail++;
    printf("  FAIL two recovery paths share key material — the KDF ignores part of the path\n");
  }

  if (const char* slow = std::getenv("SPECIE_SLOW"); slow && slow[0] == '1') {
    size_t idx = 0;
    for (auto& [key, owner] : paths) {
      auto [a, c, i] = key;
      printf("  ..   keygen (%u,%u,%u) tree (~58s)\n", a, c, i);
      auto built = specie_xmss::keygen(specie_xmss::H, mats[idx].first, mats[idx].second);
      bool ok = word_hex(built.second) == owner;
      if (ok) {
        pass++;
        printf("  OK   SLOW keygen(%u,%u,%u).root == pinned owner\n", a, c, i);
      } else {
        fail++;
        printf("  FAIL SLOW keygen(%u,%u,%u).root != pinned owner\n    want %s\n    got  %s\n",
               a,
               c,
               i,
               owner.c_str(),
               word_hex(built.second).c_str());
      }
      idx++;
    }
  } else {
    printf("  skip SLOW tree rebuild (set SPECIE_SLOW=1) — the per-path seed->owner match is full-tier\n");
  }

  printf("\n  %d passed, %d failed (%zu distinct paths)\n", pass, fail, paths.size());
  return fail ? 1 : 0;
}
