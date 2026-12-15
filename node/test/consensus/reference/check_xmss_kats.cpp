// Checks that the coin owner is the XMSS root, using xmss_w24.hpp.
// The pinned conformance values sit at the leaf layer (WOTS public keys and tree internals), so they
// alone cannot show whether an owner is a bare WOTS public key or the XMSS root above it. This test
// re-folds the auth path with an independent implementation and requires the pinned root.
// It also requires that the leaf public key in the tree vectors equals the owner in the signature
// vectors, tying the two files together: the signature owner is the tree leaf, and the coin owner
// is the root above it.
// Usage: check_xmss_kats [path/to/conformance/xmss_signature_kats.json]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <array>
#include <string>
#include <vector>
#include <fstream>
#include <sstream>

#include "xmss_w24.hpp"
using specie_core::W12;

static W12 word_from_hex(const std::string& s) {
  W12 w{};
  for (int i = 0; i < 12; i++)
    w[i] = (uint32_t)std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
}
static std::string hexw(const W12& w) {
  char buf[9];
  std::string s;
  for (int i = 0; i < 12; i++) {
    std::snprintf(buf, sizeof buf, "%08x", w[i]);
    s += buf;
  }
  return s;
}
static std::string slurp(const char* p) {
  std::ifstream f(p);
  if (!f) {
    std::fprintf(stderr, "FAIL: cannot open %s\n", p);
    std::exit(1);
  }
  std::stringstream ss;
  ss << f.rdbuf();
  return ss.str();
}
static std::string sfield(const std::string& js, const std::string& key, size_t from = 0) {
  size_t k = js.find("\"" + key + "\"", from);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s\n", key.c_str());
    std::exit(1);
  }
  size_t q1 = js.find('"', js.find(':', k) + 1);
  size_t q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static uint64_t nfield(const std::string& js, const std::string& key, size_t from = 0) {
  size_t k = js.find("\"" + key + "\"", from);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s\n", key.c_str());
    std::exit(1);
  }
  size_t c = js.find(':', k) + 1;
  return std::strtoull(js.c_str() + c, nullptr, 10);
}
static int passed = 0;
static void req(bool ok, const char* what) {
  if (!ok) {
    std::fprintf(stderr, "FAIL: %s\n", what);
    std::exit(1);
  }
  std::printf("  OK   %s\n", what);
  passed++;
}

static W12 fold_auth(const W12& leaf,
                     uint32_t leaf_index,
                     const specie_xmss::KpSeed& kp,
                     const std::vector<W12>& auth) {
  W12 node = leaf;
  size_t idx = leaf_index;
  for (size_t ht = 0; ht < auth.size(); ++ht) {
    const uint32_t pidx = (uint32_t)(idx >> 1);
    node = (idx & 1) == 0 ? specie_xmss::tree_node(node, auth[ht], kp, (uint32_t)ht, pidx)
                          : specie_xmss::tree_node(auth[ht], node, kp, (uint32_t)ht, pidx);
    idx >>= 1;
  }
  return node;
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/xmss_signature_kats.json";
  std::string js = slurp(path);
  const size_t section = js.find("\"owner_root_construction\"");
  req(section != std::string::npos, "owner-root construction section present");
  js = js.substr(section);

  const int h = (int)nfield(js, "h");
  req(h == specie_xmss::H, "pinned h matches the C++ consensus H");

  const W12 leaf = word_from_hex(sfield(js, "leaf_pk"));
  const uint32_t leaf_index = (uint32_t)nfield(js, "leaf_index");
  const W12 want_root = word_from_hex(sfield(js, "owner_root"));

  const std::string kp_hex = sfield(js, "kp_tree");
  specie_xmss::KpSeed kp{};
  for (int i = 0; i < specie_xmss::XKP; i++)
    kp[i] = (uint32_t)std::strtoul(kp_hex.substr(i * 8, 8).c_str(), nullptr, 16);

  std::vector<W12> auth;
  {
    size_t p = js.find("\"auth\"");
    req(p != std::string::npos, "auth array present");
    p = js.find('[', p);
    for (int j = 0; j < h; j++) {
      size_t q1 = js.find('"', p + 1), q2 = js.find('"', q1 + 1);
      auth.push_back(word_from_hex(js.substr(q1 + 1, q2 - q1 - 1)));
      p = q2;
    }
  }
  req((int)auth.size() == h, "auth path has exactly h siblings");

  const W12 got = fold_auth(leaf, leaf_index, kp, auth);
  if (got != want_root) {
    std::fprintf(stderr, "FAIL: root mismatch\n  want %s\n  got  %s\n", hexw(want_root).c_str(), hexw(got).c_str());
    std::exit(1);
  }
  req(true, "independent C++ fold reproduces the pinned owner_root");
  req(leaf != want_root, "leaf_pk != owner_root (or the vector would prove nothing)");

  {
    const size_t wots = js.find("\"wots_leaf\"");
    req(wots != std::string::npos, "wots_leaf section present");
    const W12 sig_owner = word_from_hex(sfield(js.substr(wots), "owner"));
    req(sig_owner == leaf, "xmss_kats.leaf_pk == signature_kats.owner (the pre-seam-2 owner is now the LEAF)");
  }

  req(fold_auth(leaf, leaf_index ^ 1, kp, auth) != want_root,
      "wrong_leaf_index: sibling ordering and the per-level tweak are bound");
  {
    std::vector<W12> a = auth;
    a[0][0] ^= 1u;
    req(fold_auth(leaf, leaf_index, kp, a) != want_root, "tamper_auth_sibling: siblings are bound");
  }
  {
    specie_xmss::KpSeed k2 = kp;
    k2[0] ^= 1u;
    req(fold_auth(leaf, leaf_index, k2, auth) != want_root, "wrong_kp_tree: the per-address tweak is bound");
  }
  {
    std::vector<W12> a = auth;
    a[0] = auth[1];
    req(fold_auth(leaf, leaf_index, kp, a) != want_root, "height_replay: the tweak binds the height");
  }
  {
    W12 l2 = leaf;
    l2[0] ^= 1u;
    req(fold_auth(l2, leaf_index, kp, auth) != want_root, "wrong_leaf: the fold is anchored at the leaf");
  }

  std::printf("==== check_xmss_kats: %d passed, 0 failed (owner = XMSS root) ====\n", passed);
  return 0;
}
