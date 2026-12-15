// Checks the XMSS wire signature against the conformance vectors using xmss_w24.hpp.
// The coin owner is the XMSS root, enforced in-circuit, so the auth path to the root must be on the
// wire for an independent verifier to check a spend. This test parses the wire blob with an
// independent implementation and reproduces the accept/reject decision.
// It also checks that leaf-only verification is not enough: a signature valid at its own tree leaf
// must not spend a coin owned by a different root.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <array>
#include <string>
#include <vector>
#include <fstream>
#include <sstream>
#include <csignal>
#include <sys/wait.h>
#include <unistd.h>

#include "xmss_w24.hpp"
using specie_core::W12;

static W12 word_from_hex(const std::string& s) {
  W12 w{};
  for (int i = 0; i < 12; i++)
    w[i] = (uint32_t)std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
}
static std::vector<uint8_t> unhex(const std::string& h) {
  auto v = [](char c) { return c <= '9' ? c - '0' : (c | 0x20) - 'a' + 10; };
  std::vector<uint8_t> b;
  b.reserve(h.size() / 2);
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    b.push_back((uint8_t)((v(h[i]) << 4) | v(h[i + 1])));
  return b;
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
  size_t q1 = js.find('"', js.find(':', k) + 1), q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static uint64_t nfield(const std::string& js, const std::string& key, size_t from = 0) {
  size_t k = js.find("\"" + key + "\"", from);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s\n", key.c_str());
    std::exit(1);
  }
  return std::strtoull(js.c_str() + js.find(':', k) + 1, nullptr, 10);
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

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/xmss_signature_kats.json";
  const std::string js = slurp(path);

  req((int)nfield(js, "h") == specie_xmss::H, "pinned h == the C++ consensus H");
  req((size_t)nfield(js, "sig_bytes") == specie_xmss::XMSS_SIG_BYTES,
      "pinned sig_bytes == the C++ codec's XMSS_SIG_BYTES");
  req((size_t)nfield(js, "wots_prefix_bytes") == specie_xmss::WOTS_PREFIX_BYTES,
      "pinned wots_prefix_bytes == the C++ WOTS prefix length");

  const W12 root = word_from_hex(sfield(js, "owner_root"));
  const W12 leaf_pinned = word_from_hex(sfield(js, "leaf_pk"));
  const W12 msg = word_from_hex(sfield(js, "message"));
  const std::vector<uint8_t> blob = unhex(sfield(js, "sig_wire_hex"));
  req(blob.size() == specie_xmss::XMSS_SIG_BYTES, "wire blob is exactly XMSS_SIG_BYTES");

  specie_xmss::WireSignature sig;
  req(specie_xmss::deserialize(blob, sig), "the canonical wire blob PARSES in C++");
  req((int)sig.auth.size() == specie_xmss::H, "parsed auth path has H siblings");
  req(sig.leaf_index == (uint32_t)nfield(js, "leaf_index"), "parsed leaf_index matches the vector");

  req(specie_xmss::serialize(sig) == blob, "C++ re-serialization is byte-identical (codec is lossless)");

  const auto digits = specie_wots::message_digits(msg);
  req(specie_xmss::verify_wire(root, sig, digits), "C++ verifies the wire signature against the OWNER ROOT");
  {
    const size_t neg = js.find("\"negatives\"");
    const size_t wm = js.find("\"wrong_message\"", neg);
    const size_t wm_end = js.find('}', wm);
    req(neg != std::string::npos && wm != std::string::npos &&
            js.substr(wm, wm_end - wm).find("\"expected_accept\": false") != std::string::npos,
        "KAT lists the wrong_message negative with expected_accept false");
    W12 m1 = msg;
    m1[0] ^= 1u;
    req(!specie_xmss::verify_wire(root, sig, specie_wots::message_digits(m1)),
        "wrong_message rejected (signature over M0 verified against message limb 0 ^ 1)");
  }
  for (int c = specie_wots::CHAINS - 5; c < specie_wots::CHAINS; c++) {
    auto s2 = sig;
    s2.wots.sigma[c][0] ^= 1u;
    char what[64];
    std::snprintf(what, sizeof what, "tampered checksum-chain sigma[%d] rejected", c);
    req(!specie_xmss::verify_wire(root, s2, digits), what);
  }

  {
    std::array<W12, specie_wots::CHAINS> ends{};
    for (int i = 0; i < specie_wots::CHAINS; i++)
      ends[i] = specie_wots::chain(sig.wots.sigma[i], sig.wots.kp, (uint32_t)i, digits[i], (uint32_t)specie_wots::L);
    const W12 leaf = specie_wots::compress_pk(ends, sig.wots.kp);
    req(leaf == leaf_pinned, "the WOTS prefix compresses to the pinned LEAF");
    req(!(leaf == root), "leaf != root (or this vector would prove nothing)");
    req(specie_wots::verify(leaf, sig.wots, digits), "specie_wots::verify accepts it AT THE LEAF");
  }

  {
    const W12 sk_seed = word_from_hex(sfield(js, "sk_seed"));
    const std::string kpt_hex = sfield(js, "kp_tree");
    specie_xmss::KpSeed kp_tree{};
    for (int k = 0; k < 4; k++)
      kp_tree[k] = (uint32_t)std::strtoul(kpt_hex.substr(k * 8, 8).c_str(), nullptr, 16);

    const specie_xmss::WireSignature signed_sig = specie_xmss::sign_wire(sk_seed, kp_tree, sig.leaf_index, msg);
    req(specie_xmss::serialize(signed_sig) == blob,
        "sign_wire reproduces the pinned wire blob BYTE-FOR-BYTE (C++ signer == Rust signer)");
    req(specie_xmss::verify_wire(root, signed_sig, digits),
        "the freshly C++-signed wire verifies against the owner ROOT (sign/verify round-trip)");
  }

  {
    W12 other = root;
    other[0] ^= 1u;
    req(!specie_xmss::verify_wire(other, sig, digits),
        "verify_leaf_only: a leaf-valid signature does NOT spend a coin owned by another root");
  }

  {
    auto s2 = sig;
    s2.leaf_index ^= 1u;
    req(!specie_xmss::verify_wire(root, s2, digits), "wrong_leaf_index rejected");
  }
  {
    auto s2 = sig;
    s2.auth[0][0] ^= 1u;
    req(!specie_xmss::verify_wire(root, s2, digits), "tamper_auth rejected");
  }
  {
    auto s2 = sig;
    s2.kp_tree[0] ^= 1u;
    req(!specie_xmss::verify_wire(root, s2, digits), "wrong_kp_tree rejected");
  }
  {
    auto s2 = sig;
    s2.wots.sigma[0][0] ^= 1u;
    req(!specie_xmss::verify_wire(root, s2, digits), "tampered sigma rejected");
  }
  {
    auto s2 = sig;
    s2.wots.kp[0] ^= 1u;
    req(!specie_xmss::verify_wire(root, s2, digits), "tampered wots.kp (per-leaf randomizer) rejected");
  }

  {
    auto b = blob;
    b.pop_back();
    specie_xmss::WireSignature t;
    req(!specie_xmss::deserialize(b, t), "truncated blob rejected AT PARSE");
  }
  {
    auto b = blob;
    b.push_back(0);
    specie_xmss::WireSignature t;
    req(!specie_xmss::deserialize(b, t), "over-long blob rejected AT PARSE");
  }
  {
    std::vector<uint8_t> b(blob.begin(), blob.begin() + specie_xmss::WOTS_PREFIX_BYTES);
    specie_xmss::WireSignature t;
    req(!specie_xmss::deserialize(b, t), "a pre-seam-2 6404-byte WOTS blob does NOT parse as XMSS");
  }
  {
    auto b = blob;
    const size_t li = specie_xmss::WOTS_PREFIX_BYTES + specie_xmss::AUTH_BYTES;
    const uint32_t bad = (uint32_t)1u << specie_xmss::H;
    for (int k = 0; k < 4; k++)
      b[li + k] = (uint8_t)(bad >> (8 * k));
    specie_xmss::WireSignature t;
    req(!specie_xmss::deserialize(b, t), "leaf_index == 2^H rejected AT PARSE (encoding stays injective)");
  }
  {
    auto b = blob;
    const size_t off = specie_xmss::WOTS_PREFIX_BYTES;
    for (int k = 0; k < 4; k++)
      b[off + k] = 0xFF;
    specie_xmss::WireSignature t;
    req(!specie_xmss::deserialize(b, t), "non-canonical limb (auth) rejected AT PARSE");
  }
  {
    auto b = blob;
    const size_t off = specie_xmss::WOTS_PREFIX_BYTES - (size_t)specie_wots::KP * 4;
    const uint32_t P = specie_core::KB::P;
    for (int k = 0; k < 4; k++)
      b[off + k] = (uint8_t)(P >> (8 * k));
    specie_xmss::WireSignature t;
    req(!specie_xmss::deserialize(b, t), "non-canonical limb (WOTS kp_seed) rejected AT PARSE");
  }

  {
    auto b = blob;
    const size_t off = specie_xmss::XMSS_SIG_BYTES - 4;
    const uint32_t P = specie_core::KB::P;
    for (int k = 0; k < 4; k++)
      b[off + k] = (uint8_t)(P >> (8 * k));
    specie_xmss::WireSignature t;
    req(!specie_xmss::deserialize(b, t), "non-canonical limb (kp_tree[3] == P) rejected AT PARSE");
  }

  {
    const W12 sk_seed = word_from_hex(sfield(js, "sk_seed"));
    const std::string kpt_hex = sfield(js, "kp_tree");
    specie_xmss::KpSeed kp_tree{};
    for (int k = 0; k < 4; k++)
      kp_tree[k] = (uint32_t)std::strtoul(kpt_hex.substr(k * 8, 8).c_str(), nullptr, 16);
    const uint32_t last = ((uint32_t)1 << specie_xmss::H) - 1;
    const auto tree = specie_xmss::keygen(specie_xmss::H, sk_seed, kp_tree);
    req(tree.second == root, "keygen(sk_seed, kp_tree) root == owner_root");
    specie_xmss::WireSignature top;
    top.wots = specie_wots::sign(
        specie_wots::keygen(specie_xmss::wots_sk(sk_seed, last), specie_xmss::wots_kp_for_leaf(kp_tree, last)),
        digits);
    top.auth = specie_xmss::auth_path(specie_xmss::H, tree.first, kp_tree, last);
    top.leaf_index = last;
    top.kp_tree = kp_tree;
    specie_xmss::WireSignature parsed;
    req(specie_xmss::deserialize(specie_xmss::serialize(top), parsed) && parsed.leaf_index == last,
        "a wire signature at leaf_index 2^H - 1 parses");
    req(specie_xmss::verify_wire(root, parsed, digits), "a signature at leaf_index 2^H - 1 verifies against the root");
  }

  {
    specie_xmss::WireSignature bad{};
    bad.auth.resize((size_t)(specie_xmss::H - 1));
    pid_t pid = fork();
    req(pid >= 0, "fork for the serialize auth-len probe");
    if (pid == 0) {
      std::signal(SIGABRT, SIG_DFL);
      (void)specie_xmss::serialize(bad);
      _exit(0);
    }
    int st = 0;
    req(waitpid(pid, &st, 0) == pid, "auth-len probe reaped");
    req(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT, "serialize fail-closes on auth.len() != H");
  }

  std::printf("==== check_xmss_signature_kats: %d passed, 0 failed (the wire is independently checkable) ====\n",
              passed);
  return 0;
}
