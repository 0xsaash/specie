// Correctness gate for the incremental BDS signer (specie_xmss::Bds in xmss_w24.hpp).
// Plain signing rebuilds the whole 2^H tree per signature; BDS advances the auth path in O(h), so it
// must be checked against the tree it claims to describe. This test checks three things:
//   1. For every leaf of small trees, across several (h, k) pairs, the BDS auth path equals the
//      auth path computed from the fully materialized tree.
//   2. A state saved mid-sequence and reloaded signs byte-identically afterwards, and corrupt or
//      oversized state blobs are rejected without allocating.
//   3. At consensus height, the signer advanced to the pinned KAT leaf reproduces the KAT wire
//      signature and persisted state byte for byte.
// Usage: check_xmss_bds [path/to/xmss_signature_kats.json]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <array>
#include <string>
#include <vector>
#include <fstream>
#include <sstream>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

#include "xmss_w24.hpp"
using specie_core::W12;

#if defined(__SANITIZE_ADDRESS__)
#define CHECK_UNDER_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define CHECK_UNDER_ASAN 1
#endif
#endif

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
static std::string sfield(const std::string& js, const std::string& key) {
  size_t k = js.find("\"" + key + "\"");
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s\n", key.c_str());
    std::exit(1);
  }
  size_t q1 = js.find('"', js.find(':', k) + 1), q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static uint64_t nfield(const std::string& js, const std::string& key) {
  size_t k = js.find("\"" + key + "\"");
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

  {
    struct HK {
      int h, k;
    };
    for (HK cfg : {HK{4, 2}, HK{6, 2}, HK{6, 4}, HK{8, 2}}) {
      const int h = cfg.h, k = cfg.k;
      const W12 sk_seed{(uint32_t)(11 + h), 22, 33, 44, 55, 66, 77, 88, 99, 111, 122, 133};
      const specie_xmss::KpSeed kp_tree{(uint32_t)(7 + k), 13, 23, 41};
      const auto tree = specie_xmss::keygen(h, sk_seed, kp_tree);

      specie_xmss::Bds bds(h, k, sk_seed, kp_tree);
      if (!(bds.root == tree.second)) {
        std::fprintf(stderr, "  root h=%d k=%d\n", h, k);
        req(false, "root");
      }

      bool all_match = true;
      const uint64_t n = (uint64_t)1 << h;
      for (uint64_t leaf = 0; leaf < n; leaf++) {
        if (bds.leaf_idx != leaf) {
          all_match = false;
          break;
        }
        const auto ref = specie_xmss::auth_path(h, tree.first, kp_tree, (uint32_t)leaf);
        if (bds.current_auth() != ref) {
          std::fprintf(stderr, "  BDS auth diverged at leaf %llu (h=%d k=%d)\n", (unsigned long long)leaf, h, k);
          all_match = false;
          break;
        }
        if (leaf + 1 < n)
          bds.advance();
      }
      char msg[96];
      std::snprintf(msg, sizeof msg, "BDS auth == naive oracle for ALL 2^%d leaves, exhaustive (h=%d, k=%d)", h, h, k);
      req(all_match && bds.leaf_idx == n - 1, msg);
    }
  }

  {
    const int h = 6, k = 2;
    const W12 sk_seed{2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24};
    const specie_xmss::KpSeed kp_tree{101, 103, 107, 109};
    const W12 msg{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12};

    specie_xmss::Bds a(h, k, sk_seed, kp_tree);
    for (int i = 0; i < 10; i++)
      a.advance();
    const auto blob = a.save();

    specie_xmss::Bds b;
    req(specie_xmss::Bds::load(blob, b), "saved BDS state loads");
    req(b.leaf_idx == a.leaf_idx, "restored cursor resumes at the saved leaf, not at 0");
    req(b.current_auth() == a.current_auth(), "restored auth path is identical");
    req(b.save() == blob, "restored state re-saves byte-identically (round-trip is lossless)");

    for (int i = 0; i < 6; i++) {
      const auto sa = a.sign(msg);
      const auto sb = b.sign(msg);
      if (!(sa.auth == sb.auth && sa.leaf_index == sb.leaf_index && sa.wots.sigma == sb.wots.sigma &&
            sa.wots.kp == sb.wots.kp && sa.kp_tree == sb.kp_tree))
        req(false, "restored signer diverged");
    }
    req(true, "restored signer produces byte-identical signatures thereafter (6 steps)");

    specie_xmss::Bds t;
    {
      auto bad = blob;
      bad.pop_back();
      req(!specie_xmss::Bds::load(bad, t), "truncated state rejected");
    }
    {
      auto bad = blob;
      bad.push_back(0);
      req(!specie_xmss::Bds::load(bad, t), "trailing-byte state rejected");
    }
    {
      auto bad = blob;
      bad[0] ^= 1;
      req(!specie_xmss::Bds::load(bad, t), "bad magic rejected");
    }
    {
      specie_xmss::Bds ex(4, 2, sk_seed, kp_tree);
      for (int i = 0; i < 16; i++)
        ex.advance();
      const auto full = ex.save();
      specie_xmss::Bds u;
      req(ex.leaf_idx == 16 && specie_xmss::Bds::load(full, u) && u.leaf_idx == 16,
          "exhausted state (leaf_idx == 2^h) round-trips through save/load");
      auto bad = full;
      bad[16] = 17;
      req(!specie_xmss::Bds::load(bad, u), "state with leaf_idx == 2^h + 1 rejected");
      bad[16] = 0;
      bad[20] = 1;
      req(!specie_xmss::Bds::load(bad, u), "state with leaf_idx == 2^32 rejected");
    }
    {
      std::vector<uint8_t> evil = {'S', 'P', 'X', 'B', 1, 0, 0, 0, 32, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
      req(evil.size() == 24, "DoS PoC blob is 24 bytes");
      pid_t pid = fork();
      req(pid >= 0, "fork for the memory-bounded DoS probe");
      if (pid == 0) {
#if !defined(CHECK_UNDER_ASAN)
        struct rlimit rl{(rlim_t)1 << 30, (rlim_t)1 << 30};
        setrlimit(RLIMIT_AS, &rl);
#endif
        specie_xmss::Bds probe;
        _exit(specie_xmss::Bds::load(evil, probe) ? 2 : 0);
      }
      int status = 0;
      req(waitpid(pid, &status, 0) == pid, "DoS probe child reaped");
      req(WIFEXITED(status) && WEXITSTATUS(status) == 0,
          "crafted (h=32,k=32) header rejected without allocating (memory-exhaustion DoS)");
    }
  }

  {
    const std::string js = slurp(path);
    const W12 sk_seed = word_from_hex(sfield(js, "sk_seed"));
    const std::string kpt_hex = sfield(js, "kp_tree");
    specie_xmss::KpSeed kp_tree{};
    for (int i = 0; i < 4; i++)
      kp_tree[i] = (uint32_t)std::strtoul(kpt_hex.substr(i * 8, 8).c_str(), nullptr, 16);
    const uint32_t leaf_index = (uint32_t)nfield(js, "leaf_index");
    const W12 msg = word_from_hex(sfield(js, "message"));
    const auto kat_blob = unhex(sfield(js, "sig_wire_hex"));

    specie_xmss::Bds big(specie_xmss::H, 2, sk_seed, kp_tree);
    for (uint32_t i = 0; i < leaf_index; i++)
      big.advance();
    req(big.leaf_idx == leaf_index, "BDS advanced to the pinned KAT leaf");

    const auto kat_bds_state = unhex(sfield(js, "bds_state_hex"));
    req(big.save() == kat_bds_state,
        "C++ Bds::save() == the Rust Bds::save() blob BYTE-FOR-BYTE (persistence format is identical)");
    specie_xmss::Bds fromrust;
    req(specie_xmss::Bds::load(kat_bds_state, fromrust), "C++ Bds::load parses a Rust-produced state blob");
    req(fromrust.leaf_idx == leaf_index && fromrust.current_auth() == big.current_auth(),
        "the Rust-loaded signer resumes at the same leaf with the same auth path");

    const auto bds_wire = specie_xmss::serialize(big.sign(msg));
    req(bds_wire == kat_blob,
        "BDS at consensus H reproduces the pinned KAT wire BYTE-FOR-BYTE (BDS == naive Rust signer)");
  }

  std::printf("==== check_xmss_bds: %d passed, 0 failed (the incremental signer matches the tree) ====\n", passed);
  return 0;
}
