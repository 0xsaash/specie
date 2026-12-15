// Byte-identity gate between the C++ XMSS-over-WOTS+ (width-24) code and the Rust reference.
// The pinned Rust root must not be re-pinned from Rust's own output, since that would agree with
// itself regardless of any change. This test recomputes the roots with an independent implementation,
// so the pinned vector is anchored by two sources that share no code.
// It computes the h=4 root for the same fixed seed as the Rust vector, runs a sign/verify round
// trip, and runs a negative control (a mutated sibling must not verify) so that a verifier that
// accepts everything cannot pass.
#include <chrono>
#include <cstdio>
#include <cstring>
#include <string>

#include "xmss_w24.hpp"

using specie_core::W12;
using specie_xmss::CHAINS;

static void hex(const W12& w, char* out) {
  for (int i = 0; i < 12; ++i)
    std::snprintf(out + i * 8, 9, "%08x", w[i]);
}

int main() {
  int pass = 0, fail = 0;
  auto check = [&](bool ok, const char* what) {
    if (ok) {
      ++pass;
    } else {
      ++fail;
      std::printf("  FAIL %s\n", what);
    }
  };

  W12 sk_seed{};
  for (int i = 0; i < 12; ++i)
    sk_seed[i] = static_cast<uint32_t>(i + 1);
  specie_xmss::KpSeed kp{};
  for (int i = 0; i < 4; ++i)
    kp[i] = (0x1234u + static_cast<uint32_t>(i)) | 1u;
  const int h = 4;

  auto [leaves, root] = specie_xmss::keygen(h, sk_seed, kp);
  char buf[97] = {0};
  hex(root, buf);
  std::printf("  XMSS w24 h=%d root = %s\n", h, buf);
  check(leaves.size() == (1u << h), "leaf count == 2^h");
  check(std::string(buf) ==
            "356fe7b212412ec93a0133c67a1f8152732ebe6d37a1274e288dc6e15d520b5268376bfa00b942d10f4a56aa4ac754c0",
        "h=4 root == pinned Rust KAT_ROOT_H4 (independent C++ recompute agrees)");

  char b0[97] = {0}, bz[97] = {0};
  hex(leaves[0], b0);
  hex(leaves[(1u << h) - 1], bz);
  std::printf("  leaf0 = %s\n  leafZ = %s\n", b0, bz);

  const uint32_t leaf = 5;
  std::array<uint32_t, CHAINS> digits{};
  for (int i = 0; i < CHAINS; ++i)
    digits[i] = static_cast<uint32_t>(i % (specie_wots::L + 1));

  const auto wkp = specie_xmss::wots_kp_for_leaf(kp, leaf);
  const auto sk = specie_xmss::wots_sk(sk_seed, leaf);
  std::array<W12, CHAINS> sigma{};
  for (int i = 0; i < CHAINS; ++i)
    sigma[i] = specie_wots::chain(sk[i], wkp, static_cast<uint32_t>(i), 0, digits[i]);
  auto auth = specie_xmss::auth_path(h, leaves, kp, leaf);

  check(specie_xmss::verify(root, sigma, wkp, auth, kp, leaf, digits), "sign -> verify round trip");

  auto bad = auth;
  bad[0][0] ^= 1u;
  check(!specie_xmss::verify(root, sigma, wkp, bad, kp, leaf, digits), "mutated auth path REJECTED");

  check(!specie_xmss::verify(root, sigma, wkp, auth, kp, leaf + 1, digits), "wrong leaf index REJECTED");

  {
    const auto t0 = std::chrono::steady_clock::now();
    specie_xmss::KpSeed kp_h{};
    for (int i = 0; i < 4; ++i)
      kp_h[i] = (0x584du + static_cast<uint32_t>(i)) | 1u;
    auto [lv, root_h] = specie_xmss::keygen(specie_xmss::H, sk_seed, kp_h);
    const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    char bh[97] = {0};
    hex(root_h, bh);
    std::printf("  H=%d root = %s   (keygen %.1fs, %zu leaves)\n", specie_xmss::H, bh, secs, lv.size());
    check(lv.size() == (1u << specie_xmss::H), "consensus-height leaf count == 2^H");
    check(std::string(bh) ==
              "5b4fc0734c322cfd674a51d9469f3332651bc24f727878c92d44ece55889fae15d71184f6ee9ba826d14ff5e0212c82c",
          "H=16 root == pinned Rust KAT_ROOT_H_CONSENSUS (independent C++ recompute agrees)");
  }

  std::printf("==== C++ XMSS-w24 authority: %d passed, %d failed ====\n", pass, fail);
  return fail == 0 ? 0 : 1;
}
