// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Known-answer test for the aggregate proof verifier, rule:aggproof. It links the fold library and
// calls the C ABI specie_verify_aggregate over the pinned fixtures in conformance/mainnet and
// conformance/regtest aggregate_kats/. Checks the valid case plus the expected return codes for a
// flipped proof byte, wrong state root, wrong height, truncated VK and bad magic, and that the
// embedded VK matches the fixture. The node derives every bound value (header, height, cum_work,
// genesis constants) from its own data; the ABI checks the proof's public inputs against them.
// Also checks the CumWorkBE little- to big-endian cum_work derivation and the production verifier
// seam MakeFoldVerifier. Requires the fold library (SPECIE_HAVE_FOLD). Run from the repo root.

#include "specie_fold.h"
#include "consensus/fold/cum_work.hpp"
#include "consensus/fold/fold_vk.hpp"
#include "consensus/fold/aggregate_verifier.hpp"
#include "consensus/consensus_constants.h"

#include <arith_uint256.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {
// specie_verify_aggregate return codes (prover/fold/specie-fold/src/abi.rs verify_aggregate_impl).
constexpr long kRcOk = 0;
constexpr long kRcBadVk = 2;
constexpr long kRcBadEncoding = 3;
constexpr long kRcProofRejected = 4;
constexpr long kRcUnbound = 5;

int g_fail = 0;
std::string g_pfx;
void Check(const char* name, int32_t got, long want) {
  const bool ok = got == want;
  std::printf("  %s%-18s rc=%d (want %ld) %s\n", g_pfx.c_str(), name, got, want, ok ? "PASS" : "FAIL");
  if (!ok)
    ++g_fail;
}

std::string Slurp(const char* path) {
  std::ifstream f(path);
  if (!f) {
    std::fprintf(stderr, "FAIL: cannot open %s (run from repo root)\n", path);
    std::exit(2);
  }
  std::stringstream ss;
  ss << f.rdbuf();
  return ss.str();
}
std::vector<uint8_t> ReadFile(const char* path) {
  std::ifstream f(path, std::ios::binary);
  if (!f) {
    std::fprintf(stderr, "FAIL: cannot open %s\n", path);
    std::exit(2);
  }
  std::stringstream ss;
  ss << f.rdbuf();
  const std::string s = ss.str();
  return std::vector<uint8_t>(s.begin(), s.end());
}
std::string StrField(const std::string& js, const std::string& key, int n = 0) {
  size_t pos = 0;
  for (int i = 0; i <= n; ++i) {
    pos = js.find("\"" + key + "\"", i == 0 ? 0 : pos + 1);
    if (pos == std::string::npos) {
      std::fprintf(stderr, "FAIL: %s#%d missing\n", key.c_str(), n);
      std::exit(2);
    }
  }
  const size_t q1 = js.find('"', js.find(':', pos) + 1);
  const size_t q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
long IntField(const std::string& js, const std::string& key, int n = 0) {
  size_t pos = 0;
  for (int i = 0; i <= n; ++i) {
    pos = js.find("\"" + key + "\"", i == 0 ? 0 : pos + 1);
    if (pos == std::string::npos) {
      std::fprintf(stderr, "FAIL: %s#%d missing\n", key.c_str(), n);
      std::exit(2);
    }
  }
  return std::strtol(js.c_str() + js.find(':', pos) + 1, nullptr, 10);
}
std::vector<uint8_t> FromHex(const std::string& h) {
  std::vector<uint8_t> b(h.size() / 2);
  for (size_t i = 0; i < b.size(); ++i)
    b[i] = (uint8_t)std::stoi(h.substr(2 * i, 2), nullptr, 16);
  return b;
}

int32_t Verify(const std::vector<uint8_t>& vk,
               const std::vector<uint8_t>& hdr,
               uint64_t height,
               const std::vector<uint8_t>& cw,
               const std::vector<uint8_t>& groot,
               const std::vector<uint8_t>& gid,
               const std::vector<uint8_t>& agg) {
  return specie_verify_aggregate(vk.data(),
                                 vk.size(),
                                 hdr.data(),
                                 height,
                                 cw.data(),
                                 groot.data(),
                                 gid.data(),
                                 agg.data(),
                                 agg.size());
}
}

// Runs the full verify battery over one fixture directory at one ring depth with its embedded VK.
int RunFixture(const char* pfx,
               const char* vectors_path,
               const char* vk_path,
               const char* agg_path,
               uint32_t ring_depth,
               const uint8_t* emb_vk,
               size_t emb_vk_len,
               bool check_cw_derive,
               long cw_magic) {
  g_pfx = pfx;
  const std::string js = Slurp(vectors_path);
  const std::vector<uint8_t> vk = ReadFile(vk_path);
  const std::vector<uint8_t> agg = ReadFile(agg_path);

  const std::vector<uint8_t> hdr = FromHex(StrField(js, "header_hex"));
  const uint64_t height = (uint64_t)IntField(js, "height");
  const std::vector<uint8_t> cw = FromHex(StrField(js, "cum_work_be_hex"));
  const std::vector<uint8_t> groot = FromHex(StrField(js, "genesis_root_hex"));
  const std::vector<uint8_t> gid = FromHex(StrField(js, "genesis_id_hex"));
  const long flip = IntField(js, "flip_offset");

  const long rc_valid = kRcOk;
  const long rc_flip_agg = kRcProofRejected;
  const long rc_wrong_sr = kRcUnbound;
  const long rc_wrong_h = kRcUnbound;
  const long rc_trunc_vk = kRcBadVk;
  const long rc_bad_magic = kRcBadEncoding;

  const int fail_before = g_fail;
  std::printf("== fold_aggregate_kat [%s]: specie_verify_aggregate over %s ==\n", pfx, vectors_path);

  {
    const char* names[] = {"valid", "flipped_agg_byte", "wrong_stateroot", "wrong_height", "truncated_vk", "bad_magic"};
    const long want[] = {rc_valid, rc_flip_agg, rc_wrong_sr, rc_wrong_h, rc_trunc_vk, rc_bad_magic};
    for (int i = 0; i < 6; ++i) {
      const bool same = StrField(js, "name", i) == names[i] && IntField(js, "rc", i) == want[i];
      std::printf("  %sfixture case %-16s %s\n", g_pfx.c_str(), names[i], same ? "PASS" : "FAIL (name or rc differs)");
      if (!same)
        ++g_fail;
    }
  }

  {
    using namespace specie::consensus::fold;
    const bool vk_eq = FoldVkDigestHex(emb_vk, emb_vk_len) == StrField(js, "vk_sha256");
    std::printf("  %s%-18s %s\n", g_pfx.c_str(), "vk==fixture", vk_eq ? "PASS" : "FAIL");
    if (!vk_eq)
      ++g_fail;
    const std::vector<uint8_t> vk_embedded(emb_vk, emb_vk + emb_vk_len);
    Check("valid(embedded_vk)", Verify(vk_embedded, hdr, height, cw, groot, gid, agg), rc_valid);
  }

  if (check_cw_derive) {
    const std::array<uint8_t, 32> derived = specie::consensus::fold::CumWorkBE(arith_uint256(cw_magic));
    const bool bytes_match = std::equal(derived.begin(), derived.end(), cw.begin());
    std::printf("  %s%-18s %s\n", g_pfx.c_str(), "cum_work_be(magic)", bytes_match ? "PASS" : "FAIL");
    if (!bytes_match)
      ++g_fail;
    const std::vector<uint8_t> cw_derived(derived.begin(), derived.end());
    Check("valid(derived_cw)", Verify(vk, hdr, height, cw_derived, groot, gid, agg), rc_valid);
  }

  Check("valid", Verify(vk, hdr, height, cw, groot, gid, agg), rc_valid);

  {
    auto a = agg;
    a[(size_t)flip] ^= 1;
    Check("flipped_agg_byte", Verify(vk, hdr, height, cw, groot, gid, a), rc_flip_agg);
  }

  {
    auto h = hdr;
    h[80] ^= 1;
    Check("wrong_stateroot", Verify(vk, h, height, cw, groot, gid, agg), rc_wrong_sr);
  }

  Check("wrong_height", Verify(vk, hdr, height + 1, cw, groot, gid, agg), rc_wrong_h);
  Check("height_minus_one", Verify(vk, hdr, height - 1, cw, groot, gid, agg), kRcUnbound);

  {
    namespace C = specie::consensus;
    static_assert(C::HEADER_BYTES == 292, "header layout changed: update the tamper list");
    const struct {
      const char* name;
      size_t off;
    } fields[] = {{"hdr nVersion", C::OFF_N_VERSION},
                  {"hdr prevhash", C::OFF_HASH_PREV_BLOCK},
                  {"hdr payloadRoot", C::OFF_PAYLOAD_ROOT},
                  {"hdr nTime", C::OFF_N_TIME},
                  {"hdr nBits", C::OFF_N_BITS},
                  {"hdr nNonce", C::OFF_N_NONCE},
                  {"hdr rulesVersion", C::OFF_RULES_VERSION},
                  {"hdr extraNonce", C::OFF_EXTRA_NONCE},
                  {"hdr ringRoot", C::OFF_RING_ROOT},
                  {"hdr executionRoot", C::OFF_EXECUTION_ROOT},
                  {"hdr bridgeRoot", C::OFF_BRIDGE_ROOT},
                  {"hdr baseFee", C::OFF_BASE_FEE}};
    for (const auto& f : fields) {
      auto h = hdr;
      h[f.off] ^= 1;
      Check(f.name, Verify(vk, h, height, cw, groot, gid, agg), kRcUnbound);
    }
  }
  {
    auto c = cw;
    c[31] ^= 1;
    Check("wrong_cum_work", Verify(vk, hdr, height, c, groot, gid, agg), kRcUnbound);
  }
  {
    auto g = groot;
    g[0] ^= 1;
    Check("wrong_genesis_root", Verify(vk, hdr, height, cw, g, gid, agg), kRcUnbound);
  }
  {
    auto g = gid;
    g[0] ^= 1;
    Check("wrong_genesis_id", Verify(vk, hdr, height, cw, groot, g, agg), kRcUnbound);
  }

  {
    std::vector<uint8_t> v(vk.begin(), vk.begin() + vk.size() / 2);
    Check("truncated_vk", Verify(v, hdr, height, cw, groot, gid, agg), rc_trunc_vk);
  }

  {
    auto a = agg;
    a[0] ^= 1;
    Check("bad_magic", Verify(vk, hdr, height, cw, groot, gid, a), rc_bad_magic);
  }

  {
    auto a = agg;
    a.push_back(0);
    Check("padded_agg", Verify(vk, hdr, height, cw, groot, gid, a), 3);
  }

  {
    auto a = agg;
    const uint32_t limb = static_cast<uint32_t>(a[5]) | (static_cast<uint32_t>(a[6]) << 8) |
                          (static_cast<uint32_t>(a[7]) << 16) | (static_cast<uint32_t>(a[8]) << 24);
    const uint32_t vp = limb + 0x7F000001u;
    a[5] = static_cast<uint8_t>(vp & 0xFFu);
    a[6] = static_cast<uint8_t>((vp >> 8) & 0xFFu);
    a[7] = static_cast<uint8_t>((vp >> 16) & 0xFFu);
    a[8] = static_cast<uint8_t>((vp >> 24) & 0xFFu);
    Check("non_canonical_agg_field", Verify(vk, hdr, height, cw, groot, gid, a), 3);
  }

  {
    auto v = specie::consensus::fold::MakeFoldVerifier(ring_depth);
    std::span<const uint8_t> H(hdr), CW(cw), GR(groot), GID(gid), A(agg);
    Check("foldverifier_valid", v->Verify(1, H, height, CW, GR, GID, A), rc_valid);
    Check("foldverifier_wrong_h", v->Verify(1, H, height + 1, CW, GR, GID, A), rc_wrong_h);
    Check("foldverifier_no_vk", v->Verify(999, H, height, CW, GR, GID, A), specie::consensus::fold::VK_UNAVAILABLE);
    const long bad = specie::consensus::fold::MALFORMED_INPUT;
    Check("foldverifier_short_hdr", v->Verify(1, H.first(H.size() - 1), height, CW, GR, GID, A), bad);
    Check("foldverifier_short_cw", v->Verify(1, H, height, CW.first(31), GR, GID, A), bad);
    Check("foldverifier_short_groot", v->Verify(1, H, height, CW, GR.first(47), GID, A), bad);
    Check("foldverifier_short_gid", v->Verify(1, H, height, CW, GR, GID.first(31), A), bad);
  }
  return g_fail - fail_before;
}

int main() {
  namespace F = specie::consensus::fold;

  std::printf("  %-18s %s\n", "vk_digest_selfcheck", F::CheckFoldVkDigest() ? "PASS" : "FAIL");
  if (!F::CheckFoldVkDigest())
    ++g_fail;

  RunFixture("mainnet ",
             "conformance/mainnet/aggregate_kats/vectors.json",
             "conformance/mainnet/aggregate_kats/vk.bin",
             "conformance/mainnet/aggregate_kats/aggregate.bin",
             F::RING_DEPTH_MAINNET,
             F::FOLD_VK,
             F::FOLD_VK_LEN,
             true,
             4);

  if (F::FOLD_VK_REGTEST_LEN > 0) {
    RunFixture("regtest ",
               "conformance/regtest/aggregate_kats/vectors.json",
               "conformance/regtest/aggregate_kats/vk.bin",
               "conformance/regtest/aggregate_kats/aggregate.bin",
               F::RING_DEPTH_REGTEST,
               F::FOLD_VK_REGTEST,
               F::FOLD_VK_REGTEST_LEN,
               false,
               0);
  } else {
    std::printf("  regtest fold_aggregate_kat: SKIP (no regtest VK embedded in this build)\n");
  }

  std::printf("%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
