// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Known-answer test for the node's native release accept gate.
//
// Links the fold verifier library and calls its C ABI, specie_accept_batch_release_stateless, over
// node/test/fixtures/release_accept.json. Each vector supplies the release statement, the proof
// witness, and the registered root-of-trust words (vk commitment, burn contract, anchor); the
// returned verdict code must match the pinned one (accepted, malformed, param mismatch, proof or
// vk rejected, pi unbound, amount range, below floor, amount limit exceeded).
// Unlike the relay pre-screen, this gate checks H(vk) against the registered commitment and the
// parameter bindings, so a fabricated release cannot pass. Also round-trips the FRI-mode setter.
// Run from the repo root; it needs the fold library (SPECIE_HAVE_FOLD).

#include "specie_fold.h"
#include <consensus/fold/release_verifier.hpp>
#include <tx/release_batch.hpp>

#include <univalue.h>

#include <cstdint>
#include <cstdio>
#include <map>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {
int g_fail = 0;

// specie_accept_batch_release_stateless verdict codes (prover/fold/specie-fold/src/screen.rs).
constexpr int kFoldable = 0;
constexpr int kMalformed = 1;
constexpr int kParamMismatch = 3;
constexpr int kProofOrVkRejected = 4;
constexpr int kPiUnbound = 5;
constexpr int kAmountRange = 6;
constexpr int kBelowFloor = 7;
constexpr int kAmountLimitExceeded = 9;

constexpr size_t kRecLen = 156;
constexpr size_t kOffGross = 48;
constexpr size_t kOffNf = 104;

void Expect(const char* name, int32_t got, int want) {
  const bool ok = got == want;
  std::printf("  %-36s code=%d (want %d) %s\n", name, got, want, ok ? "PASS" : "FAIL");
  if (!ok)
    ++g_fail;
}

std::vector<uint8_t> FromHex(const std::string& h) {
  std::vector<uint8_t> v;
  v.reserve(h.size() / 2);
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    v.push_back((uint8_t)std::stoi(h.substr(i, 2), nullptr, 16));
  return v;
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
}

int main() {
  std::string fri_err;
  if (!specie::consensus::fold::SelectAndAssertReleaseFriMode(0, fri_err)) {
    std::fprintf(stderr, "FAIL: SelectAndAssertReleaseFriMode(0): %s\n", fri_err.c_str());
    return 2;
  }
  if (specie_fold_set_fri_mode(0) != 0) {
    std::fprintf(stderr, "FAIL: idempotent specie_fold_set_fri_mode(0) returned non-zero\n");
    return 2;
  }
  if (specie_fold_set_fri_mode(1) == 0) {
    std::fprintf(stderr, "FAIL: conflicting specie_fold_set_fri_mode(1) returned 0 after prod mode was frozen\n");
    return 2;
  }
  if (specie_fold_active_fri_mode() != 0) {
    std::fprintf(stderr, "FAIL: set_fri_mode(1) overwrote an already-selected prod mode\n");
    return 2;
  }
  if (specie::consensus::fold::SelectAndAssertReleaseFriMode(1, fri_err)) {
    std::fprintf(stderr, "FAIL: SelectAndAssertReleaseFriMode(1) succeeded after mode was frozen to 0\n");
    return 2;
  }
  std::string pin_err;
  if (!specie::consensus::fold::CheckReleaseProfilePin(pin_err)) {
    std::fprintf(stderr, "FAIL: CheckReleaseProfilePin: %s\n", pin_err.c_str());
    return 2;
  }
  std::printf("== fri-mode write-once & release profile pin verified ==\n");

  UniValue j;
  if (!j.read(Slurp("node/test/fixtures/release_accept.json"))) {
    std::fprintf(stderr, "FAIL: cannot parse release_accept.json\n");
    return 2;
  }
  const UniValue& vecs = j["vectors"];
  if (!vecs.isArray() || vecs.empty()) {
    std::fprintf(stderr, "FAIL: no vectors\n");
    return 2;
  }

  std::printf("== release_accept_kat: specie_accept_batch_release_stateless over %zu prod-FRI vectors ==\n",
              vecs.size());
  const std::map<std::string, int> pinned = {{"foldable", kFoldable},
                                             {"foldable_multi_b3", kFoldable},
                                             {"malformed", kMalformed},
                                             {"padded_proof", kMalformed},
                                             {"non_canonical_proof_field", kMalformed},
                                             {"param_mismatch", kParamMismatch},
                                             {"proof_or_vk_rejected", kProofOrVkRejected},
                                             {"pi_unbound", kPiUnbound},
                                             {"amount_range", kAmountRange},
                                             {"below_floor", kBelowFloor},
                                             {"amount_limit_exceeded", kAmountLimitExceeded}};
  const size_t kBasePinnedCount = 9;
  size_t seen = 0;
  bool checked_tampers = false;
  bool checked_relbatch_roundtrip = false;
  for (size_t i = 0; i < vecs.size(); ++i) {
    const UniValue& v = vecs[i];
    const std::string name = v["name"].get_str();
    const auto pin = pinned.find(name);
    if (pin == pinned.end()) {
      std::fprintf(stderr, "FAIL: vector %s has no pinned verdict in this test\n", name.c_str());
      ++g_fail;
      continue;
    }
    ++seen;
    const int want = pin->second;
    if (v["expected_code"].getInt<int>() != want) {
      std::fprintf(stderr,
                   "FAIL: %s records expected_code %d, the pinned verdict is %d\n",
                   name.c_str(),
                   v["expected_code"].getInt<int>(),
                   want);
      ++g_fail;
    }
    const uint64_t height = v["height"].getInt<uint64_t>();
    const uint32_t b_cnt = static_cast<uint32_t>(v["b_cnt"].getInt<uint64_t>());

    const auto releases_bytes = FromHex(v["releases_bytes"].get_str());
    const auto params = FromHex(v["param_words"].get_str());
    const auto reg_vk = FromHex(v["reg_vk_commit"].get_str());
    const auto reg_burn = FromHex(v["reg_burn_contract"].get_str());
    const auto reg_anch = FromHex(v["reg_anchor"].get_str());
    const auto proof = FromHex(v["proof_bytes"].get_str());
    const auto vk = FromHex(v["vk_bytes"].get_str());

    const int32_t got = specie_accept_batch_release_stateless(3u,
                                                              height,
                                                              releases_bytes.data(),
                                                              releases_bytes.size(),
                                                              proof.data(),
                                                              proof.size(),
                                                              vk.data(),
                                                              vk.size(),
                                                              params.data(),
                                                              reg_vk.data(),
                                                              reg_burn.data(),
                                                              reg_anch.data());

    auto call = [&](const std::vector<uint8_t>& rel,
                    const std::vector<uint8_t>& pr,
                    const std::vector<uint8_t>& pw,
                    const std::vector<uint8_t>& rv,
                    const std::vector<uint8_t>& rb,
                    const std::vector<uint8_t>& ra) {
      return specie_accept_batch_release_stateless(3u,
                                                   height,
                                                   rel.data(),
                                                   rel.size(),
                                                   pr.data(),
                                                   pr.size(),
                                                   vk.data(),
                                                   vk.size(),
                                                   pw.data(),
                                                   rv.data(),
                                                   rb.data(),
                                                   ra.data());
    };
    if (name == "foldable" && got == kFoldable) {
      checked_tampers = true;
      {
        auto pr = proof;
        pr[pr.size() / 2] ^= 1;
        Expect("foldable: proof byte flipped",
               call(releases_bytes, pr, params, reg_vk, reg_burn, reg_anch),
               kProofOrVkRejected);
      }
      {
        auto pr = proof;
        pr.push_back(0);
        Expect("foldable: padded proof byte", call(releases_bytes, pr, params, reg_vk, reg_burn, reg_anch), kMalformed);
      }
      {
        auto pr = proof;
        const uint32_t limb = static_cast<uint32_t>(pr[0]) | (static_cast<uint32_t>(pr[1]) << 8) |
                              (static_cast<uint32_t>(pr[2]) << 16) | (static_cast<uint32_t>(pr[3]) << 24);
        const uint32_t vp = limb + 0x7F000001u;
        pr[0] = static_cast<uint8_t>(vp & 0xFFu);
        pr[1] = static_cast<uint8_t>((vp >> 8) & 0xFFu);
        pr[2] = static_cast<uint8_t>((vp >> 16) & 0xFFu);
        pr[3] = static_cast<uint8_t>((vp >> 24) & 0xFFu);
        Expect("foldable: non-canonical v+p proof limb",
               call(releases_bytes, pr, params, reg_vk, reg_burn, reg_anch),
               kMalformed);
      }
      {
        auto rel = releases_bytes;
        rel[4 + kOffNf] ^= 1;
        Expect("foldable: nf changed", call(rel, proof, params, reg_vk, reg_burn, reg_anch), kPiUnbound);
      }
      {
        auto rel = releases_bytes;
        rel[4 + kOffGross] ^= 1;
        Expect("foldable: gross changed", call(rel, proof, params, reg_vk, reg_burn, reg_anch), kPiUnbound);
      }
      {
        auto rel = releases_bytes;
        rel[4] ^= 1;
        Expect("foldable: chain_id changed", call(rel, proof, params, reg_vk, reg_burn, reg_anch), kParamMismatch);
      }
      {
        auto ra = reg_anch;
        ra[0] ^= 1;
        Expect("foldable: registered anchor changed",
               call(releases_bytes, proof, params, reg_vk, reg_burn, ra),
               kPiUnbound);
      }
      {
        auto rb = reg_burn;
        auto pw = params;
        rb[0] ^= 1;
        pw[specie::tx::pw::BURN_CONTRACT * 48] ^= 1;
        Expect("foldable: burn contract changed in params and registry (chain id no longer matches)",
               call(releases_bytes, proof, pw, reg_vk, rb, reg_anch),
               kParamMismatch);
      }
      {
        auto rel = releases_bytes;
        rel[0] = 0;
        rel[1] = rel[2] = rel[3] = 0;
        Expect("foldable: count 0", call(rel, proof, params, reg_vk, reg_burn, reg_anch), kMalformed);
      }
      {
        std::vector<uint8_t> rel(4 + kRecLen * 33);
        rel[0] = 33;
        for (size_t k = 0; k < 33; ++k)
          std::memcpy(rel.data() + 4 + k * kRecLen, releases_bytes.data() + 4, kRecLen);
        Expect("foldable: 33 records", call(rel, proof, params, reg_vk, reg_burn, reg_anch), kMalformed);
      }
      {
        auto rel = releases_bytes;
        rel.pop_back();
        Expect("foldable: records one byte short", call(rel, proof, params, reg_vk, reg_burn, reg_anch), kMalformed);
      }
      {
        auto rel = releases_bytes;
        rel[0] = 2;
        Expect("foldable: count 2 over one record", call(rel, proof, params, reg_vk, reg_burn, reg_anch), kMalformed);
      }
    }
    if (name == "foldable_multi_b3" && got == kFoldable && b_cnt >= 2) {
      auto rel = releases_bytes;
      std::vector<uint8_t> tmp(rel.begin() + 4, rel.begin() + 4 + kRecLen);
      std::memcpy(rel.data() + 4, rel.data() + 4 + kRecLen, kRecLen);
      std::memcpy(rel.data() + 4 + kRecLen, tmp.data(), kRecLen);
      Expect("foldable_multi_b3: records 0 and 1 swapped",
             call(rel, proof, params, reg_vk, reg_burn, reg_anch),
             kPiUnbound);
    }

    const bool ok = (got == want);
    std::printf("  %-24s (b_cnt=%u h=%llu) code=%d (want %d) %s\n",
                name.c_str(),
                b_cnt,
                static_cast<unsigned long long>(height),
                got,
                want,
                ok ? "PASS" : "FAIL");
    if (!ok)
      ++g_fail;

    if (name == "foldable_multi_b3" && ok && b_cnt >= 2 && releases_bytes.size() == 4 + size_t{156} * b_cnt) {
      specie::tx::ReleaseBatch batch;
      batch.records.resize(b_cnt);
      for (uint32_t k = 0; k < b_cnt; ++k) {
        const uint8_t* p = releases_bytes.data() + 4 + size_t{k} * 156;
        std::memcpy(batch.records[k].chain_id.data(), p, 48);
        uint64_t g = 0;
        for (int b = 0; b < 8; ++b)
          g |= static_cast<uint64_t>(p[48 + b]) << (8 * b);
        batch.records[k].gross = g;
        std::memcpy(batch.records[k].dest.data(), p + 56, 48);
        std::memcpy(batch.records[k].nf.data(), p + 104, 48);
      }
      batch.witness.b_cnt = b_cnt;
      batch.witness.proof = proof;
      batch.witness.vk = vk;
      for (size_t k = 0; k < specie::tx::pw::COUNT; ++k) {
        std::memcpy(batch.witness.params[k].data(), params.data() + k * 48, 48);
      }

      const auto relbatch_wire = specie::tx::SerializeUnplaced(batch);
      specie::tx::ReleaseBatch decoded;
      if (!specie::tx::DeserializeUnplaced(relbatch_wire, decoded) || decoded.records.size() != b_cnt) {
        std::fprintf(stderr, "FAIL: RELBATCH round-trip failed on %s\n", name.c_str());
        ++g_fail;
      } else {
        const auto unplaced_abi = specie::tx::EncodeAbiReleases(decoded.records);
        const int32_t rc_unplaced = specie_accept_batch_release_stateless(3u,
                                                                          height,
                                                                          unplaced_abi.data(),
                                                                          unplaced_abi.size(),
                                                                          decoded.witness.proof.data(),
                                                                          decoded.witness.proof.size(),
                                                                          decoded.witness.vk.data(),
                                                                          decoded.witness.vk.size(),
                                                                          params.data(),
                                                                          reg_vk.data(),
                                                                          reg_burn.data(),
                                                                          reg_anch.data());
        std::vector<specie::tx::BlockRelease> placed;
        placed.reserve(b_cnt);
        for (uint32_t k = 0; k < b_cnt; ++k) {
          specie::tx::BlockRelease r;
          r.chain_id = decoded.records[k].chain_id;
          r.gross = decoded.records[k].gross;
          r.dest = decoded.records[k].dest;
          r.nf = decoded.records[k].nf;
          r.index = 77u + k;
          placed.push_back(r);
        }
        const auto placed_abi = specie::tx::EncodePlacedAbiReleases(placed);
        const int32_t rc_placed = specie_accept_batch_release_stateless(3u,
                                                                        height,
                                                                        placed_abi.data(),
                                                                        placed_abi.size(),
                                                                        decoded.witness.proof.data(),
                                                                        decoded.witness.proof.size(),
                                                                        decoded.witness.vk.data(),
                                                                        decoded.witness.vk.size(),
                                                                        params.data(),
                                                                        reg_vk.data(),
                                                                        reg_burn.data(),
                                                                        reg_anch.data());

        const bool rt_ok = (rc_unplaced == 0 && rc_placed == 0);
        std::printf("  %-24s unplaced(idx=0)=%d placed(idx=77..%u)=%d %s\n",
                    "relbatch_idx_indep_b3",
                    rc_unplaced,
                    77u + b_cnt - 1,
                    rc_placed,
                    rt_ok ? "PASS" : "FAIL");
        if (!rt_ok)
          ++g_fail;

        auto fold_ver = specie::consensus::fold::MakeFoldReleaseVerifier();
        const std::vector<uint8_t> empty_bytes;
        const int32_t rc_empty_proof = fold_ver->VerifyBatch(3u,
                                                             height,
                                                             placed_abi,
                                                             empty_bytes,
                                                             decoded.witness.vk,
                                                             params,
                                                             reg_vk,
                                                             reg_burn,
                                                             reg_anch);
        const int32_t rc_empty_vk = fold_ver->VerifyBatch(3u,
                                                          height,
                                                          placed_abi,
                                                          decoded.witness.proof,
                                                          empty_bytes,
                                                          params,
                                                          reg_vk,
                                                          reg_burn,
                                                          reg_anch);
        const bool empty_ok = (rc_empty_proof == 1 && rc_empty_vk == 1);
        std::printf("  %-24s empty_proof=%d empty_vk=%d (want 1, 1) %s\n",
                    "fold_verifier_empty_pw",
                    rc_empty_proof,
                    rc_empty_vk,
                    empty_ok ? "PASS" : "FAIL");
        if (!empty_ok)
          ++g_fail;
        checked_relbatch_roundtrip = true;
      }
    }
  }
  if (seen != kBasePinnedCount && seen != pinned.size()) {
    std::fprintf(stderr,
                 "FAIL: %zu pinned vectors present (expected %zu or %zu)\n",
                 seen,
                 kBasePinnedCount,
                 pinned.size());
    ++g_fail;
  }
  if (!checked_tampers) {
    std::fprintf(stderr, "FAIL: the foldable vector did not verify, so its tamper cases did not run\n");
    ++g_fail;
  }
  if (!checked_relbatch_roundtrip) {
    std::fprintf(stderr, "FAIL: did not exercise foldable_multi_b3 RELBATCH cross-language check\n");
    ++g_fail;
  }

  std::printf(g_fail ? "== %d FAILED ==\n" : "== all vectors reproduce the pinned verdict ==\n", g_fail);
  return g_fail ? 1 : 0;
}
