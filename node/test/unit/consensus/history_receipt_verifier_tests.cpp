// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the CheckHistoryReceipt wrapper that runs before the history receipt verifier ABI. A
// mock verifier covers the contract the wrapper enforces: exact header lengths and field
// sizes, non-empty verification key and aggregate proof, path length bound and canonical
// words, per-limb little-endian packing, return code passthrough, and out_id exposed only on
// rc 0. Real cryptographic acceptance is tested separately.

#include <consensus/fold/history_receipt_verifier.hpp>
#include <consensus/consensus_constants.h>
#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <span>
#include <string>
#include <vector>

using specie::consensus::fold::CheckHistoryReceipt;
using specie::consensus::fold::HistoryReceiptVerifier;
using specie::consensus::fold::NullHistoryReceiptVerifier;
using specie::consensus::fold::VERIFIER_UNAVAILABLE;
using specie_core::W12;

namespace {

struct Mock final : HistoryReceiptVerifier {
  int32_t rc{0};
  std::array<uint8_t, 32> out_to_write{};
  int calls{0};
  size_t tip_len{0}, claim_len{0}, path_len_seen{0};
  uint64_t height_seen{0}, claim_height_seen{0};
  std::vector<uint8_t> vk_seen, tip_seen, cw_seen, gr_seen, gid_seen, agg_seen, claim_seen;
  std::vector<uint8_t> path_words_seen;
  int32_t Verify(std::span<const uint8_t> vk,
                 std::span<const uint8_t> tip_header,
                 uint64_t height,
                 std::span<const uint8_t> cum_work_be,
                 std::span<const uint8_t> genesis_root48,
                 std::span<const uint8_t> genesis_id32,
                 std::span<const uint8_t> agg,
                 uint64_t claim_height,
                 std::span<const uint8_t> claim_header,
                 std::span<const uint8_t> path_words,
                 size_t path_len,
                 uint8_t out_id32[32]) override {
    ++calls;
    tip_len = tip_header.size();
    claim_len = claim_header.size();
    path_len_seen = path_len;
    height_seen = height;
    claim_height_seen = claim_height;
    vk_seen.assign(vk.begin(), vk.end());
    tip_seen.assign(tip_header.begin(), tip_header.end());
    cw_seen.assign(cum_work_be.begin(), cum_work_be.end());
    gr_seen.assign(genesis_root48.begin(), genesis_root48.end());
    gid_seen.assign(genesis_id32.begin(), genesis_id32.end());
    agg_seen.assign(agg.begin(), agg.end());
    claim_seen.assign(claim_header.begin(), claim_header.end());
    path_words_seen.assign(path_words.begin(), path_words.end());
    std::memcpy(out_id32, out_to_write.data(), 32);
    return rc;
  }
};

const size_t H = static_cast<size_t>(specie::consensus::HEADER_BYTES);
std::vector<uint8_t> Hdr(size_t n = 0) {
  return std::vector<uint8_t>(n ? n : H, 0xAB);
}
std::vector<uint8_t> Bytes(size_t n, uint8_t v) {
  return std::vector<uint8_t>(n, v);
}
std::span<const uint8_t> S(const std::vector<uint8_t>& v) {
  return std::span<const uint8_t>(v.data(), v.size());
}

W12 Word(uint32_t limb0) {
  W12 w{};
  w[0] = limb0;
  for (int i = 1; i < 12; ++i)
    w[i] = 7u * i;
  return w;
}

}

BOOST_AUTO_TEST_SUITE(history_receipt_verifier)

BOOST_AUTO_TEST_CASE(valid_inputs_pass_through_and_expose_out_id_on_success) {
  Mock m;
  m.rc = 0;
  m.out_to_write.fill(0x5e);
  // Every argument is distinct so a swapped or dropped argument shows up.
  const auto vk = Bytes(100, 1), tip = Bytes(H, 0xA1), cw = Bytes(32, 2), gr = Bytes(48, 3), gid = Bytes(32, 4),
             agg = Bytes(200, 5), claim = Bytes(H, 0xC1);
  const std::vector<W12> path = {Word(0x01020304), Word(0x11223344)};
  uint8_t out[32];
  std::memset(out, 0x11, 32);

  const int32_t rc = CheckHistoryReceipt(m, S(vk), S(tip), 90, S(cw), S(gr), S(gid), S(agg), 5, S(claim), path, out);
  BOOST_CHECK_EQUAL(rc, 0);
  BOOST_CHECK_EQUAL(m.calls, 1);
  BOOST_CHECK_EQUAL(m.tip_len, H);
  BOOST_CHECK_EQUAL(m.claim_len, H);
  BOOST_CHECK_EQUAL(m.height_seen, 90u);
  BOOST_CHECK_EQUAL(m.claim_height_seen, 5u);
  BOOST_CHECK(m.vk_seen == vk);
  BOOST_CHECK(m.tip_seen == tip);
  BOOST_CHECK(m.cw_seen == cw);
  BOOST_CHECK(m.gr_seen == gr);
  BOOST_CHECK(m.gid_seen == gid);
  BOOST_CHECK(m.agg_seen == agg);
  BOOST_CHECK(m.claim_seen == claim);
  BOOST_CHECK_EQUAL(m.path_len_seen, 2u);
  BOOST_REQUIRE_EQUAL(m.path_words_seen.size(), 2u * 48);
  for (size_t wi = 0; wi < path.size(); ++wi)
    for (int li = 0; li < 12; ++li) {
      const uint32_t limb = path[wi][li];
      for (int b = 0; b < 4; ++b)
        BOOST_CHECK_EQUAL(m.path_words_seen[wi * 48 + li * 4 + b], static_cast<uint8_t>(limb >> (8 * b)));
    }
  for (int i = 0; i < 32; ++i)
    BOOST_CHECK_EQUAL(out[i], 0x5e);
}

BOOST_AUTO_TEST_CASE(failure_rc_passes_through_and_leaves_out_id_untouched) {
  Mock m;
  m.rc = 9;
  m.out_to_write.fill(0x77);
  const auto vk = Bytes(100, 1), tip = Hdr(), cw = Bytes(32, 2), gr = Bytes(48, 3), gid = Bytes(32, 4),
             agg = Bytes(200, 5), claim = Hdr();
  uint8_t out[32];
  std::memset(out, 0x11, 32);
  const int32_t rc =
      CheckHistoryReceipt(m, S(vk), S(tip), 90, S(cw), S(gr), S(gid), S(agg), 5, S(claim), {Word(1)}, out);
  BOOST_CHECK_EQUAL(rc, 9);
  BOOST_CHECK_EQUAL(m.calls, 1);
  for (int i = 0; i < 32; ++i)
    BOOST_CHECK_EQUAL(out[i], 0x11);
}

BOOST_AUTO_TEST_CASE(pre_abi_violations_are_refused_before_the_pointer_boundary) {
  auto run = [&](const std::vector<uint8_t>& tip,
                 const std::vector<uint8_t>& claim,
                 const std::vector<uint8_t>& vkk,
                 const std::vector<uint8_t>& aggg,
                 const std::vector<uint8_t>& cw,
                 const std::vector<uint8_t>& gr,
                 const std::vector<uint8_t>& gid,
                 const std::vector<W12>& path) {
    Mock m;
    m.rc = 0;
    m.out_to_write.fill(0x5e);
    uint8_t out[32];
    std::memset(out, 0x11, 32);
    const int32_t rc =
        CheckHistoryReceipt(m, S(vkk), S(tip), 90, S(cw), S(gr), S(gid), S(aggg), 5, S(claim), path, out);
    BOOST_CHECK_EQUAL(rc, 1);
    BOOST_CHECK_EQUAL(m.calls, 0);
    for (int i = 0; i < 32; ++i)
      BOOST_CHECK_EQUAL(out[i], 0x11);
  };
  const auto vk = Bytes(100, 1), agg = Bytes(200, 5), cw = Bytes(32, 2), gr = Bytes(48, 3), gid = Bytes(32, 4);
  const std::vector<W12> p = {Word(1)};
  run(Hdr(H - 1), Hdr(), vk, agg, cw, gr, gid, p);
  run(Hdr(H + 1), Hdr(), vk, agg, cw, gr, gid, p);
  run(Hdr(), Hdr(H - 1), vk, agg, cw, gr, gid, p);
  run(Hdr(), Hdr(H + 1), vk, agg, cw, gr, gid, p);
  run(Hdr(), Hdr(), {}, agg, cw, gr, gid, p);
  run(Hdr(), Hdr(), vk, {}, cw, gr, gid, p);
  run(Hdr(), Hdr(), vk, agg, Bytes(31, 2), gr, gid, p);
  run(Hdr(), Hdr(), vk, agg, Bytes(33, 2), gr, gid, p);
  run(Hdr(), Hdr(), vk, agg, cw, Bytes(47, 3), gid, p);
  run(Hdr(), Hdr(), vk, agg, cw, Bytes(49, 3), gid, p);
  run(Hdr(), Hdr(), vk, agg, cw, gr, Bytes(31, 4), p);
  run(Hdr(), Hdr(), vk, agg, cw, gr, Bytes(33, 4), p);
  run(Hdr(), Hdr(), vk, agg, cw, gr, gid, std::vector<W12>(static_cast<size_t>(specie_core::HIST_PEAKS) + 1, Word(1)));
}

BOOST_AUTO_TEST_CASE(non_canonical_path_limb_is_path_shape_rc8) {
  const auto vk = Bytes(100, 1), tip = Hdr(), cw = Bytes(32, 2), gr = Bytes(48, 3), gid = Bytes(32, 4),
             agg = Bytes(200, 5), claim = Hdr();
  W12 bad{};
  bad[0] = specie_core::KB::P;
  Mock m;
  m.rc = 0;
  m.out_to_write.fill(0x5e);
  uint8_t out[32];
  std::memset(out, 0x11, 32);
  const int32_t rc = CheckHistoryReceipt(m, S(vk), S(tip), 90, S(cw), S(gr), S(gid), S(agg), 5, S(claim), {bad}, out);
  BOOST_CHECK_EQUAL(rc, 8);
  BOOST_CHECK_EQUAL(m.calls, 0);
  for (int i = 0; i < 32; ++i)
    BOOST_CHECK_EQUAL(out[i], 0x11);
}

BOOST_AUTO_TEST_CASE(null_output_pointer_is_refused_before_the_verifier) {
  Mock m;
  m.rc = 0;
  const auto vk = Bytes(100, 1), tip = Hdr(), cw = Bytes(32, 2), gr = Bytes(48, 3), gid = Bytes(32, 4),
             agg = Bytes(200, 5), claim = Hdr();
  const int32_t rc =
      CheckHistoryReceipt(m, S(vk), S(tip), 90, S(cw), S(gr), S(gid), S(agg), 5, S(claim), {Word(1)}, nullptr);
  BOOST_CHECK_EQUAL(rc, 1);
  BOOST_CHECK_EQUAL(m.calls, 0);
}

BOOST_AUTO_TEST_CASE(empty_path_is_valid_and_reaches_the_abi) {
  Mock m;
  m.rc = 0;
  const auto vk = Bytes(100, 1), tip = Hdr(), cw = Bytes(32, 2), gr = Bytes(48, 3), gid = Bytes(32, 4),
             agg = Bytes(200, 5), claim = Hdr();
  uint8_t out[32]{};
  const int32_t rc = CheckHistoryReceipt(m, S(vk), S(tip), 90, S(cw), S(gr), S(gid), S(agg), 0, S(claim), {}, out);
  BOOST_CHECK_EQUAL(rc, 0);
  BOOST_CHECK_EQUAL(m.calls, 1);
  BOOST_CHECK_EQUAL(m.path_len_seen, 0u);
}

BOOST_AUTO_TEST_CASE(path_of_exactly_hist_peaks_reaches_the_abi) {
  Mock m;
  m.rc = 0;
  const auto vk = Bytes(100, 1), tip = Hdr(), cw = Bytes(32, 2), gr = Bytes(48, 3), gid = Bytes(32, 4),
             agg = Bytes(200, 5), claim = Hdr();
  const size_t n = static_cast<size_t>(specie_core::HIST_PEAKS);
  std::vector<W12> path;
  for (size_t i = 0; i < n; ++i)
    path.push_back(Word(static_cast<uint32_t>(i + 1)));
  uint8_t out[32]{};
  const int32_t rc = CheckHistoryReceipt(m, S(vk), S(tip), 90, S(cw), S(gr), S(gid), S(agg), 5, S(claim), path, out);
  BOOST_CHECK_EQUAL(rc, 0);
  BOOST_CHECK_EQUAL(m.calls, 1);
  BOOST_CHECK_EQUAL(m.path_len_seen, n);
  BOOST_CHECK_EQUAL(m.path_words_seen.size(), n * 48);
}

BOOST_AUTO_TEST_CASE(null_verifier_fails_closed) {
  NullHistoryReceiptVerifier nullv;
  const auto vk = Bytes(100, 1), tip = Hdr(), cw = Bytes(32, 2), gr = Bytes(48, 3), gid = Bytes(32, 4),
             agg = Bytes(200, 5), claim = Hdr();
  uint8_t out[32]{};
  const int32_t rc =
      CheckHistoryReceipt(nullv, S(vk), S(tip), 90, S(cw), S(gr), S(gid), S(agg), 5, S(claim), {Word(1)}, out);
  BOOST_CHECK_EQUAL(rc, VERIFIER_UNAVAILABLE);
  BOOST_CHECK_LT(rc, 0);
}

BOOST_AUTO_TEST_CASE(out_id32_is_raw_internal_order_block_id) {
  std::array<uint8_t, 32> raw{};
  for (int i = 0; i < 32; ++i)
    raw[i] = static_cast<uint8_t>(i);

  Mock m;
  m.rc = 0;
  std::copy(raw.begin(), raw.end(), m.out_to_write.begin());
  const auto vk = Bytes(100, 1), tip = Hdr(), cw = Bytes(32, 2), gr = Bytes(48, 3), gid = Bytes(32, 4),
             agg = Bytes(200, 5), claim = Hdr();
  uint8_t out[32];
  std::memset(out, 0xEE, 32);
  const int32_t rc =
      CheckHistoryReceipt(m, S(vk), S(tip), 90, S(cw), S(gr), S(gid), S(agg), 5, S(claim), {Word(1)}, out);
  BOOST_REQUIRE_EQUAL(rc, 0);

  for (int i = 0; i < 32; ++i)
    BOOST_CHECK_EQUAL(out[i], raw[i]);

  static const char* Hx = "0123456789abcdef";
  auto to_hex = [](const uint8_t* p, bool reversed) {
    std::string s;
    s.reserve(64);
    for (int k = 0; k < 32; ++k) {
      const uint8_t b = p[reversed ? 31 - k : k];
      s.push_back(Hx[b >> 4]);
      s.push_back(Hx[b & 0xf]);
    }
    return s;
  };

  uint256 u;
  std::memcpy(u.begin(), out, 32);
  const std::string display = u.GetHex();
  BOOST_CHECK_EQUAL(display, to_hex(out, true));

  const auto back = uint256::FromHex(display);
  BOOST_REQUIRE(back.has_value());
  for (int i = 0; i < 32; ++i)
    BOOST_CHECK_EQUAL(back->begin()[i], out[i]);

  BOOST_CHECK(to_hex(out, false) != display);
}

BOOST_AUTO_TEST_SUITE_END()
