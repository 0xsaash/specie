// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Drift guard: the wallet's compiled constants must equal conformance/consensus_constants.json,
// so constants come only from conformance. The test reads the pinned JSON at run time.

#include <cctype>
#include <cstdint>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

#include "test_util.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/fee_model.h"

#ifndef CONFORMANCE_JSON
#error "CONFORMANCE_JSON path must be defined by the build"
#endif

using namespace specie::wallet;

static bool json_int(const std::string& s, const std::string& key, int64_t& out) {
  std::string pat = "\"" + key + "\"";
  size_t p = s.find(pat);
  if (p == std::string::npos)
    return false;
  p = s.find(':', p + pat.size());
  if (p == std::string::npos)
    return false;
  p++;
  while (p < s.size() && (s[p] == ' ' || s[p] == '\t' || s[p] == '\n'))
    p++;
  bool neg = false;
  if (p < s.size() && (s[p] == '-' || s[p] == '+')) {
    neg = s[p] == '-';
    p++;
  }
  if (p >= s.size() || !std::isdigit((unsigned char)s[p]))
    return false;
  int64_t v = 0;
  while (p < s.size() && std::isdigit((unsigned char)s[p])) {
    v = v * 10 + (s[p] - '0');
    p++;
  }
  out = neg ? -v : v;
  return true;
}

static bool json_int_array(const std::string& s, const std::string& key, std::vector<int64_t>& out) {
  std::string pat = "\"" + key + "\"";
  size_t p = s.find(pat);
  if (p == std::string::npos)
    return false;
  p = s.find('[', p + pat.size());
  if (p == std::string::npos)
    return false;
  size_t end = s.find(']', p);
  if (end == std::string::npos)
    return false;
  out.clear();
  size_t q = p + 1;
  while (q < end) {
    while (q < end && !std::isdigit((unsigned char)s[q]) && s[q] != '-')
      q++;
    if (q >= end)
      break;
    bool neg = false;
    if (s[q] == '-') {
      neg = true;
      q++;
    }
    int64_t v = 0;
    bool any = false;
    while (q < end && std::isdigit((unsigned char)s[q])) {
      v = v * 10 + (s[q] - '0');
      q++;
      any = true;
    }
    if (any)
      out.push_back(neg ? -v : v);
  }
  return true;
}

static bool json_qnum(const std::string& s, const std::string& key, size_t& from, int64_t& out) {
  const std::string pat = "\"" + key + "\"";
  const size_t k = s.find(pat, from);
  if (k == std::string::npos)
    return false;
  const size_t c = s.find(':', k + pat.size());
  if (c == std::string::npos)
    return false;
  const size_t q1 = s.find('"', c + 1), q2 = (q1 == std::string::npos) ? q1 : s.find('"', q1 + 1);
  if (q1 == std::string::npos || q2 == std::string::npos)
    return false;
  out = std::strtoll(s.substr(q1 + 1, q2 - q1 - 1).c_str(), nullptr, 10);
  from = q2 + 1;
  return true;
}

int main() {
  std::ifstream f(CONFORMANCE_JSON);
  CHECK_MSG(f.good(), "conformance JSON readable at " CONFORMANCE_JSON);
  std::stringstream ss;
  ss << f.rdbuf();
  std::string j = ss.str();

  auto expect = [&](const std::string& key, int64_t want) {
    int64_t got = 0;
    bool ok = json_int(j, key, got);
    CHECK_MSG(ok, key.c_str());
    if (ok)
      CHECK_MSG(got == want, key.c_str());
  };

  expect("units_per_coin", UNITS_PER_COIN);
  expect("a_max", A_MAX);
  expect("f_fee_units", F_FEE_UNITS);
  expect("floor_units", FLOOR_UNITS);
  expect("min_lock_amount_units", MIN_LOCK_AMOUNT_UNITS);
  expect("base_fee_max_change_denom", BASE_FEE_CHANGE_DENOM);
  expect("base_fee_max", A_MAX);
  expect("max_inputs", MAX_INPUTS);
  expect("max_outputs", MAX_OUTPUTS);
  expect("coinbase_maturity_blocks", int64_t(COINBASE_MATURITY_BLOCKS));

  expect("sec_fee_bps_terminal", int64_t(specie::wallet::SEC_FEE_BPS_TERMINAL));
  {
    std::vector<int64_t> arr;
    CHECK_MSG(json_int_array(j, "sec_fee_bps_by_epoch", arr), "sec_fee_bps_by_epoch is a conformance array");
    CHECK_MSG(arr.size() == size_t(specie::wallet::SEC_FEE_MAX_EPOCH) + 1,
              "sec_fee array length == SEC_FEE_MAX_EPOCH+1 (compiled schedule not longer/shorter than JSON)");
    for (size_t k = 0; k < arr.size(); ++k)
      CHECK_MSG(int64_t(specie::wallet::sec_fee_bps(uint64_t(k))) == arr[k],
                ("sec_fee_bps epoch " + std::to_string(k) + " == conformance (incl. 7/8/9)").c_str());
  }
  CHECK_MSG(specie::wallet::sec_fee_bps(11) == 20, "epoch 11 uses TERMINAL, not array-end (the two-field trap)");
  CHECK_MSG(specie::wallet::sec_fee_bps(1000) == 20, "every epoch past 10 uses terminal");
  CHECK_MSG(specie::wallet::sec_fee_units(1'000'000, 11) == 2000, "sec_fee = floor(20bps * 1e6 / 1e4) = 2000");

  int64_t vsize_ref = 0;
  if (json_int(j, "vsize_ref", vsize_ref)) {
    CHECK_MSG(int64_t(specie::wallet::vsize_for(1, 2)) == vsize_ref,
              "vsize_for(1,2) == conformance vsize_ref (fee lockstep; base was 10, must be 11)");
    CHECK_MSG(int64_t(specie::wallet::vsize_for(1, 2, 2)) == vsize_ref + 104,
              "a v2 (BRIDGE_LOCK) tx adds the 104-vbyte lock blob");
  }

#ifdef FEE_MODEL_KATS
  {
    std::ifstream ff(FEE_MODEL_KATS);
    CHECK_MSG(ff.good(), "fee_model_kats.json readable at " FEE_MODEL_KATS);
    std::stringstream fs;
    fs << ff.rdbuf();
    const std::string fj = fs.str();
    const size_t arr = fj.find("\"sec_fee\"");
    const size_t end = (arr == std::string::npos) ? arr : fj.find(']', arr);
    CHECK_MSG(arr != std::string::npos && end != std::string::npos, "fee_model_kats.json has a sec_fee array");
    const std::string sub = (arr != std::string::npos && end != std::string::npos) ? fj.substr(arr, end - arr) : "";
    size_t pos = 0;
    int n = 0;
    for (;;) {
      int64_t h, sum, sec;
      size_t p = pos;
      if (!json_qnum(sub, "height", p, h) || !json_qnum(sub, "sum_in", p, sum) || !json_qnum(sub, "sec", p, sec))
        break;
      CHECK_MSG(
          int64_t(specie::wallet::sec_fee_at_height(uint64_t(sum), uint64_t(h))) == sec,
          ("sec_fee_at_height(sum_in, height=" + std::to_string(h) + ") == conformance sec=" + std::to_string(sec))
              .c_str());
      pos = p;
      ++n;
    }
    CHECK_MSG(n >= 5, "consumed the sec_fee cross-lock vectors (epoch0/5/6/10/terminal + floor-remainders)");
  }
#endif

  TU_DONE();
}
