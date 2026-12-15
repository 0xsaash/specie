// Reproduces conformance/fee_model_kats.json with the C++ base_fee_next and sec_fee.
// base_fee_next is the base-fee ratchet driven by block occupancy and sec_fee is the security-fee
// schedule. Both are hand-written in the C++ ledger and in the Rust state machine, so shared
// vectors pin their outputs and make drift in one engine fail a check.
// Usage: check_fee_model_kats [path/to/fee_model_kats.json]
#include "ledger.hpp"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using namespace specie_core;

static std::string slurp(const char* path) {
  std::ifstream f(path);
  if (!f) {
    std::fprintf(stderr, "FAIL: cannot open %s\n", path);
    std::exit(1);
  }
  std::stringstream ss;
  ss << f.rdbuf();
  return ss.str();
}
static std::vector<std::string> objects(const std::string& js, const std::string& section) {
  const size_t key = js.find("\"" + section + "\"");
  if (key == std::string::npos) {
    std::fprintf(stderr, "FAIL: section %s missing\n", section.c_str());
    std::exit(1);
  }
  const size_t open = js.find('[', key), close = js.find(']', key);
  if (open == std::string::npos || close == std::string::npos || close < open) {
    std::fprintf(stderr, "FAIL: section %s is not an array\n", section.c_str());
    std::exit(1);
  }
  std::vector<std::string> out;
  size_t pos = open;
  while (true) {
    const size_t b = js.find('{', pos);
    if (b == std::string::npos || b > close)
      break;
    const size_t e = js.find('}', b);
    if (e == std::string::npos || e > close) {
      std::fprintf(stderr, "FAIL: unterminated object in %s\n", section.c_str());
      std::exit(1);
    }
    out.push_back(js.substr(b, e - b + 1));
    pos = e + 1;
  }
  return out;
}
static std::string field(const std::string& obj, const std::string& key) {
  const size_t pos = obj.find("\"" + key + "\"");
  const size_t colon = pos == std::string::npos ? pos : obj.find(':', pos);
  const size_t q1 = colon == std::string::npos ? colon : obj.find('"', colon + 1);
  const size_t q2 = q1 == std::string::npos ? q1 : obj.find('"', q1 + 1);
  if (q2 == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s missing in %s\n", key.c_str(), obj.c_str());
    std::exit(1);
  }
  return obj.substr(q1 + 1, q2 - q1 - 1);
}
static uint64_t u64(const std::string& s) {
  char* end = nullptr;
  const uint64_t v = std::strtoull(s.c_str(), &end, 10);
  if (s.empty() || *end != '\0') {
    std::fprintf(stderr, "FAIL: '%s' is not a decimal integer\n", s.c_str());
    std::exit(1);
  }
  return v;
}

static const size_t MIN_BASE_FEE_NEXT = 16, MIN_SEC_FEE = 23;

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/fee_model_kats.json";
  std::string js = slurp(path);
  int pass = 0, fail = 0;
  auto chk = [&](const std::string& n, bool ok) {
    if (ok) {
      pass++;
      std::printf("  OK   %s\n", n.c_str());
    } else {
      fail++;
      std::printf("  FAIL %s\n", n.c_str());
    }
  };

  const std::vector<std::string> bfn = objects(js, "base_fee_next"), sec = objects(js, "sec_fee");
  for (const auto& o : bfn) {
    const uint64_t want = u64(field(o, "next"));
    const uint64_t got = base_fee_next(u64(field(o, "b")), u64(field(o, "payload_len")), u64(field(o, "load")));
    chk("base_fee_next " + field(o, "name"), got == want);
  }
  for (const auto& o : sec) {
    const uint64_t want = u64(field(o, "sec"));
    const uint64_t got = sec_fee(u64(field(o, "height")), u64(field(o, "sum_in")));
    chk("sec_fee " + field(o, "name"), got == want);
  }
  chk("base_fee_next vector count " + std::to_string(bfn.size()) + " >= " + std::to_string(MIN_BASE_FEE_NEXT),
      bfn.size() >= MIN_BASE_FEE_NEXT);
  chk("sec_fee vector count " + std::to_string(sec.size()) + " >= " + std::to_string(MIN_SEC_FEE),
      sec.size() >= MIN_SEC_FEE);

  std::printf("==== C++ fee-model KATs (base_fee_next + sec_fee): %d passed, %d failed ====\n", pass, fail);
  return fail == 0 ? 0 : 1;
}
