// Known-answer test for the coin created when a bridge-in is released (spec def:release).
//
// Reproduces conformance/bridge_mint_kats.json in C++ using poseidon2_w24.hpp. The derived salt is
// s = h2(nf, [DOM_BRIDGE_SALT, 0^11]) and the released coin is C = commit(net, dest_owner, s),
// the ordinary commitment over that salt. The test checks derived_salt and released_coin for every
// sample over the JSON net (gross minus that sample's production release_fee), and checks
// spendability: C equals the ordinary commitment of (net, dest, s), which is the leaf the
// recipient's later spend reconstructs.
//
//   c++ -std=c++17 -O2 check_bridge_coin_kats.cpp -o /tmp/check_v3_bridge_coin
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <array>
#include <string>
#include <fstream>
#include <sstream>
#include "poseidon2_w24.hpp"
#include "ledger.hpp"
using specie_core::W12;

static std::string hexw(const uint32_t* w) {
  char buf[9];
  std::string s;
  for (int i = 0; i < 12; i++) {
    std::snprintf(buf, sizeof buf, "%08x", w[i]);
    s += buf;
  }
  return s;
}
static W12 word_from_hex(const std::string& s) {
  W12 w{};
  for (int i = 0; i < 12; i++)
    w[i] = (uint32_t)std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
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
static std::string sfield(const std::string& js, const std::string& key, size_t from) {
  size_t k = js.find("\"" + key + "\"", from);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s\n", key.c_str());
    std::exit(1);
  }
  size_t q1 = js.find('"', js.find(':', k) + 1);
  size_t q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static uint64_t nfield(const std::string& js, const std::string& key, size_t from) {
  size_t k = js.find("\"" + key + "\"", from);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s\n", key.c_str());
    std::exit(1);
  }
  size_t c = js.find(':', k) + 1;
  return std::strtoull(js.c_str() + c, nullptr, 10);
}
static void req(bool ok, const char* what) {
  if (!ok) {
    std::fprintf(stderr, "FAIL: %s\n", what);
    std::exit(1);
  }
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/bridge_mint_kats.json";
  std::string js = slurp(path);
  char salt_tag[11];
  std::snprintf(salt_tag, sizeof salt_tag, "0x%08x", specie_core::DOM_BRIDGE_SALT_W24);
  req(sfield(js, "dom_bridge_salt", 0) == salt_tag, "bridge salt domain tag");

  req(nfield(js, "f_fee", 0) == specie_core::F_FEE, "f_fee == specie_core::F_FEE");
  req(nfield(js, "floor", 0) == specie_core::FLOOR, "floor == specie_core::FLOOR");
  size_t pos = js.find("\"materialization_samples\"");
  for (int i = 0; i < 2; i++) {
    req(nfield(js, "f_fee", pos) == specie_core::F_FEE, "sample f_fee == specie_core::F_FEE");
    uint64_t gross = nfield(js, "a", pos);
    uint64_t json_fee = nfield(js, "release_fee", pos);
    uint64_t net = nfield(js, "net", pos);
    req(json_fee == specie_core::release_fee(specie_core::AGG_LAG + 1, gross),
        "sample release_fee == production release_fee");
    req(net == gross - json_fee, "sample net == gross - release_fee");
    W12 owner = word_from_hex(sfield(js, "dest_owner", pos));
    W12 nf = word_from_hex(sfield(js, "nf", pos));

    W12 s{};
    specie_core::bridge_derived_salt_12(nf.data(), s.data());
    req(hexw(s.data()) == sfield(js, "derived_salt", pos), "derived_salt");

    W12 c{};
    specie_core::bridge_released_coin_12(net, owner.data(), nf.data(), c.data());
    req(hexw(c.data()) == sfield(js, "released_coin", pos), "released_coin");

    W12 ord{};
    specie_core::commitment_12(net, owner.data(), s.data(), ord.data());
    req(hexw(c.data()) == hexw(ord.data()),
        "released coin is the ordinary commitment over the derived salt (spendable)");

    pos = js.find("\"released_coin\"", pos) + 1;
  }
  std::printf("check_bridge_coin_kats: OK (derived salt + released coin = commitment over it, spendable, vs JSON)\n");
  return 0;
}
