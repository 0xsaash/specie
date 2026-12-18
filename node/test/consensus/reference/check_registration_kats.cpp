// Conformance check for block-level bridge registration (rule:bridgeregister).
// Reproduces conformance/registration_kats.json against the standalone RegistryTree model: applies
// the pre-registration and the block's registrations and compares pre_root and post_root against
// the JSON. This header-only reference check verifies the standalone tree/precedence model; the
// production node gate (specie::consensus::CheckRegistration and BridgeState) is exercised against
// the same JSON by node/test/unit/consensus/bridge_register_gate_tests.cpp.
// chain_id derivation is pinned by check_registry_kats; here chain ids are read from the JSON.
// Usage: check_registration_kats [dir containing registration_kats.json]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <fstream>
#include <sstream>
#include <vector>
#include "registry_tree.hpp"
#include "ledger.hpp"

using specie_core::W12;
using specie_core::RegistryTree;

static std::string hexw(const W12& w) {
  char b[97];
  for (int i = 0; i < 12; i++)
    std::snprintf(b + i * 8, 9, "%08x", w[i]);
  return std::string(b, 96);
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

enum RErr { R_OK, R_ENVELOPE, R_DUP, R_FEE };

// spec: rule:bridgeregister
struct EnvConsts {
  std::vector<uint32_t> supported;
};

static bool envelope_ok(uint32_t ev, const EnvConsts& ec) {
  for (uint32_t v : ec.supported)
    if (v == ev)
      return true;
  return false;
}

static RErr apply_one(RegistryTree& reg,
                      uint64_t reg_fee,
                      const W12& cid,
                      const W12& anchor,
                      uint32_t ev,
                      uint64_t fee,
                      const EnvConsts& ec) {
  // Check order is consensus-visible: envelope, then duplicate, then fee.
  if (!envelope_ok(ev, ec))
    return R_ENVELOPE;  // spec: rule:bridgeregister
  if (reg.contains(cid))
    return R_DUP;
  if (fee < reg_fee)
    return R_FEE;
  reg.register_chain(cid, anchor);
  return R_OK;
}

int main(int argc, char** argv) {
  std::string path =
      (argc > 1) ? std::string(argv[1]) + "/registration_kats.json" : "../../conformance/registration_kats.json";
  std::string js = slurp(path.c_str());
  uint64_t reg_fee = nfield(js, "registration_fee", 0);
  req(reg_fee == specie_core::REGISTRATION_FEE, "registration_fee == specie_core::REGISTRATION_FEE");

  EnvConsts ec;
  {
    size_t sp = js.find("\"supported_envelope_versions\"");
    req(sp != std::string::npos, "supported_envelope_versions present");
    size_t b = js.find('[', sp), e = js.find(']', b);
    const char* p = js.c_str() + b + 1;
    while (p < js.c_str() + e) {
      char* end = nullptr;
      unsigned long v = std::strtoul(p, &end, 10);
      if (end == p)
        break;
      ec.supported.push_back((uint32_t)v);
      p = end;
      while (p < js.c_str() + e && (*p == ',' || *p == ' ' || *p == '\n'))
        p++;
    }
    req(!ec.supported.empty(), "at least one admitted envelope version");
  }
  const uint32_t ev_ok = ec.supported[0];

  RegistryTree reg;

  size_t pp = js.find("\"pre_registration\"");
  W12 pre_cid = word_from_hex(sfield(js, "chain_id", pp));
  W12 pre_ag = word_from_hex(sfield(js, "anchor_genesis", pp));
  req(apply_one(reg, reg_fee, pre_cid, pre_ag, ev_ok, reg_fee, ec) == R_OK, "pre registration applies");
  req(hexw(reg.root()) == sfield(js, "pre_root", 0), "pre_root");

  size_t bpos = js.find("\"block\"");
  size_t bend = js.find("\"post_root\"");
  size_t cur = bpos;
  for (int i = 0; i < 2; i++) {
    cur = js.find("\"chain_id\"", cur + 1);
    req(cur != std::string::npos && cur < bend, "block entry present");
    W12 cid = word_from_hex(sfield(js, "chain_id", cur));
    W12 ag = word_from_hex(sfield(js, "anchor_genesis", cur));
    uint32_t ev = (uint32_t)nfield(js, "envelope_version", cur);
    uint64_t fee = nfield(js, "fee_burned", cur);
    req(apply_one(reg, reg_fee, cid, ag, ev, fee, ec) == R_OK, "block registration applies");
  }
  req(hexw(reg.root()) == sfield(js, "post_root", 0), "post_root");
  std::string post_root = hexw(reg.root());

  size_t rp = js.find("\"rejects\"");
  size_t cr = rp;
  const char* names[4] = {"duplicate", "envelope_version_above_admitted", "envelope_version_zero", "fee_insufficient"};
  RErr wants[4] = {R_DUP, R_ENVELOPE, R_ENVELOPE, R_FEE};
  const int NR = (int)(sizeof(names) / sizeof(names[0]));
  for (int i = 0; i < NR; i++) {
    cr = js.find("\"name\"", cr + 1);
    req(cr != std::string::npos, "reject entry present");
    req(sfield(js, "name", cr) == names[i], "reject name order");
    W12 cid = word_from_hex(sfield(js, "chain_id", cr));
    W12 ag = word_from_hex(sfield(js, "anchor_genesis", cr));
    uint32_t ev = (uint32_t)nfield(js, "envelope_version", cr);
    uint64_t fee = nfield(js, "fee_burned", cr);
    RegistryTree copy = reg;
    RErr e = apply_one(copy, reg_fee, cid, ag, ev, fee, ec);
    req(e == wants[i], names[i]);
    const std::string expect = sfield(js, "expect", cr);
    RErr want_json = expect == "Duplicate"           ? R_DUP
                     : expect == "EnvelopeViolation" ? R_ENVELOPE
                     : expect == "FeeInsufficient"   ? R_FEE
                     : expect == "Ok"                ? R_OK
                                                     : (RErr)-1;
    req(want_json != (RErr)-1, "reject expect is a known verdict");
    req(e == want_json, "reject verdict matches JSON expect");
    req(hexw(copy.root()) == post_root, "reject is atomic (registryRoot unchanged)");
  }
  {
    size_t rend = js.find(']', rp), sc = rp;
    int cnt = 0;
    while ((sc = js.find("\"name\"", sc + 1)) != std::string::npos && sc < rend)
      cnt++;
    req(cnt == NR, "rejects array vector count matches the harness (add a names[]/wants[] entry for a new vector)");
  }

  std::printf("check_registration_kats: OK (pre_root + 2-registration block post_root + atomic "
              "duplicate/envelope/fee rejects w/ precedence, vs JSON)\n");
  return 0;
}
