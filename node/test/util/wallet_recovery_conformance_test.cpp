// Checks the production wallet recover() routine against the recovery vectors in
// conformance/wallet_kats.json.
// For each vector it verifies owner derivation against the pinned owners, builds a mock chain from
// the listed outputs, runs recover(), and compares the spendable set, balance, immature amount,
// quarantined coins (recovered coins with a visible pending spend), and the per-branch highest
// scanned index. It uses the real signer crypto.
//
// Build: c++ -std=c++17 -O2 -I src -I wallet/core/include wallet/core/src/recovery.cpp \
//     test/util/wallet_recovery_conformance_test.cpp -lspecie_signer ...
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

#include "specie/wallet/recovery.h"
using namespace specie::wallet;

struct JV {
  enum T { NUL, BOOL, NUM, STR, ARR, OBJ } t = NUL;
  bool b = false;
  double num = 0;
  std::string str;
  std::vector<JV> arr;
  std::map<std::string, JV> obj;
  const JV& operator[](const std::string& k) const {
    static const JV nul;
    auto it = obj.find(k);
    return it == obj.end() ? nul : it->second;
  }
  uint64_t u() const { return (uint64_t)num; }
};
struct JParser {
  const std::string& s;
  size_t i = 0;
  explicit JParser(const std::string& s_) : s(s_) {}
  void ws() {
    while (i < s.size() && (s[i] == ' ' || s[i] == '\n' || s[i] == '\t' || s[i] == '\r'))
      i++;
  }
  JV parse() { return val(); }
  JV val() {
    ws();
    char c = s[i];
    if (c == '{')
      return object();
    if (c == '[')
      return array();
    if (c == '"') {
      JV v;
      v.t = JV::STR;
      v.str = string();
      return v;
    }
    if (c == 't') {
      i += 4;
      JV v;
      v.t = JV::BOOL;
      v.b = true;
      return v;
    }
    if (c == 'f') {
      i += 5;
      JV v;
      v.t = JV::BOOL;
      v.b = false;
      return v;
    }
    if (c == 'n') {
      i += 4;
      return JV{};
    }
    return number();
  }
  std::string string() {
    std::string o;
    i++;
    while (s[i] != '"') {
      if (s[i] == '\\')
        i++;
      o.push_back(s[i]);
      i++;
    }
    i++;
    return o;
  }
  JV number() {
    size_t st = i;
    while (i < s.size() && (std::isdigit((unsigned char)s[i]) || s[i] == '-' || s[i] == '+' || s[i] == '.' ||
                            s[i] == 'e' || s[i] == 'E'))
      i++;
    JV v;
    v.t = JV::NUM;
    v.num = strtod(s.substr(st, i - st).c_str(), nullptr);
    return v;
  }
  JV array() {
    JV v;
    v.t = JV::ARR;
    i++;
    ws();
    if (s[i] == ']') {
      i++;
      return v;
    }
    while (true) {
      v.arr.push_back(val());
      ws();
      if (s[i] == ',') {
        i++;
        continue;
      }
      i++;
      break;
    }
    return v;
  }
  JV object() {
    JV v;
    v.t = JV::OBJ;
    i++;
    ws();
    if (s[i] == '}') {
      i++;
      return v;
    }
    while (true) {
      ws();
      std::string k = string();
      ws();
      i++;
      v.obj[k] = val();
      ws();
      if (s[i] == ',') {
        i++;
        continue;
      }
      i++;
      break;
    }
    return v;
  }
};

static std::string word_hex(const OwnerRoot& o) {
  char buf[9];
  std::string s;
  for (int i = 0; i < 12; i++) {
    uint32_t l = (uint32_t)o[i * 4] | ((uint32_t)o[i * 4 + 1] << 8) | ((uint32_t)o[i * 4 + 2] << 16) |
                 ((uint32_t)o[i * 4 + 3] << 24);
    snprintf(buf, sizeof buf, "%08x", l);
    s += buf;
  }
  return s;
}

extern "C" {
int32_t specie_derive_seed(const uint8_t*, uint32_t, uint32_t, uint32_t, uint8_t*);
int32_t specie_sig_keygen(const uint8_t*, uint8_t*);
}
static OwnerRoot derive(const Bip39Seed& seed, uint32_t a, uint32_t c, uint32_t i) {
  std::array<uint8_t, 48> s{};
  specie_derive_seed(seed.data(), a, c, i, s.data());
  OwnerRoot o{};
  specie_sig_keygen(s.data(), o.data());
  return o;
}

struct MockChain : RecoveryChainView {
  std::map<OwnerRoot, std::vector<Out>> by_owner;
  std::set<OwnerRoot> pending;
  uint64_t tip = 0;
  std::vector<Out> received_by(const OwnerRoot& owner) const override {
    auto it = by_owner.find(owner);
    return it == by_owner.end() ? std::vector<Out>{} : it->second;
  }
  bool ever_signed(const OwnerRoot&) const override { return false; }
  uint64_t tip_height() const override { return tip; }
  bool has_pending_spend(const OwnerRoot& owner) const override { return pending.count(owner) != 0; }
};

int pass = 0, fail = 0;
static void chk(const std::string& n, bool ok) {
  if (ok) {
    pass++;
    printf("  OK   %s\n", n.c_str());
  } else {
    fail++;
    printf("  FAIL %s\n", n.c_str());
  }
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "conformance/wallet_kats.json";
  std::ifstream f(path);
  if (!f) {
    printf("  FAIL cannot open %s\n", path);
    return 1;
  }
  std::stringstream ss;
  ss << f.rdbuf();
  std::string js = ss.str();
  JV whole = JParser(js).parse();
  const JV& root = whole["recovery"];

  const int gap_limit = (int)root["params"]["gap_limit"].u();
  const uint32_t maturity = (uint32_t)root["params"]["coinbase_maturity"].u();
  Bip39Seed seed{};
  {
    const std::string& h = root["bip39_seed_hex"].str;
    auto hv = [](char c) { return c <= '9' ? c - '0' : (c | 0x20) - 'a' + 10; };
    for (int i = 0; i < 64; i++)
      seed[i] = (uint8_t)((hv(h[2 * i]) << 4) | hv(h[2 * i + 1]));
  }

  int nvec = 0;
  for (const JV& V : root["vectors"].arr) {
    nvec++;
    const std::string name = V["name"].str;

    MockChain ch;
    ch.tip = V["tip_height"].u();
    std::vector<uint32_t> accounts;
    for (const JV& a : V["accounts"].arr)
      accounts.push_back((uint32_t)a.u());

    for (const JV& co : V["chain_outputs"].arr) {
      uint32_t a = (uint32_t)co["account"].u(), c = (uint32_t)co["change"].u(), ix = (uint32_t)co["index"].u();
      OwnerRoot owner = derive(seed, a, c, ix);
      chk(name + ": owner derivation " + std::to_string(a) + "/" + std::to_string(c) + "/" + std::to_string(ix),
          word_hex(owner) == co["owner"].str);
      ch.by_owner[owner].push_back(
          RecoveryChainView::Out{co["amount"].u(), co["height"].u(), co["coinbase"].b, co["spent"].b});
    }
    for (const JV& ms : V["mempool_spends"].arr)
      ch.pending.insert(
          derive(seed, (uint32_t)ms["account"].u(), (uint32_t)ms["change"].u(), (uint32_t)ms["index"].u()));

    RecoveryResult r = recover(seed, accounts, ch, maturity, gap_limit);
    const JV& exp = V["expected"];
    chk(name + ": balance", r.balance == exp["balance"].u());
    chk(name + ": immature", r.immature == exp["immature"].u());

    const JV& es = exp["spendable"];
    chk(name + ": spendable count", r.spendable.size() == es.arr.size());
    for (const JV& e : es.arr) {
      OwnerRoot ow = derive(seed, (uint32_t)e["account"].u(), (uint32_t)e["change"].u(), (uint32_t)e["index"].u());
      bool found = false;
      for (const auto& cn : r.spendable)
        if (cn.owner == ow && cn.amount == e["amount"].u()) {
          found = true;
          break;
        }
      chk(name + ": spendable has " + std::to_string(e["amount"].u()) + " @ " + std::to_string(e["change"].u()) + "/" +
              std::to_string(e["index"].u()),
          found);
    }
    for (const auto& kv : exp["scanned_highest_index"].obj) {
      uint32_t a = (uint32_t)strtoul(kv.first.c_str(), nullptr, 10);
      size_t slash = kv.first.find('/');
      uint32_t c = (uint32_t)strtoul(kv.first.c_str() + slash + 1, nullptr, 10);
      auto it = r.highest_index.find({a, c});
      uint32_t got = (it == r.highest_index.end()) ? 0xFFFFFFFFu : it->second;
      chk(name + ": scanned_highest_index " + kv.first, got == (uint32_t)kv.second.u());
    }
    const JV& eq = exp["quarantined"];
    chk(name + ": quarantined count", r.quarantined.size() == eq.arr.size());
    for (const JV& e : eq.arr) {
      OwnerRoot ow = derive(seed, (uint32_t)e["account"].u(), (uint32_t)e["change"].u(), (uint32_t)e["index"].u());
      bool found = false;
      for (const auto& cn : r.quarantined)
        if (cn.owner == ow) {
          found = true;
          break;
        }
      chk(name + ": quarantined has " + std::to_string(e["change"].u()) + "/" + std::to_string(e["index"].u()), found);
    }
  }

  if (nvec < 3) {
    printf("\n  FAIL saw only %d recovery vectors, expected >= 3\n", nvec);
    return 1;
  }
  printf("\n  %d passed, %d failed (%d vectors)\n", pass, fail, nvec);
  return fail ? 1 : 0;
}
