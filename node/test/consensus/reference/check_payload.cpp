// Differential check of the payloadRoot computation against the conformance vectors.
// Builds RFC-6962 Merkle Tree Hash roots over 32-byte leaves (leaf i is 32 bytes of value i+1) and
// compares them with conformance/payload_kats.json, which is generated from the Rust reference
// serializer. It also rebuilds the bridge release leaf (188 bytes) from the vector's fields,
// checks its witness digest, and checks the body root over the four leaves
// [coinbase, matured, tx, release]. A negative case confirms a leaf with the index omitted (184
// bytes) does not reproduce the vector.
#include <array>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
#include "payload.hpp"
#include "mmr.hpp"
using specie_payload::payload_root;
using specie_mmr::Hash;

static std::string hex(const Hash& h) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (uint8_t b : h) {
    s += d[b >> 4];
    s += d[b & 15];
  }
  return s;
}
static std::string hexv(const std::vector<uint8_t>& v) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (uint8_t b : v) {
    s += d[b >> 4];
    s += d[b & 15];
  }
  return s;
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
    std::fprintf(stderr, "FAIL: key %s\n", key.c_str());
    std::exit(1);
  }
  size_t a = js.find('"', js.find(':', k) + 1), b = js.find('"', a + 1);
  return js.substr(a + 1, b - a - 1);
}
static unsigned long long nfield(const std::string& js, const std::string& key, size_t from = 0) {
  size_t k = js.find("\"" + key + "\"", from);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: key %s\n", key.c_str());
    std::exit(1);
  }
  return std::strtoull(js.c_str() + js.find(':', k) + 1, nullptr, 10);
}
static std::array<uint32_t, 12> word_from_hex(const std::string& s) {
  std::array<uint32_t, 12> w{};
  for (int i = 0; i < 12; i++)
    w[i] = (uint32_t)std::strtoul(s.substr(8 * i, 8).c_str(), nullptr, 16);
  return w;
}
static std::vector<uint8_t> bytes_from_hex(const std::string& s) {
  std::vector<uint8_t> v;
  v.reserve(s.size() / 2);
  for (size_t i = 0; i + 1 < s.size(); i += 2)
    v.push_back((uint8_t)std::strtoul(s.substr(i, 2).c_str(), nullptr, 16));
  return v;
}
static std::vector<uint8_t> kat_leaf(int i) {
  return std::vector<uint8_t>(32, (uint8_t)(i + 1));
}
static std::vector<std::vector<uint8_t>> leaves(int n) {
  std::vector<std::vector<uint8_t>> v;
  for (int i = 0; i < n; i++)
    v.push_back(kat_leaf(i));
  return v;
}

int main() {
  int pass = 0, fail = 0;
  auto chk = [&](const char* n, bool ok) {
    if (ok) {
      pass++;
      printf("  OK   %s\n", n);
    } else {
      fail++;
      printf("  FAIL %s\n", n);
    }
  };

  struct KV {
    int n;
    const char* root;
  };
  KV kats[] = {
      {0, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},
      {1, "dcffe786ded16d283c663846ad0c4ff26558fccde36ca9d30b2ea19eade9fc0e"},
      {2, "3a066e0f40c6a1981ebfa60d2411625d0517ae22c2fc8c7c1784ff8a75c78565"},
      {3, "df896896c799531f1fd1e556cea26a6989ab06853bcbfdd3e4f5097a611f658f"},
      {4, "3b3c0ce45d11517a54300a196b61497c4165150d72b7782a4548e3984da771b2"},
      {7, "a01b0568e97f4a883e53549ff9e936845853334158de367ad483d981b3142f4a"},
  };
  for (auto& kv : kats) {
    char name[56];
    snprintf(name, sizeof name, "payloadRoot n=%d vs conformance KAT", kv.n);
    chk(name, hex(payload_root(leaves(kv.n))) == kv.root);
  }

  {
    const std::string js = slurp("../../conformance/payload_kats.json");
    const size_t at = js.find("\"body_vector_release\"");
    if (at == std::string::npos) {
      std::fprintf(stderr, "FAIL: body_vector_release missing\n");
      std::exit(1);
    }

    const auto cid = word_from_hex(sfield(js, "chain_id", at));
    const auto net = (uint64_t)nfield(js, "net", at);
    const auto dst = word_from_hex(sfield(js, "dest", at));
    const auto nfw = word_from_hex(sfield(js, "nf", at));
    const auto idx = (uint32_t)nfield(js, "idx", at);
    const size_t wat = js.find("\"witness\"", at);
    const auto plen = (size_t)nfield(js, "proof_len", wat);
    const auto vlen = (size_t)nfield(js, "vk_len", wat);
    const auto pw = word_from_hex(sfield(js, "param_word", wat));
    const auto npw = (size_t)nfield(js, "param_words", wat);
    const std::string wsha = sfield(js, "sha256", wat);
    const auto leaf_bytes = (size_t)nfield(js, "release_leaf_bytes", at);

    const Hash wh = specie_payload::release_witness_digest(std::vector<uint8_t>(plen, 0),
                                                           std::vector<uint8_t>(vlen, 0),
                                                           std::vector<std::array<uint32_t, 12>>(npw, pw));
    chk("release witness sha256 vs vector", hex(wh) == wsha);

    const std::vector<uint8_t> rl = specie_payload::release_leaf(cid, net, dst, nfw, idx, wh);
    chk("release_leaf length == release_leaf_bytes", rl.size() == leaf_bytes);
    size_t a3 = js.find('[', js.find("\"leaves_hex\"", at));
    size_t q = a3;
    std::string d3;
    for (int i = 0; i < 4; i++) {
      q = js.find('"', q + 1);
      size_t e = js.find('"', q + 1);
      d3 = js.substr(q + 1, e - q - 1);
      q = e;
    }
    chk("release_leaf bytes vs vector leaves_hex[3]", hexv(rl) == d3);
    size_t q2 = a3;
    std::vector<std::vector<uint8_t>> lv;
    for (int i = 0; i < 4; i++) {
      q2 = js.find('"', q2 + 1);
      size_t e = js.find('"', q2 + 1);
      lv.push_back(bytes_from_hex(js.substr(q2 + 1, e - q2 - 1)));
      q2 = e;
    }
    chk("payloadRoot over coinbase+matured+tx+release_leaf vs vector", hex(payload_root(lv)) == sfield(js, "root", a3));
    std::vector<uint8_t> no_idx(rl.begin(), rl.begin() + 152);
    no_idx.insert(no_idx.end(), rl.end() - 32, rl.end());
    chk("the 184-byte leaf (idx omitted) does NOT match", hexv(no_idx) != d3 && no_idx.size() == 184);
  }

  printf("==== C++ payloadRoot vs conformance KAT: %d passed, %d failed ====\n", pass, fail);
  return fail == 0 ? 0 : 1;
}
