// Differential check of the C++ wallet key derivation (wots_wallet.hpp) against
// conformance/wallet_kats.json.
// The wallet KDF is the recovery standard and is not consensus. The test re-derives the chain from
// the pinned BIP39 seed and HD path (account, change, index): address seed, tree key material,
// per-leaf WOTS seed, salts, bridge nonce, vault key and bech32m addresses, comparing each to the
// KAT. It also checks that the pinned XMSS wire signature parses and verifies against the pinned
// owner root, recomputes leaf_pk from sk_seed and folds it along the pinned auth path to the owner,
// and checks the coordinate_coverage paths and leaf vector. All values are read from the KAT at run
// time, so a regenerated KAT needs no edit. Rebuilding the whole tree to confirm root == owner takes
// about a minute; it runs only when SPECIE_SLOW=1.
//
//   c++ -std=c++17 -O2 check_wallet_kats.cpp -o /tmp/check_v3_wallet_kats && /tmp/check_v3_wallet_kats
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

#include "wots_wallet.hpp"
using namespace specie_wots;

static std::string hex(const std::vector<uint8_t>& b) {
  static const char* d = "0123456789abcdef";
  std::string s;
  s.reserve(b.size() * 2);
  for (uint8_t x : b) {
    s.push_back(d[x >> 4]);
    s.push_back(d[x & 0xf]);
  }
  return s;
}
static std::vector<uint8_t> unhex(const std::string& h) {
  auto v = [](char c) { return c <= '9' ? c - '0' : (c | 0x20) - 'a' + 10; };
  std::vector<uint8_t> b;
  b.reserve(h.size() / 2);
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    b.push_back((uint8_t)((v(h[i]) << 4) | v(h[i + 1])));
  return b;
}
static std::string field(const std::string& js, const std::string& key) {
  size_t k = js.find("\"" + key + "\"");
  if (k == std::string::npos)
    return "";
  size_t c = js.find(':', k), q1 = js.find('"', c + 1), q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static uint32_t num_field(const std::string& js, const std::string& key) {
  size_t k = js.find("\"" + key + "\"");
  if (k == std::string::npos)
    return 0;
  size_t c = js.find(':', k) + 1;
  while (c < js.size() && (js[c] == ' ' || js[c] == '\t'))
    c++;
  return (uint32_t)strtoul(js.c_str() + c, nullptr, 10);
}
static std::string word_hex(const W12& w, int n = 12) {
  char buf[9];
  std::string s;
  for (int i = 0; i < n; i++) {
    snprintf(buf, sizeof buf, "%08x", w[i]);
    s += buf;
  }
  return s;
}
static W12 word_from_hex(const std::string& h) {
  W12 w{};
  for (int i = 0; i < 12; i++)
    w[i] = (uint32_t)std::strtoul(h.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
}
static std::vector<std::string> objects_in(const std::string& js, size_t from, size_t to) {
  std::vector<std::string> out;
  for (size_t o = js.find('{', from); o != std::string::npos && o < to; o = js.find('{', o + 1)) {
    size_t e = js.find('}', o);
    if (e == std::string::npos || e > to)
      break;
    out.push_back(js.substr(o, e - o + 1));
    o = e;
  }
  return out;
}
static W12 fold_auth(W12 node, const std::vector<W12>& auth, const specie_xmss::KpSeed& kp_tree, uint32_t leaf) {
  size_t i = leaf;
  for (size_t ht = 0; ht < auth.size(); ++ht) {
    const uint32_t p = (uint32_t)(i >> 1);
    node = (i & 1) == 0 ? specie_xmss::tree_node(node, auth[ht], kp_tree, (uint32_t)ht, p)
                        : specie_xmss::tree_node(auth[ht], node, kp_tree, (uint32_t)ht, p);
    i >>= 1;
  }
  return node;
}
static std::string word_hex(const uint32_t* w, int n) {
  char buf[9];
  std::string s;
  for (int i = 0; i < n; i++) {
    snprintf(buf, sizeof buf, "%08x", w[i]);
    s += buf;
  }
  return s;
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/wallet_kats.json";
  std::ifstream f(path);
  if (!f) {
    printf("  FAIL cannot open KAT %s\n", path);
    return 1;
  }
  std::stringstream ss;
  ss << f.rdbuf();
  std::string js = ss.str();

  std::string bip39_hex = field(js, "bip39_seed_hex");
  uint32_t acct = num_field(js, "account"), change = num_field(js, "change"), idx = num_field(js, "address_index");
  std::string aseed_hex = field(js, "address_seed_hex");
  std::string owner_hex = field(js, "owner");
  std::string owner_wire_hex = field(js, "owner_wire_hex");
  std::string kp_hex = field(js, "kp_tree");
  std::string salt_hex = field(js, "output_salt");
  std::string nonce_hex = field(js, "nonce_word");
  std::string rsalt_hex = field(js, "recipient_salt");
  std::string msg_hex = field(js, "message");
  std::string sig_hex = field(js, "sig_wire_hex");
  if (bip39_hex.size() != 128 || aseed_hex.size() != 96 || owner_hex.size() != 96 ||
      sig_hex.size() != specie_xmss::XMSS_SIG_BYTES * 2) {
    printf("  FAIL KAT missing/short fields (bip39=%zu aseed=%zu owner=%zu sig=%zu)\n",
           bip39_hex.size(),
           aseed_hex.size(),
           owner_hex.size(),
           sig_hex.size());
    return 1;
  }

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

  std::array<uint8_t, 64> bip39{};
  {
    auto b = unhex(bip39_hex);
    for (int i = 0; i < 64; i++)
      bip39[i] = b[i];
  }

  auto address_seed = wallet::derive_address_seed(bip39, acct, change, idx);
  chk("derive_address_seed == KAT address_seed_hex",
      hex(std::vector<uint8_t>(address_seed.begin(), address_seed.end())) == aseed_hex);

  W12 sk_seed{};
  specie_xmss::KpSeed kp_tree{};
  wallet::expand_seed_xmss(address_seed, sk_seed, kp_tree);
  chk("expand_seed_xmss kp_tree == KAT kp_tree", word_hex(kp_tree.data(), specie_xmss::XKP) == kp_hex);

  const W12 owner_pinned = word_from_hex(owner_hex);
  {
    std::vector<uint8_t> lw;
    for (int i = 0; i < 12; i++)
      for (int k = 0; k < 4; k++)
        lw.push_back((uint8_t)(owner_pinned[i] >> (8 * k)));
    chk("owner little-endian wire == KAT owner_wire_hex", hex(lw) == owner_wire_hex);
  }

  const uint32_t leaf_index = (uint32_t)num_field(js, "leaf_index");
  {
    const specie_wots::KpSeed lkp = specie_xmss::wots_kp_for_leaf(kp_tree, leaf_index);
    chk("wots_kp_for_leaf(kp_tree, leaf) == KAT kp_seed_leaf",
        word_hex(lkp.data(), specie_wots::KP) == field(js, "kp_seed_leaf"));
  }

  {
    specie_xmss::WireSignature ws;
    chk("KAT sig_wire_hex parses as an XMSS wire signature", specie_xmss::deserialize(unhex(sig_hex), ws));
    chk("parsed leaf_index == KAT leaf_index", ws.leaf_index == leaf_index);
    const W12 msg = word_from_hex(field(js, "message"));
    const auto digits = specie_wots::message_digits(msg);
    chk("KAT signature VERIFIES against the pinned owner ROOT", specie_xmss::verify_wire(owner_pinned, ws, digits));
    std::array<W12, specie_wots::CHAINS> ends{};
    for (int i = 0; i < specie_wots::CHAINS; i++)
      ends[i] = specie_wots::chain(ws.wots.sigma[i], ws.wots.kp, (uint32_t)i, digits[i], (uint32_t)specie_wots::L);
    chk("the WOTS layer compresses to KAT leaf_pk",
        word_hex(specie_wots::compress_pk(ends, ws.wots.kp)) == field(js, "leaf_pk"));
    const W12 leaf_pk = specie_xmss::wots_leaf_pk(sk_seed, kp_tree, leaf_index);
    chk("wots_leaf_pk(sk_seed, kp_tree, leaf) == KAT leaf_pk", word_hex(leaf_pk) == field(js, "leaf_pk"));
    chk("leaf_pk from sk_seed folds along the KAT auth path to the KAT owner",
        fold_auth(leaf_pk, ws.auth, kp_tree, leaf_index) == owner_pinned);
  }

  if (const char* slow = std::getenv("SPECIE_SLOW"); slow && slow[0] == '1') {
    std::printf("  ..   rebuilding the tree from the seed (~58s, SPECIE_SLOW=1)\n");
    auto built = specie_xmss::keygen(specie_xmss::H, sk_seed, kp_tree);
    chk("SLOW: keygen(sk_seed, kp_tree).root == KAT owner (the seed yields the address)",
        word_hex(built.second) == owner_hex);
  } else {
    std::printf("  skip SLOW tree rebuild (set SPECIE_SLOW=1) — the seed->address claim is full-tier\n");
  }

  chk("derive_salt == KAT output_salt", word_hex(wallet::derive_salt(address_seed, leaf_index)) == salt_hex);

  chk("derive_bridge_nonce == KAT nonce_word",
      word_hex(wallet::derive_bridge_nonce(address_seed, leaf_index)) == nonce_hex);

  chk("derive_recipient_salt == KAT recipient_salt",
      word_hex(wallet::derive_recipient_salt(address_seed, leaf_index, 0)) == rsalt_hex);

  chk("derive_recipient_salt(output 1) == KAT recipient_salt_1",
      word_hex(wallet::derive_recipient_salt(address_seed, leaf_index, 1)) == field(js, "recipient_salt_1"));

  chk("derive_vault_key == KAT vault_key", word_hex(wallet::derive_vault_key(bip39)) == field(js, "vault_key"));

  chk("encode_address mainnet == KAT address",
      wallet::encode_address(owner_pinned, wallet::HRP_MAINNET) == field(js, "address"));
  chk("encode_address testnet == KAT address_testnet",
      wallet::encode_address(owner_pinned, wallet::HRP_TESTNET) == field(js, "address_testnet"));
  chk("encode_address regtest == KAT address_regtest",
      wallet::encode_address(owner_pinned, wallet::HRP_REGTEST) == field(js, "address_regtest"));

  W12 msg2{};
  for (int i = 0; i < 12; i++)
    msg2[i] = (uint32_t)i * 13u + 7u;
  chk("message Word == KAT message", word_hex(msg2) == msg_hex);

  {
    W12 sk_a{}, sk_b{};
    specie_xmss::KpSeed kt_a{}, kt_b{};
    wallet::expand_seed_xmss(wallet::derive_address_seed(bip39, acct, 1, idx), sk_a, kt_a);
    wallet::expand_seed_xmss(wallet::derive_address_seed(bip39, acct, change, idx + 1), sk_b, kt_b);
    chk("change branch -> different tree key material", !(sk_a == sk_seed) || !(kt_a == kp_tree));
    chk("next index -> different tree key material", !(sk_b == sk_seed) || !(kt_b == kp_tree));
    chk("the two alternates differ from each other", !(sk_a == sk_b) || !(kt_a == kt_b));
  }

  {
    const size_t cc = js.find("\"coordinate_coverage\"");
    const size_t cc_end = cc == std::string::npos ? std::string::npos : js.find("\"recovery\"", cc);
    chk("KAT has a coordinate_coverage section", cc != std::string::npos && cc_end != std::string::npos);
    if (cc != std::string::npos && cc_end != std::string::npos) {
      const size_t arr = js.find("\"addresses\"", cc);
      const size_t arr_end = js.find(']', arr);
      const auto addrs = arr < cc_end ? objects_in(js, arr, arr_end) : std::vector<std::string>{};
      int n_ok = 0, n_change1 = 0, n_index_gt0 = 0;
      for (const auto& o : addrs) {
        const uint32_t a = num_field(o, "account"), c = num_field(o, "change"), i = num_field(o, "index");
        const auto as = wallet::derive_address_seed(bip39, a, c, i);
        W12 sk{};
        specie_xmss::KpSeed kt{};
        wallet::expand_seed_xmss(as, sk, kt);
        const W12 own = word_from_hex(field(o, "owner"));
        std::vector<uint8_t> lw;
        for (int x = 0; x < 12; x++)
          for (int k = 0; k < 4; k++)
            lw.push_back((uint8_t)(own[x] >> (8 * k)));
        char name[128];
        snprintf(name, sizeof name, "coordinate (%u,%u,%u): address_seed", a, c, i);
        chk(name, hex(std::vector<uint8_t>(as.begin(), as.end())) == field(o, "address_seed_hex"));
        snprintf(name, sizeof name, "coordinate (%u,%u,%u): kp_tree", a, c, i);
        chk(name, word_hex(kt.data(), specie_xmss::XKP) == field(o, "kp_tree"));
        snprintf(name, sizeof name, "coordinate (%u,%u,%u): owner_wire_hex", a, c, i);
        chk(name, hex(lw) == field(o, "owner_wire_hex"));
        snprintf(name, sizeof name, "coordinate (%u,%u,%u): encode_address", a, c, i);
        chk(name, wallet::encode_address(own, wallet::HRP_MAINNET) == field(o, "address"));
        n_ok++;
        n_change1 += c == 1;
        n_index_gt0 += i > 0;
      }
      chk("coordinate_coverage has >= 3 addresses incl. change=1 and index>0",
          n_ok >= 3 && n_change1 >= 1 && n_index_gt0 >= 1);

      const size_t lf = js.find("\"leaf\"", cc);
      const auto leaves = lf < cc_end ? objects_in(js, lf, js.find('}', lf) + 1) : std::vector<std::string>{};
      chk("coordinate_coverage has one leaf vector", leaves.size() == 1);
      for (const auto& o : leaves) {
        const uint32_t a = num_field(o, "account"), c = num_field(o, "change"), i = num_field(o, "index");
        const uint32_t li = num_field(o, "leaf_index");
        chk("leaf vector is at path (0,0,0) with leaf_index != 0", a == 0 && c == 0 && i == 0 && li != 0);
        const auto as = wallet::derive_address_seed(bip39, a, c, i);
        W12 sk{};
        specie_xmss::KpSeed kt{};
        wallet::expand_seed_xmss(as, sk, kt);
        chk("leaf vector: wots_kp_for_leaf == kp_seed_leaf",
            word_hex(specie_xmss::wots_kp_for_leaf(kt, li).data(), specie_wots::KP) == field(o, "kp_seed_leaf"));
        const W12 lpk = specie_xmss::wots_leaf_pk(sk, kt, li);
        chk("leaf vector: wots_leaf_pk == leaf_pk", word_hex(lpk) == field(o, "leaf_pk"));
        specie_xmss::WireSignature ws;
        chk("leaf vector: sig_wire_hex parses", specie_xmss::deserialize(unhex(field(o, "sig_wire_hex")), ws));
        chk("leaf vector: parsed leaf_index and kp_tree match", ws.leaf_index == li && ws.kp_tree == kt);
        chk("leaf vector: signature verifies against the (0,0,0) owner",
            specie_xmss::verify_wire(owner_pinned, ws, specie_wots::message_digits(word_from_hex(msg_hex))));
        chk("leaf vector: leaf_pk folds along its auth path to the (0,0,0) owner",
            fold_auth(lpk, ws.auth, kt, li) == owner_pinned);
      }
    }
  }

  printf("\n  %d passed, %d failed\n", pass, fail);
  return fail ? 1 : 0;
}
